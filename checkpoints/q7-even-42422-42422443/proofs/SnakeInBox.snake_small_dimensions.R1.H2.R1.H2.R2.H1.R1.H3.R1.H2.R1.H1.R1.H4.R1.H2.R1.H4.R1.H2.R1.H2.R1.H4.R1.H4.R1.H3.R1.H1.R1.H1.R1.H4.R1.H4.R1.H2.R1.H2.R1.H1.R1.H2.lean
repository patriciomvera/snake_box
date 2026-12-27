import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s18332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1071977664975962120) (lf 57349) (lf 57349)) (lf 11342766245) (lf 1744981) (lf 3211591)) (node (node (lf 927828394321764486) (lf 130852622024736) (lf 927828394321764486) (lf 927828394321764486)) (lf 97318524526737) (lf 134155788370084) (lf 13087408224)) (node (lf 18143888236557) (lf 12953526425) (lf 7852564565) (lf 1035935128759353396)) (node (lf 88521357631633) (lf 1581121) (lf 3383707) (lf 2023432))) (node (node (node (lf 873787397950718084) (lf 9395798028) (lf 873787397950718084) (lf 873787397950718084)) (lf 33538393350157) (lf 14363033752) (lf 3277149)) (node (node (lf 14161207443) (lf 11811815472) (lf 14161207443) (lf 14161207443)) (lf 8855301943827363070096) (lf 1630370142700265570) (lf 1135014318682636312)) (node (lf 6241361933) (lf 68723570860085) (lf 206716307161144) (lf 1026937276360065108)) (node (lf 10699552943005363372067) (lf 12953460897) (lf 3326223) (lf 1071944680231256096))) (node (node (node (lf 4764852231) (lf 78070694838286) (lf 4764852231) (lf 4764852231)) (lf 61027123601455) (lf 68725987057693) (lf 3441009)) (node (node (lf 10671562903) (lf 1071977664975962180) (lf 10671562903) (lf 10671562903)) (lf 846777897163571364) (lf 9372026984762366017742) (lf 878304192522305566)) (node (lf 990895282853224588) (lf 103916399665309) (lf 16980599005) (lf 864776900026302492)) (node (lf 99517413531813) (lf 1695949) (lf 3195173) (lf 16576544838))) (node (node (node (lf 1206988891270258698) (lf 10335338522) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 8781505959783715618958) (lf 139652339712158) (lf 3539325)) (node (lf 101165808427158) (lf 1564839) (lf 111830139851395718072385586) (lf 954870334929666092)) (node (lf 7010483411371519295630) (lf 4362592287) (lf 17114833137) (lf 864776896805077020)) (node (lf 11745435815) (lf 7449731143) (lf 3359035) (lf 693632409685573640)))) (node (node (node (node (lf 286727) (lf 5903651734897633214476) (lf 286727) (lf 286727)) (lf 12416524453) (lf 6241820741) (lf 3195211)) (node (node (lf 88520417992845) (lf 90165322743844) (lf 88520417992845) (lf 88520417992845)) (lf 106114751783057) (lf 16040911075) (lf 13087408248)) (node (lf 4093878299) (lf 12819341499) (lf 16443547861) (lf 1144021519816441908)) (node (lf 88521223381137) (lf 11806208975238779502624) (lf 3260681) (lf 16577036300))) (node (node (node (lf 4630585349) (lf 120955675049996) (lf 4630585349) (lf 4630585349)) (lf 11879686285) (lf 6241869851) (lf 3514795)) (node (node (lf 5704458259) (lf 1071960072789721148) (lf 5704458259) (lf 5704458259)) (lf 417811) (lf 1925347) (lf 878300893853155356)) (node (lf 103914654638235) (lf 35738221977629) (lf 8523833403) (lf 125357412778084)) (node (lf 1351717) (lf 1728707) (lf 3277077) (lf 12013928496))) (node (node (node (lf 9740061028098481635332) (lf 9530114062) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11879702671) (lf 12839492374438441811996) (lf 3252619)) (node (node (lf 10671546503) (lf 14764703814) (lf 10671546503) (lf 10671546503)) (lf 516153) (lf 9372022478413690945710) (lf 878304193193394216)) (node (lf 10551816850933027127318) (lf 106115557138589) (lf 16980549821) (lf 864783497096069160)) (node (lf 6641602578041397330052) (lf 1695939) (lf 3424553) (lf 1466448))) (node (node (node (lf 112711552868493) (lf 130852219371546) (lf 112711552868493) (lf 112711552868493)) (lf 35737416622121) (lf 6778806307) (lf 3539327)) (node (lf 85232590831888008332066826) (lf 9076653869361316282518) (lf 2007219) (lf 1080971124496269356)) (node (lf 53328528793629) (lf 4228243487) (lf 17047716080) (lf 7084360464600666636328)) (node (lf 15503581351) (lf 1695887) (lf 3350935) (lf 1071941381091704840)))) (node (node (node (node (lf 1335429) (lf 8117288045344570212364) (lf 1335429) (lf 1335429)) (lf 102266259734690) (lf 134155184283858) (lf 3260753)) (node (node (lf 87970662170764) (lf 1071946878650286116) (lf 87970662170764) (lf 87970662170764)) (lf 106114751766673) (lf 1974503) (lf 878296495538143256)) (node (lf 51131384569883) (lf 9224227824150620029082) (lf 1040503) (lf 1026927929907249210)) (node (lf 725166411895472272) (lf 12953575585) (lf 3195149) (lf 12013748250))) (node (node (node (lf 303109) (lf 87970459942926) (lf 303109) (lf 303109)) (lf 103915728511141) (lf 14832853147) (lf 3359079)) (node (node (lf 5704687641) (lf 130854501072956) (lf 5704687641) (lf 5704687641)) (lf 1466515) (lf 62129856929839) (lf 107212853477404)) (node (lf 121508719730843) (lf 68723570810909) (lf 17114816699) (lf 131954482544752)) (node (lf 29140078370853) (lf 11953940565910645915652) (lf 3195163) (lf 12617441340))) (node (node (node (lf 1188972293469052934) (lf 8117288053041151606810) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 131403519221903) (lf 1135028616763703452) (lf 3449251)) (node (node (lf 1677910025) (lf 15972810832) (lf 1677910025) (lf 1677910025)) (lf 1515699) (lf 202317723467824) (lf 1035935127954047016)) (node (lf 88521357582479) (lf 139100905971885) (lf 14093884496544902529086) (lf 837768496401563700)) (node (lf 8412526040113556504708) (lf 1925315) (lf 3309873) (lf 135805658841168))) (node (node (node (lf 918828892453732493) (lf 103364830920736) (lf 918828892453732493) (lf 918828892453732493)) (lf 62125695672361) (lf 8634112179769926238370) (lf 107213659177000)) (node (lf 120409073901723) (lf 8120705081) (lf 9224480056518695862450) (lf 1080971124630487086)) (node (lf 53328528777241) (lf 12953575599) (lf 16913400000) (lf 98417296834568)) (node (lf 22542605918217) (lf 184724396580942) (lf 3522881) (lf 11811553288)))) (node (node (node (node (lf 1597575) (lf 8117414146134136815628) (lf 1597575) (lf 1597575)) (lf 128655344124066) (lf 1761431) (lf 3408215)) (node (node (lf 1204243) (lf 103365904662576) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 1974441) (lf 107212585041944)) (node (lf 33537319477261) (lf 35738222026781) (lf 2023655) (lf 1080971125838446656)) (node (lf 864779649611399312) (lf 12953559201) (lf 3326221) (lf 12013797408))) (node (node (node (lf 1105927) (lf 792711604306575374) (lf 1105927) (lf 1105927)) (lf 846773498580074636) (lf 53332555817045) (lf 3506535)) (node (node (lf 10182981059645553131524) (lf 130849266253892) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 93091568025198314593337380) (lf 61030076833839) (lf 1135014318951071772)) (node (lf 121508719730829) (lf 106115557187765) (lf 1711436586065756220) (lf 756690508969213980)) (node (lf 88253503491431971867082756) (lf 12027736550504384708614) (lf 3211553) (lf 16576544836))) (node (node (node (lf 221195) (lf 8117414153830718210074) (lf 221195) (lf 221195)) (lf 16040583343) (lf 139652608213198) (lf 3187075)) (node (lf 31338296188937) (lf 2023609) (lf 1974449) (lf 1144021519011135528)) (node (lf 105014032031887) (lf 9298023808194401632412) (lf 2089211) (lf 6641602569237720039448)) (node (lf 6912548903) (lf 1695823) (lf 3424567) (lf 15972810803))) (node (node (node (lf 9961593105863866925062) (lf 1071944679626932256) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 11216124826914795126824) (lf 1603345245797105732) (lf 107214867136570)) (node (lf 981886983818403986) (lf 12953526453) (lf 8121131093) (lf 878307492533633076)) (node (lf 10625756950164884652056) (lf 12819325087) (lf 3252619) (lf 120958292295688)) (node (lf 31338833158153) (lf 5839167571) (lf 3227973) (lf 130849266237448))))) (node (node (node (node (node (lf 155653) (lf 15972810760) (lf 155653) (lf 155653)) (lf 11879653543) (lf 51132995625029) (lf 3227975)) (node (node (lf 927837190414786694) (lf 8117360116132747804708) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783081) (lf 1892455) (lf 125357412974692)) (node (lf 33537319477275) (lf 12416524441) (lf 16980549861) (lf 1080971125033140276)) (node (lf 106113677910173) (lf 35738221944865) (lf 3178761) (lf 98415686483980))) (node (node (node (lf 872488965) (lf 990868890010042380) (lf 872488965) (lf 872488965)) (lf 33538124849165) (lf 1794139) (lf 3342685)) (node (node (lf 14161240211) (lf 120958090969136) (lf 14161240211) (lf 14161240211)) (lf 434227) (lf 16040943843) (lf 878294296783290396)) (node (lf 6241624093) (lf 68723570860077) (lf 2056315) (lf 116561319755860)) (node (lf 1351843) (lf 7121298999747529801888) (lf 3178773) (lf 1112519960582537248))) (node (node (node (lf 10134610055) (lf 990869989521653774) (lf 10134610055) (lf 10134610055)) (lf 61026184060943) (lf 68725718556701) (lf 3457393)) (node (node (lf 14429659287) (lf 15972810820) (lf 14429659287) (lf 14429659287)) (lf 9002857885867424759972) (lf 8855513644349823500462) (lf 954870333990141982)) (node (lf 1302559) (lf 139100906021045) (lf 16980598973) (lf 1080949682140479516)) (node (lf 125905692598437) (lf 1679555) (lf 3309861) (lf 1466438))) (node (node (node (lf 9887652997285959254020) (lf 990876586591518746) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1450033) (lf 53332555735073) (lf 3359103)) (node (lf 1269787) (lf 2023615) (lf 2023669) (lf 107213927219244)) (node (lf 1318945) (lf 8523358271) (lf 17114833089) (lf 6641602572536254922782)) (node (lf 15503532199) (lf 5302181903) (lf 3522875) (lf 78069889089544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6936669403027247153164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12416589993) (lf 7852433477) (lf 3178833)) (node (node (lf 97316511015053) (lf 11006410788) (lf 97316511015053) (lf 97316511015053)) (lf 106114751766697) (lf 16040911015) (lf 138551552508028)) (node (lf 6241361947) (lf 12685107355) (lf 16443547829) (lf 878307492936286266)) (node (lf 106113677893785) (lf 11806208975238511067168) (lf 3293449) (lf 12013649934))) (node (node (node (lf 106501) (lf 130851279847436) (lf 106501) (lf 106501)) (lf 12684992677) (lf 1810651) (lf 3375461)) (node (node (lf 5704491027) (lf 12617039932) (lf 5704491027) (lf 5704491027)) (lf 1482931) (lf 2056427) (lf 878304192388087836)) (node (lf 121506840682651) (lf 68723839311925) (lf 8255266875) (lf 1135032463510175844)) (node (lf 24741763391523) (lf 1859779) (lf 3326229) (lf 16577331248))) (node (node (node (lf 1188963496369373188) (lf 120955809267726) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 16040468655) (lf 139103053717661) (lf 3375481)) (node (node (lf 14429708439) (lf 1071977664975962182) (lf 14429708439) (lf 14429708439)) (lf 466983) (lf 1974385) (lf 878307491728326696)) (node (lf 88521357615255) (lf 139101174472885) (lf 16980353213) (lf 810742500590780460)) (node (lf 8412526040113757855906) (lf 1794255) (lf 3457321) (lf 974928))) (node (node (node (lf 774704907479523460) (lf 90170691190816) (lf 774704907479523460) (lf 774704907479523460)) (lf 62125695688745) (lf 7181492323) (lf 107212585435160)) (node (lf 85232590957989897477251082) (lf 4362543157) (lf 2023651) (lf 107213927415852)) (node (lf 35736342749209) (lf 8523341871) (lf 139654890127552) (lf 7084387486198430908456)) (node (lf 8486285992611741450374) (lf 16040714383) (lf 3375425) (lf 10737680392)))) (node (node (node (node (lf 1597573) (lf 87970325725196) (lf 1597573) (lf 1597573)) (lf 128654538801314) (lf 1761367) (lf 3293521)) (node (node (lf 96766755192972) (lf 120957285662756) (lf 96766755192972) (lf 96766755192972)) (lf 106114751733905) (lf 1892521) (lf 878300893584719896)) (node (lf 2214830093) (lf 1548349) (lf 974951) (lf 107214866939962)) (node (lf 864779649745649816) (lf 12953559225) (lf 3244301) (lf 16577151002))) (node (node (node (lf 565253) (lf 8781370833098833657870) (lf 565253) (lf 565253)) (lf 97318390243469) (lf 1794203) (lf 3408231)) (node (node (lf 5704687645) (lf 5369282628) (lf 5704687645) (lf 5704687645)) (lf 1482805) (lf 69826572574823) (lf 1026927927893983260)) (node (lf 103914654638221) (lf 68723570745373) (lf 16846119099) (lf 138551552344184)) (node (lf 24741763391493) (lf 12027736550504854511682) (lf 3244315) (lf 16577429564))) (node (node (node (lf 1188972293469052932) (lf 87971265249306) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 11745419407) (lf 1135028616763637916) (lf 3473785)) (node (node (lf 18143619768329) (lf 130856648556636) (lf 18143619768329) (lf 18143619768329)) (lf 1564857) (lf 1974511) (lf 1080971124227833896)) (node (lf 105014166282383) (lf 139100905971869) (lf 1720444884832141374) (lf 864790094165835828)) (node (lf 8412526040113757855876) (lf 1925339) (lf 3391797) (lf 14765416540))) (node (node (node (lf 918828892453707908) (lf 87965628399648) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446957) (lf 1876069) (lf 107213927612460)) (node (lf 837756402579759250) (lf 3825541145) (lf 2007157) (lf 107214061633582)) (node (lf 53330676293661) (lf 12953575583) (lf 3162371) (lf 103366105989128)) (node (lf 26940786663433) (lf 184725470322766) (lf 3547567) (lf 12616957960)))) (node (node (node (node (lf 1335443) (lf 103363488743436) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1761493) (lf 3424599)) (node (node (lf 188435) (lf 96762392510512) (lf 188435) (lf 188435)) (lf 8855234388183685070992) (lf 131956832239784) (lf 1026927927625547800)) (node (lf 51129505521677) (lf 68723839311931) (lf 2023639) (lf 107215269593152)) (node (lf 1335331) (lf 106115288670369) (lf 3162383) (lf 10738393120))) (node (node (node (lf 1006706695) (lf 96766553096206) (lf 1006706695) (lf 1006706695)) (lf 1433647) (lf 53332555816989) (lf 3539303)) (node (node (lf 2080579607) (lf 655428) (lf 2080579607) (lf 2080579607)) (lf 103916265447589) (lf 131407411994799) (lf 1144021518205829148)) (node (lf 846764701413228684) (lf 106115557187741) (lf 14020088513050675216444) (lf 774704907478728732)) (node (lf 88255274414894044227608610) (lf 745551) (lf 3277089) (lf 1466436))) (node (node (node (lf 1155085) (lf 103364428267546) (lf 1155085) (lf 1155085)) (lf 16040452239) (lf 119861130412190) (lf 3219847)) (node (lf 10330428900450345598984) (lf 1564851) (lf 1007733) (lf 878300894926897196)) (node (lf 10671579279) (lf 9298010295745849426076) (lf 2089199) (lf 7084306414808068325404)) (node (lf 3154436131) (lf 5436465223) (lf 3473719) (lf 15973376110))) (node (node (node (lf 9961593105864873598986) (lf 10737991712) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 11216124835161333678124) (lf 1603345245797105700) (lf 107215269789760)) (node (lf 981886983952621714) (lf 12416622761) (lf 8121131061) (lf 954870335466537012)) (node (lf 10625756967207516225564) (lf 17114325179) (lf 3326211) (lf 417800)) (node (lf 10920724719606218145828) (lf 6107619411) (lf 3260741) (lf 573448))))) (node (node (node (node (node (lf 286725) (lf 8117206980551277395980) (lf 286725) (lf 286725)) (lf 101716705222821) (lf 5704933445) (lf 3342663)) (node (node (lf 927837191354318991) (lf 96768029491236) (lf 927837191354318991) (lf 927837191354318991)) (lf 97318524493969) (lf 61029808365639) (lf 126456924602470)) (node (lf 51129505521691) (lf 1531963) (lf 16980549845) (lf 107214464286772)) (node (lf 88521357598865) (lf 11806208975238779568176) (lf 3211529) (lf 98415686500364))) (node (node (node (lf 73733) (lf 9395814412) (lf 73733) (lf 73733)) (lf 11879686309) (lf 6241869907) (lf 3318163)) (node (node (lf 945853788618670227) (lf 130853695766576) (lf 945853788618670227) (lf 945853788618670227)) (lf 483379) (lf 16846282987) (lf 878296495806578716)) (node (lf 51131384569869) (lf 68723570860061) (lf 8523849851) (lf 1135023667417153620)) (node (lf 15235063971) (lf 565315) (lf 3195157) (lf 12013830180))) (node (node (node (lf 11208351879) (lf 9530015758) (lf 11208351879) (lf 11208351879)) (lf 11142328850567662002214) (lf 12839366271999406669852) (lf 3482023)) (node (node (lf 10671546515) (lf 655430) (lf 10671546515) (lf 10671546515)) (lf 1098981675520925874) (lf 9372026984762365821102) (lf 878296496611885096)) (node (lf 18144022454287) (lf 139100906021021) (lf 139105067049149) (lf 810740301567524904)) (node (lf 125906229469349) (lf 1794253) (lf 3375401) (lf 2023494))) (node (node (node (lf 95118293082253) (lf 10335420442) (lf 95118293082253) (lf 95118293082253)) (lf 26941189365801) (lf 193520556802080) (lf 3383707)) (node (lf 17044376608787) (lf 1368215) (lf 2056437) (lf 1026927928967725100)) (node (lf 18144022470681) (lf 4228341791) (lf 17114734785) (lf 7084324435803647606824)) (node (lf 15503515811) (lf 7449731087) (lf 3178813) (lf 9529573384)))) (node (node (node (node (lf 1106053) (lf 8117261023746805940236) (lf 1106053) (lf 1106053)) (lf 828759099802173604) (lf 14832804051) (lf 3211601)) (node (node (lf 97317584773263) (lf 11006427172) (lf 97317584773263) (lf 97317584773263)) (lf 97318390276241) (lf 1108016365720846502) (lf 139651064135806)) (node (lf 33537051025421) (lf 16845873339) (lf 16443416757) (lf 954870335869190202)) (node (lf 106113677893777) (lf 11806208974138999439392) (lf 3326217) (lf 16577052686))) (node (node (node (lf 2483134469) (lf 84671925010446) (lf 2483134469) (lf 2483134469)) (lf 11611185293) (lf 14832853203) (lf 3391845)) (node (node (lf 3557007385) (lf 12617121852) (lf 3557007385) (lf 3557007385)) (lf 1532083) (lf 1957999) (lf 878307490923020316)) (node (lf 103914386186381) (lf 68723839311917) (lf 17114833147) (lf 1144039662764933220)) (node (lf 55528088969251) (lf 1459212463387459588) (lf 3490073) (lf 12616958003))) (node (node (node (lf 1188972292462395396) (lf 130851414065166) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 97318524477583) (lf 1135028616763703500) (lf 3408249)) (node (node (lf 1253401) (lf 15972810822) (lf 1253401) (lf 1253401)) (lf 516135) (lf 62129856716849) (lf 954870334661230632)) (node (lf 88521357615247) (lf 106115557073053) (lf 139104664395965) (lf 94567664451628)) (node (lf 8412490009117514285188) (lf 1925327) (lf 3440943) (lf 2023504))) (node (node (node (lf 918820095555379332) (lf 96767761055776) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446959) (lf 7181459491) (lf 107212853870620)) (node (lf 85232590957988797898440714) (lf 8120639541) (lf 2056419) (lf 1135014320024813612)) (node (lf 53328528793625) (lf 8523341855) (lf 17047716032) (lf 98416625664008)) (node (lf 1384489) (lf 62128917192783) (lf 3408193) (lf 11006148616)))) (node (node (node (node (lf 1204359) (lf 90169349013516) (lf 1204359) (lf 1204359)) (lf 128655344124076) (lf 1540295949585891350) (lf 3342673)) (node (node (lf 96767761850510) (lf 8781641061171104284708) (lf 96767761850510) (lf 96767761850510)) (lf 132504104607889) (lf 1974501) (lf 878304192119652376)) (node (lf 4093911069) (lf 35738222026805) (lf 974935) (lf 1135014320964337722)) (node (lf 864779649745649808) (lf 106115557105825) (lf 3260685) (lf 1071955127940530202))) (node (node (node (lf 4630814725) (lf 8117306060842591354894) (lf 4630814725) (lf 4630814725)) (lf 103915728511117) (lf 16846119067) (lf 3424615)) (node (node (lf 10182836931263069306884) (lf 120952453644356) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 33538930286629) (lf 62129856897071) (lf 1080971123422527516)) (node (lf 121506840682637) (lf 95507501207548606221221916) (lf 2072701) (lf 139651063988344)) (node (lf 55528357437477) (lf 12027664488512300269574) (lf 3277083) (lf 12013060164))) (node (node (node (lf 106507) (lf 90170288537626) (lf 106507) (lf 106507)) (lf 16040452263) (lf 1135028616360984732) (lf 3506553)) (node (lf 2214797321) (lf 1515687) (lf 16175194289) (lf 107213658980392)) (node (lf 10805829775) (lf 139100905906333) (lf 1720444884563640382) (lf 1026926277821235264)) (node (lf 2751782947) (lf 1053962173398220994) (lf 3359031) (lf 14764925020))) (node (node (node (lf 1171471) (lf 87966299488288) (lf 1171471) (lf 1171471)) (lf 62126769446953) (lf 55531981545509) (lf 107214061830190)) (node (lf 981871590655615122) (lf 8120639529) (lf 8389599349) (lf 1135014320159031342)) (node (lf 53330676293657) (lf 17114341567) (lf 3195139) (lf 12013043720)) (node (lf 31339370061861) (lf 1513271053890756686) (lf 3178821) (lf 5369266184)))) (node (node (node (node (lf 1597587) (lf 76970512121868) (lf 1597587) (lf 1597587)) (lf 33538393350181) (lf 1761433) (lf 3473751)) (node (node (lf 221203) (lf 11811717168) (lf 221203) (lf 221203)) (lf 8855301943827497320592) (lf 1925227) (lf 1080971123154092056)) (node (lf 51131384602653) (lf 33539064504365) (lf 206716307161204) (lf 1135014321366990912)) (node (lf 2617548835) (lf 12953526449) (lf 3211535) (lf 16577200160))) (node (node (node (lf 4764803079) (lf 103363622961166) (lf 4764803079) (lf 4764803079)) (lf 26941189316623) (lf 68725987057749) (lf 3539307)) (node (node (lf 5838675991) (lf 130849266335812) (lf 5838675991) (lf 5838675991)) (lf 134702591025317) (lf 140203773452495) (lf 878296495940796446)) (node (lf 990895282853224602) (lf 139101174472891) (lf 1711436586065559612) (lf 810733704497758236)) (node (lf 88255274378863047984037892) (lf 647179) (lf 3326241) (lf 2023492))) (node (node (node (lf 1206980094170578948) (lf 84667093516314) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 131403384938639) (lf 139652608213150) (lf 3391869)) (node (lf 10805780631) (lf 1466535) (lf 1007715) (lf 878304193461829676)) (node (lf 10671546511) (lf 4362592315) (lf 17114816751) (lf 6641602571436743295004)) (node (lf 6912532515) (lf 7449747535) (lf 3506487) (lf 16577839214))) (node (node (node (lf 96216999387271) (lf 10738073632) (lf 96216999387271) (lf 96216999387271)) (lf 11216124835161333661736) (lf 15369789605) (lf 116561319952468)) (node (lf 1286173) (lf 12416622745) (lf 8389566565) (lf 107214464090164)) (node (lf 10625756967207516209176) (lf 12819226783) (lf 3514795) (lf 1466376)) (node (lf 10920724719606218145800) (lf 14295916691) (lf 3342661) (lf 655368))))) (node (node (node (node (node (lf 155655) (lf 78074720927756) (lf 155655) (lf 155655)) (lf 11879653541) (lf 64327672045637) (lf 3162443)) (node (node (lf 927837191354310790) (lf 103365099356196) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030849705) (lf 13208400242012121219110) (lf 131954482741360)) (node (lf 1946378253) (lf 11585104751533025091634) (lf 16980549813) (lf 1135014320561684532)) (node (lf 106113677910161) (lf 11806208975238779568160) (lf 3227913) (lf 12013633548))) (node (node (node (lf 2483101701) (lf 9395896332) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 8255152219) (lf 3440993)) (node (node (lf 1946361875) (lf 12617023548) (lf 1946361875) (lf 1946361875)) (lf 417827) (lf 1958123) (lf 878297595318222876)) (node (lf 88521223397517) (lf 35738221977645) (lf 8389615675) (lf 138551552344160)) (node (lf 1368227) (lf 581699) (lf 3227925) (lf 16577232932))) (node (node (node (lf 91269532598407) (lf 9530032142) (lf 91269532598407) (lf 91269532598407)) (lf 12819243183) (lf 12839492372788973043740) (lf 3391859)) (node (node (lf 14429642899) (lf 130849266335814) (lf 14429642899) (lf 14429642899)) (lf 1098981675319574692) (lf 9372026984762097385646) (lf 878300894658461736)) (node (lf 18144022421519) (lf 106115557138605) (lf 16980549853) (lf 837761899331797032)) (node (lf 125906229502117) (lf 1925325) (lf 3408169) (lf 655411))) (node (node (node (lf 112710479126669) (lf 120956614574106) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 6913040483) (lf 3441023)) (node (lf 85231410240267290920763402) (lf 2023591) (lf 2007267) (lf 1035935128222482476)) (node (lf 35736342749213) (lf 8523341883) (lf 16980517057) (lf 7084333443002902364200)) (node (lf 11745419399) (lf 1958095) (lf 3195197) (lf 10334978056)))) (node (node (node (node (lf 1204357) (lf 6936696424625011425292) (lf 1204357) (lf 1204357)) (lf 12550791341) (lf 16443482325) (lf 3244369)) (node (node (lf 97317584773261) (lf 11006509092) (lf 97317584773261) (lf 97317584773261)) (lf 132503030833321) (lf 1892581) (lf 878287699444989976)) (node (lf 51129237069837) (lf 16845856923) (lf 991351) (lf 963877535123947578)) (node (lf 106113677861009) (lf 12953575601) (lf 3178765) (lf 98416626024474))) (node (node (node (lf 4630618117) (lf 8781343811501069385742) (lf 4630618117) (lf 4630618117)) (lf 12684992653) (lf 16846135515) (lf 3457381)) (node (node (lf 5704491033) (lf 120958896275516) (lf 5704491033) (lf 5704491033)) (lf 1466531) (lf 62129856929895) (lf 954870333855924252)) (node (lf 121506572230797) (lf 68723570810925) (lf 16980598971) (lf 1080990367493259366)) (node (lf 55528357404707) (lf 1459221259480481796) (lf 3162395) (lf 12617932860))) (node (node (node (lf 9740061028098481635332) (lf 6936696432321592819738) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 105015240155279) (lf 995415378645057692) (lf 3424633)) (node (node (lf 2214797335) (lf 14764703824) (lf 2214797335) (lf 2214797335)) (lf 93696104730989123072213014) (lf 202317723713584) (lf 1026927928699289640)) (node (lf 10805829787) (lf 139101174472877) (lf 1139548161054572732) (lf 810743600102408238)) (node (lf 8412526037914533249156) (lf 1794243) (lf 3211569) (lf 130849870561360))) (node (node (node (lf 918828891648401540) (lf 8117414157129253093408) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605737) (lf 15504007331) (lf 107212988088350)) (node (lf 102815008792731) (lf 4362543129) (lf 1859763) (lf 1144021519279570988)) (node (lf 53330676293663) (lf 12953575611) (lf 17047617728) (lf 98417028366344)) (node (lf 26940786663461) (lf 1513271053890756686) (lf 3440961) (lf 990888681219162120)))) (node (node (node (node (lf 1335431) (lf 96766418878476) (lf 1335431) (lf 1335431)) (lf 128655344107682) (lf 1761491) (lf 3359063)) (node (node (lf 96767761850508) (lf 130852890460196) (lf 96767761850508) (lf 96767761850508)) (lf 7084346957107568115856) (lf 1876137) (lf 954870333587488792)) (node (lf 6241394717) (lf 35738222026797) (lf 2089207) (lf 954870336271843392)) (node (lf 864779649745617040) (lf 12953559217) (lf 3293453) (lf 10737836064))) (node (node (node (lf 11074117765) (lf 90169483231246) (lf 11074117765) (lf 11074117765)) (lf 103915460010125) (lf 1810525) (lf 3457383)) (node (node (lf 10182981046451145162756) (lf 573508) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 4094074917) (lf 69826572574767) (lf 107212853674012)) (node (lf 121508719763613) (lf 95509714830349899516968988) (lf 1711436586065756252) (lf 756688309945958424)) (node (lf 55528894308389) (lf 12027736546106338197510) (lf 3440927) (lf 12013142084))) (node (node (node (lf 122891) (lf 96767358402586) (lf 122891) (lf 122891)) (lf 12819226767) (lf 17114521759) (lf 3539321)) (node (lf 3825410057) (lf 1515671) (lf 16175194289) (lf 1135014319756378152)) (node (lf 87421577519247) (lf 7084401006900703232156) (lf 17114816751) (lf 702645111196188696)) (node (lf 3154452519) (lf 14832738445) (lf 3408183) (lf 16577691740))) (node (node (node (lf 9961593097067773902854) (lf 10737975328) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 11215908654132681343016) (lf 64328208785445) (lf 107214464483380)) (node (lf 981886983952629915) (lf 8120639513) (lf 8121131109) (lf 878304193998700596)) (node (lf 10625612834976808796184) (lf 12819325103) (lf 3227907) (lf 12013060104)) (node (lf 26940786647049) (lf 184725470445649) (lf 3195205) (lf 557064)))) (node (node (node (node (lf 1597603) (lf 76971183210508) (lf 1597603) (lf 1597603)) (lf 26941055082509) (lf 1745049) (lf 3490135)) (node (node (lf 10403111059) (lf 11811733552) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497287824) (lf 8255299691) (lf 107212585238552)) (node (lf 4093878285) (lf 33539064504349) (lf 1693419988264583224) (lf 116561319559252)) (node (lf 6644080675) (lf 12953526433) (lf 3244303) (lf 1071944679626792992))) (node (node (node (lf 1543626759) (lf 78070023749646) (lf 1543626759) (lf 1543626759)) (lf 34637904994319) (lf 53332555767837) (lf 3285391)) (node (node (lf 5838725143) (lf 14764703812) (lf 5838725143) (lf 5838725143)) (lf 134702859460773) (lf 140203773452463) (lf 878300893987373086)) (node (lf 990895282651873420) (lf 103916399665325) (lf 1711436585662906428) (lf 837755302262030364)) (node (lf 88255274414894044227608580) (lf 12175328519692063621130) (lf 3359011) (lf 135805658841156))) (node (node (node (lf 1206988890263601156) (lf 10335322138) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 131404458745999) (lf 139652608147614) (lf 3416479)) (node (lf 12416458905) (lf 1466519) (lf 811091) (lf 878307491996762156)) (node (lf 12819095695) (lf 4362592303) (lf 17114718399) (lf 774704904257503260)) (node (lf 6912598055) (lf 5436465167) (lf 3522871) (lf 9395339272))) (node (node (node (lf 96217938927759) (lf 120957017227296) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783085) (lf 16443547813) (lf 117660831580246)) (node (lf 2214830107) (lf 12953526441) (lf 8389566549) (lf 1026927929504596020)) (node (lf 88521357631641) (lf 17114325167) (lf 3547567) (lf 974856)) (node (lf 97318121824421) (lf 14430134419) (lf 3162439) (lf 14764703752))))))
set_option maxRecDepth 524288 in
private def p18332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2716200844e938708943b549c18bee16124dfc225039910be26c856e885b10bc21641cb844a072a49bc3e9126d26f606684209377089412481a304221dac1e684ab062202124dcc3e9085624da439c3eb10e526de057804a935b023c1eb89ac80f3010402b83a70b0a1674300804b009a01dc03c83b5017a0da40eb85cc936b14bc10b49b380ae16142ce804b00ee03340a181909363023c1eb8135135b08a4038492380aa26b2475c08f07ae248a2e6c85d00960bcc4754245859e176432885cd048926be1f3842b08b5241e48381fa935300bc4d449ad804626a22c6c5e90b1926a64d483f2935704ac3ad49a98c1a164402e49a7894e092c10949a5807a21720e9c20905d1072e0e9801103952146022825d0105191e281854e82af055c174442d885a13c213bc23b04ed177e16785f30bbd0f662e784cb07b2269c42889a50c8d214626583d910a1269e2e784cb07b20f6c428c851134b156c4af45b18cb616c24d1c22d1291256e01b81ce90a3256c462484f8866056c4284105909e203c40581051031213e427810102362162427c86f021e213a4d0c5850b23196c2c8463f81aa012a1bdc2ad06f51886310863f0bf5267e215844e90a303d4406c0150101202612b82e886230ab41bc83108233202408c8103023a2032404c851024a0444404485190220434428499d855a0c422d7c5af016e19642d1499b870609ea4ccc5610899265e219893c932b08b44c9c1a3042d18d6328863492b3156c4ac4983819a02da323c3e111a1138632384e08b9f173c1ed83e111a2156c1ed83e310920f844c188d092f7096c253897a9323096c4ae45a587a61312029c58500a3196c2d2400180a60004028498f883611622d3c6490b4d26363278626931716bc32c85f48c37194430d49898836116a4c3c1a3039d261625484f09307134c1ec895f84b6257a4c0c42b08a516f62f485bc92ff156c4bec4d30ad1129625284a309e105ee1c1817a92f7086400b808692f30be41d14943829e250a4bbc09d016925d621980f68abf157c22f494b806e252a4b9c3ab09e125c6116876a92df068c1084967824e259c03645e78cb6179a4b6c301074525ae1c8819692d305540404967878a03d24b2c00f01f1258e1e9821892a700dc0d189528b9f173c4624961886603ea2e7c3df0b9e211a4a8c0cd0095173e4a881550b9e22aa494c0ff077b0ef41dd8928929708b403945bb8c7e16ea2e7c95102b60f7c1ee894b0286256c2ad83d9077a0eec43d88610706040c4b085cf0cb616c4494496184f608ec269895f894e13124aec4a70432007c1ea495b87ba23324a8c3df12a2211a4acc4d30add25461ee83d9119a156c4a8845e92af02244a0800d0101255625383d492a708b40e4495187a6096c26984c4929f10ac49e494d8856117a4a5c8471156086c10e888d119a252612d8947894e1daa30bc0bf0c2d25162538218928710cc07a494187ae0224491c13500d922e6011805e916b146c28b845890e70944041485d8046013241fc30b01ed20761ed83dd07be0ef41dd83c5078220fc45c855b08be050c0aa815b10e6217423188b507ae20740808935013a248a2dac63f0b690af615e81ce89af135c262493f82aa24f62ad845e8a87150c2a484f0927708ac49cc1a303990e461c8839f05d1189612d80828ba318942e8493782aa116a311c6150c460fc41dd8444924300bc490493580aa00ac089805c926705440a982e891ab076446a446188c60fda22ec46107961172498c3cd07a6116a17ec2ab05fa0b12497c04b0b37166c32c8582925b17dc3064915805e017c1f885998b3217a430a45878c92161a331c9150cc517ae2f5892b8cca198a494c09d01d1249e48f805e924b16742fbc65b0bed248e07488e10b1d248602e83ad123f16642f485fc923b180c324859e9237144c46a45f18be217cc33045e18cca178248cc40d09e1174e28782ed0ba5185e28784f911b6147c48a861691d707ec16788eb0b8923fe0a482cf11fe16da48bc12310190d2e155834b05f2141c16249158cca192a488c50f122107f648781fc8b9719142e549138bde193e328864e858f0aac163491183fa147c487c5cb0c8a194a486c2ab05f20b12321c2f50a1e0a8c27d81b10ba7147c15c85d30c9915fe2bf85f08c6f18742f6c6450c6d17562f685d38cbe174a2c0c5810baa0b3a2e4c6510b9118c633286308b5b1914321457d8afa16b2485c2ad0a2e14c427842c385560b0a484c527060f0a9418349078c6219942e249058cca185a3b5c1a304251da62fd85a98c7e16a23adc43101e90b0615582c0863f1d6c3b4831f0ed5240e282854e92030e741c782e88bf319242fc48ff8ca2176247ec23300dd09e6016821f00be09e42c8865b0b9d23ee12584c28af3017c2c985790bf20eba47cc63f0c41170e31285c291ef090c47748f588660f5202fc05500bd23ce01a88f183ee00f402648ef80ae01e230cc41509c2186432f86468bff19642ff48ed8b82196c2c248eb8cca1752474c23b09960a6a0bcc0d502f1239e020807891cb163c471c6590b35238632c85ae91bf16c432d859c91bb10f427f853a91b70fe420a44c787ce131a1bdc37b0a620c420b7c36102de0e2a25fc517097e07a60f4848c91b3119c23d42038416080c17448d785d60c541c248d588ce121a28ec50f0a39) (ReplayFast.packedGroup 6 0x1842502c02f14092a7e54f88990446221254fc221043e221a54ec21d10292a6e1be8379128910b6207842c95330f7c1f94a9780660eb2515c4fb1455249e017892707592a561e983cb1527146428b84c09523009c547c03b00992a361e983c500e6004410b4579874a15e251ec27b0b9e174451e4a8b91c6239a544c78b11ce1f0a4eac03b13aa163a26bc55b09ad2a1e5248a858c1a28562fb89dc88ab01041db445188a20f1422a499981fe285208dc02f0235196e22f865b13312a0e02083b4950310cc0a7845a8c43248c05c8321088d03a621480e8888b0eb431084448b9b008c01d88d500ee21740258369017609940eb85cc94ff0f1c1e2830b01f2006c10b4a7d8056048402e4a7b807a0ed253cc92d075929de017805c94eb0c2c07c40db817605b406d4a7387ae04d422749c3894e270a4cec36f13391546292855094e30d8c1c34a6f86c20e1a1a9c35305f90c46077831094db244c1c34a6b87be0fcc52688ee94d3023c0384a6793e223524e6c42b139926ee0f880bd0c81191632289ba94cb29043244a63846601ca47ec03711f9190626786410c3718d430d848709be10522e3c1fb0b8e11ea530c08d02aa065a0a8c4d502a128fe2158a3e94bf10c422745c78bba171a52ec043120118fe012863e94b7296c2cc8a4894b7008c08dc11b00b9296652383f094af037c06e82e893af0f9c4eb4a5593aa160a4b4c3e912d1294e1d0814f032929461d08198949f0e841504a4d8b421852525c5d90c15274e04e89d29493118c1f84a478b1a1852522c55b07ce10ac22c4a43807a056601181589483176c3074a3f87d2116a51ec61307e528ee2cc805e924b00a41f18489124a0eba516c50b145910d625384349473050c0bb48ed8a5e26720dec8ed037928ce0458a32946f07b414d4a33845228ca51ac15d010128ce124806f01060f1c00b8212946317dc1d74a2f80820f8c03b4a2d838e0b0a47bc3e511ed28ae176851e945317ec2fe85a90b1a289e51380b6944700cc01e8a22944f001c0254a25807600cc511c63f138327044eec03313b928863018538943f08a404a4a15804a00ec31f85850b0616c44718a14943b051424449d380b20e9c02081450016274a024c049056607b40e4480984a6202250dc42b089928662c285911241283629a844c82b3044c506415782b2055a506ca0d00b9241e0ec89070c59285e0a1845a91eb129447a4a15828a0ef403b49bf834626fa509c03b00952816502805c9423164449a4a0f894e23d2506c5930b0e18fa505c213002201ca504c21f00bd281e29783108c4b0fac3124a05923e0eba501c3b70476120c261443584b60862187c435061e03e2500c01b039927d610f81f713ea26924ffc3b7123a239a4fec21f03ee27ce45c89a110b9054e1d289f282a3023446b825110a2054c0a8893304060e6c14f49fb807a008c2c785930bfe161c2fc83b7134a0ebc1d689f988ce076424385010c6718cc2ee847a93ef087c47989f5934222e24f9c121081219624f8c59d0b3e16442fb858713cf279c45c48e591ca239a2ebc5ed0bad27be040804305d1257e1f2895e93db0e9401e857b0bfa0eb24f5c9c1075927a617d82c493cf00bc4d289e5836a0eba4f1c3771339278620080b693bf17fc2c149dd88120eb24edc037046601aa4ecc4cb0add18f6269863d0ab611f24ebc55b08b103a604e810b01d103262998310818b0ba406280c900412756471807693a7167403b49d1811e08a44d3801100d5269e11489a6939f17d421485d891eb0f9c47a49cd87ce0f522bbc23b11dd03b6109821503360c142bb85b301d9272e4ca876b04760c1447788df01d927264e083ae938f027407449839306065a4c4c037045a01aa4bdc0cd0742065a4afc03b11ed11f61e984c0834b069423e494f8022084a1d8c409076124fe219863c927b048403049238852027407649218046017246dc55b098d122601d807688fb11f4244847091af023412883eb0109235601d88ee909f0f3410946658486239a32fc08d02aa09241f480848cbb0fac4bd45cd8046173232dc3e91311196602a89208af300bc2bc465187b6248a324c3db07e5174e27d85d28c8b08944e3463d87ce24f2317c3eb127d157e1f3855e8c5b144c46a44878a26121a1d6c3a507590ec61d283b0875f0e941d744158a2a10522a9c51511b5148628785208a3f143c28f45118a22154a2aac5110aa91546288855081cf016407340ed80b203b2075c05901d50ece1d383b287730e9c1dc43b7874e0eda074c05901d101ee02b807a85730a8c15c407780ae01da1dac3a7076918a61ae88d680bb015402e406180aa0182031c05500c5187e1f5895e8be70fa442745e987ce253a2f1c5f30bc516fe32885be8af717a42bd45ab8bd216aa2d0c5e90b410efe32d83be8017196c00545c18cb61702304c6290c3d181e322862e89c3197c27046038cbe19722eec65f0c59068633281a08aef19242bb45db8c92180a2ecc6590bb115ce32c8572894318f425043bf8c120efa2ecc607077d0b3e2ee82ce8baf176c16745bf8bb20b3a2bac5d7059d06862df81a0801715d4005457b8af6002a2bbc577001515ce2b9800a91cf0f8c02b88e6814b0ac405242c585560b120f4c51903d1123628c848c88e30eac238485187d621424e3c08d0492053404283cd0ed5)) (q (ReplayFast.packedGroup 6 0x28ee51d83f288af115c2104b1b87c229ea465c3dd07b6232a406c2b1055a03e2095c12b029a20343ad42fd8a160bf24f1c21713c6084a496c3ad125a0fda58cc3e902aa021258bc013003e07224f7c50b058524ce49989ee8197146c06582e881cf041c0734b15805e2c343244a6787c6299a4e9c3e313a527b601489ec96270f6c524463d87ce18f255fc033157d2b7e27b851e8c8b023432241a1854e06821d8c033076126461f589908ba70a8c2e942b985da0ae24b3c08912cd01ae047806a88ab0f8c22a498984562b7a49fc14f127d248e085892287eb0f5c1fa44a3869226221a9c50706a5069625181a496232c341f94b0f8ae6160c0264b0d925a0eba585c37104c12b6e5418adb14ed2c261d28658960f035405a493d807a2aba184c3db15b9091e1138309048e084248fc91f1279027e04f82e8960b007c10943cb81ea0f2c0404973807626ca311c3a912e516ae23180290812035408b86230b1a16ac5134b03929e160a51bc23b146d23ee25384d511f5297e2fa85fd0bf2238c2c6860f11de013413583f281e30f5c52f40c981e20322580c3df14912bfe2008a828aef15dc1094afd8832116a4e1c24b13852bde293853a8233041c0858828820b04640824aed83be12d448d490985ea147a294c2f7156d0d9e1b385288bc317844844ae589ea147a55ec1d703f50ae627d82b89547141c1614a75826e2822288c5250a2127561ef89d51241286649585109413152c22949df804600ec50c804c8a5314a4288494f87c6253a4cdc23b053d2626286890c8d031a040104967829a049c4b3806d002a0f04040407b894e230a001c145020201ec2ce85910b62017400180e692df229c110882080d301a43fb4957843a266a1fac13907e9253609780728c232b2423c45b5805a2822034c4d9113a132c0348821004616d445d88b70c92194430680fd0b22017c10d82210c22229c42f854b086229fc229483f80be207610d89488ec310c453a475f8a8e1cda308c069020e20822dec431026220fa2dcc2e910120c24108427d83ee087c13e45b5917e01a44108a7d0b22183426588bb0c9222da1dec2bb04120722075c21d15c901a60348845099622ec1ef80eb00d2211445d83df09b2227401d895f11de230c11d84a712e20ef2038c22f00e10fd601b861082f713c425283ab139903ae4718aa28187118c1fa406989b2227426583bd006e03ac04488bb10ee01a42da81430b7222fc23180c30c2a16f40bd8afd114e184611b80728b7303ac2da807f028601a40448877077a136444e894b01fa019409c812f114e217c1c180d5013a05dc2dc85b101ce173e182896e8b6b01a4075808910ee0ef401b85b5117e1844039813909b222742658a3f116e173c209803d076a1d5e4ef863e8c2301941f4842b129a158422945b581d602242658877018622dc180c60f0b0e05e601e863e8187118445d406981d6022443b88bb09b222741e083c507ae019c03488bf08c605e457b875f01aa030c13785b4818721dc23187570ec20c040708565018611622dac0250996196c45b417981d6022443b88bb07ae22fc23184cb0286207430a85bd022e05e2075c3bd006e132c4ab83c1078e0f5c45d88bf045a25c44c4825304ae068c4ca80fd060a2af40a180ef10be10a407585b50c22207255ec7bb0f7a020402182e9041212540e64957957a0ef239bc54109e1196e01e8736877b222c01384d9113a07dc265849915fe22ec58088211606211432d83bd117e118c43b8969116e00e439bcaed0c910ef64ab887701aa000439b85850b0e10742d8860f077a28fa4abc3e912ad2c0e26c889d004e07dc2658aee8cb7132c044887708c622fc1f4842b07ae035400085850b0e16c4307865b077b050c0ad885f01fe0ef41f94b0189b2227445d81f709962bac45b495782aa255a57fc88b004e136444e81f7099622ec1fb860f0b0e013401e88b695b3035456c4afd81fa05e2508ca110c19132625384c895f702a40054af9860a265257bc0fd01fe045c42f88bf0eb60f5c007807294970f4401043ef94960fba427c229109d00fe01f814700ed295652a804a95eb050c066819280a70f8456e404f809e014c05a4af384222bc600d80f895df0f7c01d83f315db291c0264aeb8c92291c4d2414b8b2229f2035c133046a01aa04fc09f029603d24e5c22d13952ba61178a33826601aa0bdc11d02f520761f9881d07ed0a9615283650bbd08561858214942f0f8c50b4a0387ba0fca4a7c04111c617fc50188ee909f022c124894f00de0034008884f0105253e12483c1078e253c5194ae7857e13c21adc2b3060a14d41ad4ae5870609f2571c02907592a0e01783ac942f17fc4718041150601dc2098a1695c300ec2e681b510b92b7e0d1830b042d2b7601e83b695b703f44e24ad983ee000256bc0bf0aa5297e0978a5e95ab0c0c0704ad3882626f2568c11f022621c252cca5900952b3e0fd890f0a3d261e4c38238959b06c44454acb8512084a564c5dd0c992b1e1ee8ac5899a0fca561c3e315052b061ef83f0957f047c02e4abd806e2aee116806e95730f5c09a8070956f13e428f4ab5807629540264ab3953e205a1acc13706b12ac601489c9155f00a40254aad805e017a555c3df11dd2aa61ef892f807624bc4774aa7826e2a962a584509547182c1f94aa18b6a) (ReplayFast.packedGroup 6 0x1df43c0815512d22c641f48a35008a16c406f88088b631e043be896a89d7022412d8b1889c7138c40b439182aa156c31e845d0ade122c1c844e38fbe005427184ea8b4b16ac1f944eb905216c401c882507b600a40aa84eb03ee23cc32d8583099a17fc41583b7090618f2275c3e907b613ac54283f3158e132c415862f0ab616922d8c5b107b620922d8c5b1102a07dc01483e902aa021c12d882b099a2cca2d8c1a907d20554043882509d700a401e85b110562b1c306860b0c1e17dc2ff858715c60ebc1db850109d6119c30e860708f516c60aa87870f1212b412e809b07e6132c2ad845d0ade0e4620c839089c71f7c27180148b57182c30685f715c6100430785898b0e1622275ca7b127a02f42a944e382aa26e4209882507b629ec2ed860f158e17a4415449d829a26aa027c54b0ae1005600a84e3009e2282201c10301aa0adc4bb40b7893a2be2027c7fd10fa00a402780b7119d03fe20384030c3102de01480d513ba102408b8a28809f21f406a80b711a201fc44781f7000216142c180510bfe013c432815b147e104c58d88c4809f21f4275804e816f0f5c3e687c909d618fc2c280511346223c0fb804f10ca056c09780f10eb6103c206801d11e9013e06a80ff013a013c05b82b70802074c45644eb807a2312271c015104d12162a1897e802b005424241ef8476131a00ac015113e00540f788a507ba21b43f8803d06022c4c32488a30996035431f8ab10b0a160c23985f70bfe2b8c53d8add0802184a173c413080210820f7c01510da1fc444f87a90f5607bc58986491146132c2ad89910ad107be01e83db00521834305860f0bee17fc2c383af15ba01340bec473090607b426940d387b60fc404dc03d07b600a4306860b0c1e17dc2ff858715c60ebc56e89f90099005600a809b01a621ec435817d158e220401483db11e616142c185f70bfe2b8c1d78a7b15ba100423984130906134c2108303041a0b94070417d8c1e161c479887a81a7005404d887b01a62b1c4d1888081a700f4014860d0c1e17dc2c383af009a11cc59b40158136005427584e305ce0b6428c80290f8a034c10684810f4e07dc32d84cb0935034e01481a901a605f43eb8b130c1a182c30785f70bfe161c57183af0a02033a0bec51705c60b641fa81f50746276200ac09b02fa00540f744d389a6126a2c4c5ff11b507be0f7846109962b1c2c48b130c3e23322c4c61f11a511862308649119107be307858715b216ac449401582fa026c2d88ac7002a00a406a84770b0a160c2f385f70bfe2b8c1d7840108e6162426581ef1652233453d8add0c270fa421584130906116c210849b02ba2b520f7c3d70856074c0f78383022a0adc10e8a0d066d00561eb888d112e192400a825b094e0fac21584cb12ba1314505837a8b63183c2c380d508ed16261f981d307b115d60fb81f3111a1386319830888ef24f400081f711191016067888c866b0f1c4b841f5807a2cc20bec09b134605f419a8ac711a62c4c466417d87ea026c2028ac711620e0c06a811508ee13842c185890bfe16ec0be83ed03ea2332270c0d5127a233223bc6491199101604d8335805218342fb83af08e6183c2c380d5166e0002120c41713ad07d653d893d0826162451f85bb147107be3d7899112fd033e1ed803d15ba01340f9863281371e043f58b350b62200c563860d0bee2c843f68035158e18342fb83ad08020ebc23b84750c2617442f38051099a1dfc3bd840503a61fcc10e8383022a0adc0758957066a0cdc0fa81ef0482149c27085750136033a2d8c5b10efa19744bf899114921ffa4c8c3d70856275c20b817b8a82151c0bd465d87b61fea2d8c60d0bee2c841eb87ed0c1a179c2d8825b094e282c3f9821d0706045415b8335060a19744c88143084610c44e387e6967311cc49c4b3783da24e601b822d12712cd64d18803158e18342fb89dd0ffe01fe1eb894b025e01fa590c9dd0ffd2b4e054857292fb1df458987ff085606944be463388ce18cc243497d8ab6275c4be875f882e1d7a46dca7b15a624f2242c8130fbe205c242881503ee236c4158ac70c1e161c59048db902e1f7c40a8029166a132c12d882507b623cc2c185ff15ba120c46d4b35902e07dc599c65b104912163ef8817102606a4599882b01a6209215dc1a304560aec0e840d380522b1c30685f7075e0eb4280860f0b0e182c2ff83dd127a2b7453d848508f6034c1fc862b120a1052599c3eb0fbe204c04b825b010600e44128a8d16631924597c60f0b0e18fa264c3eb0a2e146412d84c8965b0dcc1a683a2965713343434b2987ba0f6c4664b27921e1482067c0cf01692c96304855295fb03041744aa582b616f2546c4cb0c3f156c30f49c781fe271a505c3d7027208bc505494d87ae253253fc131154925960d1896480ff10ac1eb83e9006e068c11683f5129601bc03f8a3f08be2bf420b837b014a26541e8821100fa008203fc22d034601fc4b8821109560c420e9c3d7085604e422740678402074a00ac43302b60fa412d8087010a005400c80f500ce25524b2c30b04560842096c22f061604b453f8a8d12ca01ca216c453085a114214ec24f010a0dcc14e4a01801e2802591c2ab055e0742590c0d5000128d60218a3490df048408f886e963f27744c580e884170e6c10582a0923f247c4ee4b1d805e))) (q (q (ReplayFast.packedGroup 6 0x239c25a8454898f080c14d42158616085410883d315e1122e05783ac88bb017c2c8860d0b1e238c1ef8405091205b456044198226018a1cdc4d90935072e15981ca849f131c1e9848b120210644eb416587be1834305860f0b22238c2c389210912059450940c181820382022c08d1632093c0aa845d12d201141f4839a8b130bd4567439b94ae24cc1cd8a60852f0234322839504920a5a2bac24b044e0a621a1c343042d15764e789dc89c700ec52a449d8a2e131a23bc5850b3a1732230cb250c7110ee15582ad06ad101645c89a114250fe628b856e87db0f7c51d4129829e04a41858974879710045534391880209f653c83f284f70e844ac4279821e277a12ec5910bee2b6a069c1ed1335026e2078918802b055431e400980120054450406795a6012a00ac009002a1ff446289f7111e019c468809b01a6088445680cf10ca095e01e802f00aa0e94083809d140a017432c85010b1e17fc2b9805303ba11a40d0c1a10c5611ea069c8b90b1e247c2ff88cf1636104c4dc409b8ffa00f40ac887c80cf23144fb888f007a00bc02a83a5095a207441f89270b1e164c2ff85870bf2269402583af03e6140431983b907f202f420a861d0c0e11ec2348ad28073140c2404009802a002401c806707b6227a033c7f1113e019c265802f00aa0e9406988a50b560fc40dc825d01360ebc50285f50bfe0c2453d84af0826176421d825684bb00bc2c285830b2217dc2ff805d150629ec21f841304af26e4451409b88e6086c01789a503da06d424d888509060c2430085910bee017404d8a82837300bc02f89270b1e164c200858881a7019c265802f07d6034c12b83af037217d212bc4ad04ba095c2c989fb0b0e06d44d2425d8bea17f42ff858d0612269449e82f3036a241a12bc3eb103a22144f385830373096c25385ff098605f6241830881a700bc02f858f0b2617fc2c385f9061226940be83ae80cf00bc03388a507ba0fcc58e860d0c1e086c2c885f70b0e017454183af08e6026c44281b5015e000204dc09b02a6228a04dc0af020e026a033c4ad00ce227a04dc00101a6215a033c3db162a19245758b1d036a026a01cc009002a21b43f88a43113d003609b84508013005413e800d00122ca4271825d163a09ec10f888c801300bc256803900ce095c2cb858f0b26170c2ff85870bf211dc54183af0a0210142ba821f10ba002405881b884af132c1f5805f04ce09cc1388a9f04b6129c1cc84c309261d9a033c4ad0072132c033403984ba186444681f70b6a09e42c9823b0b0e217401c825684bb1fec3f686490b3216d2069c1ed14021272006c1a904fa0054017800d1652097426584cd119a200c069803d13f6017c02e822104e222c442e83990b0a15c42fb854b150610fc469425d965200bc1f9860d0b22017c02e822104ba09ec4558107019e218213dc3f304bf18342fb8a83005e164402e860f0b0e118212ec7f3020e1f9c067c14d032d003613e8015001a132c033881d095a06a4017805f124e163c2c985ff0b0e17e41d78501019e187a033c77d0f020e42006c81d095a00bc1e586190f861f1402f8b1d0b2e0f642e88155001a095c11d825d04be09ec1c0806714ae064a033c13707d900363e187c5001a019c1f6c91f11910f2e3fd86490c1a164441f427d802a0f2c1f68b2904fa138e2668897119a27dc401427d84fa16d4271888c87db12b4546827d0b6a1fb430c888c84fb165c2c985910ba2161c306864907ee1fec43d888d08ee05d413e43cb879606a400a802f16520fb42668881119a200c52d89fb1172234c02e8221020222c4552886887db2ca401783f30c1a183c2c885f70b0e017454183ed0aba21ec230c0af12790fb649a87ea8797005402d809708c20fb4066881d07d612b40d4802f00be249c2c785930b2a16442ff85870bf216ec30683af0b6214040678001155e21ec1e5827500722184040810114710fb640e84610996069425681a9005e017c493858f0b2616442ff85870bf218341d785010b62033c43d855b12fe179c2b783ed07b20d3c3a645e7805e017c2c8860d0f861f144938401149223243af84208b631e043fd897d0fd5118625685b110f62074017805f163a163c2c888e10c1a11841e585e910c2050c49445b187b6015430c89a90abf044c3f5455d94220fca271c0550c9226a430685910b6a044c43543cb87d6056c4cb42bd806e184a06fc737082102de1e58966802b005415e80b70112179a05bc0df002a0af404489671282219446788c509d623443fe802907c2027408589dd081202dc2fd888f0b5202e415b8ae9115902de2148059074a27742fa88e10bb202dc49142bd81be209a12bc3e902aa021a0cbc989061604a41e980f680cf0114021801702aa06941f589b90856105c22f855f0aba0ba403384f108fe0af206fc01509c6037c0cb87a90f56022412b41978112179c0cb43cb801a003c044814d024e0f2a0cbc4eb0112065c26687db0fba095e1f4815512d228d458c804504ae295c4b5419789d600a40448ae902aa25a458c85b1165200e411d821b07e628f43078381032e161c4a8461f8f861f141c846198052196c32481f70135037e00a80df09c5184e11b8a328bcf00344b445b1811201bc1e08ae912ce05544b4801700de0f141e3845f042e14c44f1445d8a36145c22e40df8112) (ReplayFast.packedGroup 6 0x24820fac79101f60b9c07e8777055a0ac412f89d4827b050c15682b112c21e4207dc41907be04f407d803b0ef903ee47182af055a0ac403b88ef028608ec4b180fa827b0f2c3c381f50866106447183df055e0ab43b6803b11de08ec09e8235042110660fa85830c161062219c2e70f21106658081ff0ef107d63c383cb037207d42c181ff0ed907d60dc83df11c617fc215876d007623bc3c7830903ea285c25a83e70f290f2e4cc877c85cf10cc40642df80460f7c2c785930b22238c2c3860d0c7103860708798852f16442fb858d13cd038614b841905be03843be42df87961e12070c2df05a203841ed803d0c7e16142c185f70bfe2b8c17383b488331dd43c18a430f690f2e3e18a430ef90a5e42787a8837304bc0dc425f82862582126c2ad05561cfc39e83150e8106e6218880c82fb04e41eb8a0882ef01940a040e98b5e03a20aec50b09e1056e04c89e081cf07b41cd40b58c9a1472053c40101e1013e427804f0ffa0a5c027c04f014e1f7a055c24d1201029e027841902ba204c027c419014e02ac1f087eb0236081c0178055074e044c49a89a9140a19642c785930b2a132c239840111c217fc2d385bb0ffe013c1f4842b09361fcc24183b70766001c209842108b603340a1815b016a05dc3f3831501cd02ae01e8159040e0f840a9825f07e6132c43f804f15a202ac502858f08e617fc0be849a82bf183c324413794861fda053c0a7102a21ac52187ec814f0f2c09b80a708321f7c0aec03d07c21e243c380d5150e18fc55888290b06161c23985ff0c1e0c2458d86490906104c26583e90856116c24d815f02ba080a09dc03d0c1a182c30785f70bfe161c1d78309009a11cc24181ed093504de40980a78832029c521805507c204ec11181370abe1fcc4d484cb009d04ee521803507c212b451d892700be245426584010b1e164c2ff85a70bf20ebc23981370abe013c21d87f3056e04ec12481b9076e0ecc0038413137a00c20dcc4cb090612d424d828d0e9d04ee3ae813b02b628fc3b1841d02da1d62053c4190fd600f402a8035074e06e410d822310e209240a9887f014e214c083809d124228142c781af0ae510ee163850b058e0b0417d849b09ce0b54246441990ee1fdc52188208797213c3fe8297807a21f40ac882682630bd40fd40a7886204c40534225844a0a5a1acc02b083100c60188115056e02d2174c3e914690a6608388588237046c58940e7813a039a123c4cb07e5081607d813e83ff00ec31f41db840a07fc17441d593ba17ec2d48409163e02740a1898281bb0f6c1f840ab926a2afc43840a786162bca051c3a5014602ac05387eb022624d450286590b1e164447185ff0c1a1ff454c874d0ff5029e05180ab04c6076c01d802f074a098c0ac887d01ba0f7c01d815902a621fc3cd8797005e029c083811f075a214c43880af0532138a055c7e51062056401e88468147028c055802f074a0154131805f124e163c2c985870bf20ebc280824703aa1ff2123c26307da1fec0edc02f00be249c2c985f9075e14042c3858f074a01540eac40500762a3c1798067034306b40ea40ab81461f9442481b9108d028e1ac80a3026e02ac0a988ce815700bc1d2826301ba02ac1ca8153023e22ba09bc1530ffd02ae07e83df005e0e9402a803b048e0ebc1d68501015e02ac509892f0b0a002c23481af03b60682051c02f074a098c05181370ffa22b408f80dd940a037432c4137805e0e941318137140a196402e858f0b22238c2ff860d15321d343fd80dd80ba164c2c3858f0a02015401d89df1426019c0da80dc826f04dc08f87f2826f0f7c10d802f020e047c42d87ad0f6210c405381370759029e01d802f074a01542fe85f70b1a11dc5098a8f0356029c2bd4137807603f401783a500aa100405780ab089e284c49783c70b0a08ec005819b0425028e1d280a30795037606b81d4814704dc10d8395087615342a2813704360e5421d80a307be04dc1ca821b005e041c12383ad015e037427187930533050c2de4247807617d42fe88e30b1a18f206ec03b072a10ec01783a500aa02bc0558a1309c624bc2c281430476002c0c9829903360374123820281471e0405181070fcd151601784cb09aa1514502805d0b1e164c2c888e30b0e183454c87cb0f8e1ff446883e515c1151609b821b072a10ec2a2854d8f9a041c05188648a8b132c09b821b072a10ec0178a990c1a183c2fb8587075a041c0578a130f02028c3f343598fca21243b0861f06b220f408f8223157e281441b858f08e6081c4e185ff109a126c2418053108d028e218813701450d660a9884b074a0d64416810707970f2c32c4359826e0e543c6878b043610c4051c30b06b203e42a2854d0036028c4c282168ec300bc306860f0b2217dc2c3805d075a02bc49e8846851f26d44f141b987b606e2143c28f050e084a1f6c02f00be164c2fc83af0b1e17fc47189270e9a0fb23afc8e30bfe1d320eac1d508d2171a3a6c5970bcd1cde0b4817109c5197651884768c732a6426586388c7b284c1ef8af500ed18e65478a3711a918be01d8a8f07be2a6447781ed11d1187e26584d514062132309c8e311a907be24181ee8bcf11545618a2f11ce077c48d863715ad170e1cb85708b330aac15781c8809f0e5c027411b8b32046a2d8c1ed054116ae09887608b2f)) (q (ReplayFast.packedGroup 6 0xf7c1ff41e7801222720d3c6bb034e079c10846bb834e292c10b45118d0e19d4135867086db0db42884663864a2bda32cc51d0c8b2634232463d8d561abc35d86b709f2047231cc2f5156d18d6325892b0a21047628e81118cc60d9a081c10301a6047408888528207034c43f810310cd18961e483cf08bd187e01b82348be7048c45645bb823e034a237c46f0919157e31a848685330f0c1e7844e8463157c1188121053108c62af82308b5f075c2c44595921e04c22afc11f0212245a221c44308821c7a2abc13109ea243c28e44fb8a5e2672202c025080913be25a8632821f043c27740a7814e0eb226dc4af15b911a602083e308d112de0e084da86af12dc1b5851f0cc6155211ac22d046906fe0858356837713ec5158a210c9900160df8005037514ce29989e289db1394276848085a70b84169820c89df0f6c017805509de089a2a6ca2f149a03721acc03d06b115161e9894e84bb012c12e85848a7b0f7c02a803300ba13be5848a0513521d7c2c744db85f62a8a1c4c53d09b614fa164c38d05920e22273c3a7007a2c3a26bc02711e105ae177816a898b060c596447d85ea2b9222ec0e10f9101e61f1807881db016407643a5804a289a069c0d31159091e25281ff8aae13020a8c3a10ae1034e45387f301a6206c0a88871148622aa0a8c7f308ba034c40d813d8cbe028a069c13d07ba07fc4388151107a0e942fc80d30c1e091a1d2c7f315c6100426281d5885629ca0a8c7f3109e117209ec7f308ba07fc43887b30f5e22c409e8151107904f61ef847d07e6132c09e80d38fe611740ff8871011e00a42fa85fd11c616341d080d2827b1fcc01d81ff10e211740ea8887027a216c02c8029074a2b8c1d788ab098e160c54781ad013a002c2ce86010bcd131e47185ff0bcd11f63f980290c1a182c2fb88e30bfe2b8c1d785e7115507fe09e885b0fe611f422e413d8fe600a42638871027a118c45780f1080203541d688ab0bfa163449e413d827a1fcc263887108ba135c045883d03fe2b0209ec4c710e203f4097813d115d135e26b8ac10be620f226bc7f3098e21c430785870c7e00f445541ff8c1e161c0ff87f280cf01340d68066898f1fcc05b883d00760f7c093845d011e00a44d985f715c610040788409115d13164ee88ae88fb1fcc4cc884f10790756019803711d6023c45789db01fa049c1d081d510b511de020855b07ce11a626284c10476120c4ff445d913222b4004883d07be00a423483f3158e132c45888ab08ba0c2453d84830826156c4eb83e708f911a601d860d0c16183c2c888e30b0e2aac4af804d0476099445881f700be129c44389711035117601d86050bb616342d0860f009a2aac1358648888b0f9c26b443b804e07dc02640d186d20bcc0eb80d111fd10d61eb8135129510ce0458008883307dc548441788c6009406a835887ff0fcc5238a12879721cc021825109aa0a7426343bb8052161c2fc89e5151d06f601381bd151d03261f580c881a70f7c01d88ef01a62a3a1c1c87310a229721acc3db14b1032631284a704b6005c00c83d5010a03244a243578066075218fc22b13250b7e48e8ac285bb213c00442b18012024a157c08d009d097e2ce86010c1a165c54c4071827201c20bdc42b13ae156c20b817b0ad1018e0118062849b0514517416b82d629ba118c8190216202a113c10f00b905960118165043611720fac3db14b5031e1ff80c70149055601b8a62821b08a453440f394ca0c22073cac7149a257a070c77d055e1e1c3dd80f300c2028c0aa82af0f0e1eec07980610146023407080fd14ee164c2c38a0508e613bc16e88d7091a1f0c07389a481e71ea400481f50f16163c1ef825f0c25038615787870f76018415682b101460384079879081c31eec15787870146018407087a50c8a0ab4155839504620d5a070c7bb055e1e1c051802900c20ab415580e100be164c2fc83af021a1ebc1ca822706ad0436155810d0e7a093439d81b705161ce2157c2af0f520b7c427878a85bf018415787a9011e1eec1ef803b05be17d42fe88e30b1a01dc557814312f50b7e03087bb15c6100416f813513ba1f4a16fc9dd0fa60f5c4cf42af8f7600a415782ab04c600243c583df0076097c477859d0b3e17dc2c383af151e11cc0f681f712b61e920fac7871172086c0fa425f8476097a079c14d01e5038615782ad04360924108406180c2098c16f80e085cf0abc156843481c31e2c070823b00c2097e12182af055a25143ed40e181c2018413181f504361e1c3cc8a890b3a16441ac413b805204ea09ec46300662a1c20483bb088903ee1ed8a8681c3038411780fa81c3038407dc06104c60b9c0fa40e180c2097c18f80e104c60b6c16883a305ba083410d87af027a0ab415587450e8e0c5407d40e184c60b6c16883a305ba083427784e905561dbc3b88773070603842408754863f0184131809505cf018413182df80121eea12fc7bb00c2098c004822d03e908d603783c7132907d616e82db055e0ab41088217094e098209ec1f70f4903ee15682ab0eca0c7c032874881c31d240db875280c31ea407087990f1603ec49a8061028a03ec080858f11c628bc4ea877680c308d40fa804101f60f7c030858f11c604f403b40618f22018407e82e6846b03ec10d877d02cb016c1ef80230122059416f83f10e6e) (ReplayFast.packedGroup 6 0x124c341868515da19d4141857083d70f4400f828683af0eac16681d703b21d7c33a86850d1a07a4256855081971a2c33884d90d0e1a2423e84f504c6007c0098019003a1a042b88569072e0e743af85890352032c2478683036e19dc161850d0cfa10f41b940cb8d1613642b885690d1213d413186710ebe162413f867507920064394866b071e0e74343847d0c960bd4287845d07a2007c34284c303d612d43ec873f019619ba13fc1a909b219c41d5827f097e19cc24d81b10ab612023afc3ab03ae076433a84bf0d091ca634584d90ae20e841ce86710d1211f432589050183107c20e867d0cfe2b5c060866e891b0eac27984fd09ea120439440cb8ad2145c1d583a9019610844bf8559091a13c4284849a8ebb2864325475586560c6c37b438586ba0c6c1c241b5835206d20b2c16302c91d3e02a874e88df00bc1d7407187ae01c20f2c1e508dd01e6011807888ef0f8c23b416580ea05923a7c3db13511d260128b068807009c201472b8012025238ac3d1003e1ac614882128d2319dc339834d015a19b2347c01f0026006400e86b1031a1a0232ec3a90a1a104218fc31f0df602b434b4655845e0dea317c355003e0d120dac3ab036206d4383872b0c43142c2404581803e004c28185808c0f0f4458245ef8786004c2f74231846219b22f8c339042d17be039818d00dd0cf619e834f042d178628b852d0c45175e21e86b0840b1ccc196871a82ff0f3c00e817f040916f62eb84868b73238c2ff85968b67008c497427784ee130a0f1c1e30919166e34284b30d19160628381ce868b0d1410b457d84e609bc24b86d28ab7142c33b45458df20c84385431d8a7e1b7c18e86f88a7f0c5c18a86da8a770f0c009806f069a01b2277c9b50c45137633d868b065619da25bca2f03ae1cfc2e281fa89570f8c01783ad124e09f42fa82671515111634886a5015a1b6a181c71d0e0e0c5438a4253821200cc1294117888a045408b41a78606069a1b9c64d0c06194c30384cb0ae214fc29b82f9062613741b9847a895313d4292853a86e706a4160418386e6060c1d142ed85da2b7a1c5c27503f60b341c5444590de045c091881087ff14bc2a7411787fe044c08b881887ff21bc40743dd83be13ba03ec28300f90f4e21e8388879b09cc1c685f107110de62f0864a85ff112c48140ef81de0de43a3423586a212da06dca2b0caa15f40ba82ed05460d8405d823501b5062e0c5896c85170bfc14583a286bf0d7c1c243bd85f20d1c1d143b185e20e2c4898ade8723099455e437f8d1e1aa405886ae863f02cc057869285cb1a8c35481b70d650b8628981df0e7d0a9605d82a4857f00d413e42bb805a088c02f424f89aa156c4ac824f08890a7611080d28457166c54741a783c21d22083c3990ae10036083800d0fcd047e1ef83dd105d0036006810710c904661158946801b0484006805b0231003608f80d3001a041c015811310a60a7407e81a710ae00ac083885f105a031457180af07fe099c55441a780b60a74049805f0b22069c416429d8012217a006c113020e214c015854b072a15c426584d510be21a41ee83910019098611681a30eaa24e20ffc3d107560ea41e4847f091e07fc278425783ee009c14e4253813a10a420489dd0bea17ec47085a911f21882098c1d704d604c211ac50f046a16043258520846b07cc2f7838a842310ac53a407787be01dc5268b00840317e430785fd0b1a17d4471862e834f0f7c4b9416187ce17d42a28156818b00ec1ef802914bd01f617f81e10419017643b803304360174409807d01a608744358263001200dc06289dd10fe0f5c04a806e818b21f41318877001220c41ef85fd0bf2163430783f304e22a3c3f5407d80fa21ac062883110ee1fac43e81f7006a1d3c1338aee82af285c2fa40c584c60286004887680fb0174409821b034600dc05083bd00f902860d18037025a0b9417080a1042e08440d3825302c2031c49840a187ea21fc0d18037025a214c062815703a101f603e80a1018b0c1423983f510fe04b442988771246262c1d840a1834600dc3cc879d04c6085c10883cd07a20f4c25380c5014209841bf845e814300dc11a843310ed01f61fa887f061a068c01b812d10a61e643ce826303a20afc3118157042e08d425484f1042202542dc807d0141055e085809d05660c1449185b310ee169c20480330171017611080d3043e21ac18f821b0fd621ec43b805d047625943b58853094e095c440405d90d6054c43f802b02ae003c2d58853020e095c02e88810b1e252447188e71061055e0a9887f0f321e7415d893b03da08044d285850b0616444718a7711ce041c418885302ae16f218fc4730f2e1e6c131887d10ee002441887eb07be00bc10f865c861b12ac186831e8143028401047598a0e0b123aac9e903a11d3e01d83bb0b3e2aaa270c02913922a3a1e5cac709c10a7601d8a8f0b3623da14dc3eb0795076e4e188808107020c021829b053a076a0b3c2f102ce29ba1bec2f102e629b455b424984920022062c37d01891d261be8afc8e8f0d144764745811623f23a0c03b0e81193e0128aee8bdf17bc32785208bd729c42f583668a77110429d474191c62aaa39fc3690176160239ec03b15611cee410811310ed1ce61d483c308a610420fec47d05ea07f235dc4f90a39046608c886687ff)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb436787210c7205fe1b1875c8163020411a810506aa08e40d4811d0ac20504058852f06221892058c16302fe0bc405886ff0e221cb418a8a710baa0ae20bfc7050e6a1c4c17583150bd502c6178816315be192c32b892b0afe07ac37b81c702fe1c34058869483d70d741c3831506ce1c220f1c67304e61a1a0ebc0d30ce60c5c33c4141820a02040a083d10c5d073e1aa8344838702042838676823b032c33d4105823a117400f801d0026006434081c3019619ec336831301021784346868906c60df4082867c83871524040411d81020f3c00e8231101a0c3c336811d0cee070c28280b30cf9070e1e783ab07520f240eb411d81020f3c1d583a90792141c0eb40cb81020d2c00f801d00260064040811d0cfa141406581050d0210dc33b81630c8a070a082c3a90821032e040811d0cfa14140e7866d03c60f0c009806d07a2007c19e83ab075204140f584f105a2032a0f5c2d905c60e8a0f1c3c30026073c036811d01020f3c1d583a907920e841cb845d0cfa19b4282810503af22d42784105879e0074297854101f20412088c68d0cee19e408881c2839f020408e867d038f14140c541c394561a220c5c3a9089610420c1c9050aa504760c181ed01020f0c1d580130752159c2b186870d1a1a2417a84f906ae047433a8679055a14bc107806f0ce6062c13884f10a06141c2c0827f1116221440a82490145062e1e783c91169060e04086710306158c0f1818b0d0e166c34484f90a3a192c318892b071e078c34280810ac61a3448d82cd0aa9062e2b38080830702042b3867107a20f240c184930981060e2b1808081970b6c1d140c185ea07644884081810219c40c580c10d16070c33a80cb0cf609bc339820f0d1213d40f540cb8d121a2c27a80810ce20bd428f864b12560304065801f0026006400e85650d1a1a041b6866f06ce19e41078673038e0ccc189832f0cda060c17c8676838f149427a82f50a3e1934301864311ba12a433b867d094619b20e1c2690cf61594346868906d60bd427a86350a3d062e34580810ce2030400f80130032007434482f50a42192c32686571256180c2bf81d70aae1a040c585650d1a0db433781c306ce19e20e1c68b0182159434681c301a612a418341c38352020418981c304fe0c0c276831083870be4160418b803e007400980190d0206a404086710d120bd434580cb0cf615b40b7866f070a19e40e184dd065a062c33941c381a60b241af81730cea19b410783410ce606c433b418b8786004c298833f062201b411c40c1818215c2080c1c70389030606081c3067200741e7834901f214ec0c580cb073219b443688170202215a0e1c0c1039e0be40c582c1058a070c0d484f30cea16bc34441cf81820be40c580c101020eac338868b0ad21a243af84bf0aae126c0d489ee83870204338418b810219c434580c1010209d417c80cb079e0f0c343851104e20dc433983bd068e28b4341820f01a613f433c83250a4e19b434784a3098a062c33e866f0cd6113421e82f30ffe14dc3ea81f3054a1982060c0810ce21a24060868b0cee073c34382710ce6144410781c2839f030404086710d0e09c433985110cee1a2c190820f0cf1030604080cb039e0c2c0d486710d161a2433b81b103fa19ac060831306061374190818b06de19e2060c1cf061606a434480810ce219dc0d881fd0cd6034c04086710d161a2423e864b120a15c41c98399018107f604086710d1611f4325892b03ae07f432b857f0ce60bd424782a301a61a4406a838d0cf50a8e342867705461a2c1898303064219e42768311041e19bc170867486170204338868b0d1219dc515864b1256075c2ab43038d1619dc198866c850f151418141cf8102007c00981cf01962214040827f8ce219dc0db868284eb19c434382750cf507161d5862082bb0eac1d482ab02b9020613f831309321a2c0e283790476032c1e883c3003e004c040806f0d0e19ec3398273042e0c2c44f889d102e228442b830500120f6c41d86890006043c17883cc810309fc18981c501021a2c1bc820f0cf619e429382870bc61984246853884ff09fc06981c501021a2c1bc80cb0786004c17d8545041e01bc0d3832b8dbe0cac36d45458eaa151213fc37903c2032c040820c83d709fc33d41c586f2020403e41c38376149c33c41a781a62a7c54e8ab281031a2c0d480810386071434486730cee0cbc2e940818d160de424c83ab0102069c0f584bf0ad5143e28b856a859713340f341eb835219ac33d86830d0a0bbc27e88d90bba193456f8688834f12641bc81e10196069c5858009113a230c59588ba834f0de40d4868b09320eac1654081893206a4345837903c2032c1d58019079207ac0d3808116160b2e34182cb097e15a2165c4fd095a1a1446c86890c661774165864d0a41069e22e83d10792069c28c851715261f742cd868683d712642b583ab06f212fc0d481ea873b0eac00f8013075207445918ae686f3126434586750d0e1a2427a837903c61a1428e864b0c622bb41c7c4970d050de61e883c90926130a0f1c3ab03c50c6e1e783c9029e117a183c33b0cd90b0e1e4856508b10a1e293835d06360c1a13fc6890cf20bc428f835d06360de20f5c68b0d0a1a24341867b09ea0bc4233851f159211ea065c0cb0d161a2427a851d0c9618c40f58687092e) (ReplayFast.packedGroup 6 0x1c0200ec0af003a15941e78116803b02bc00c806d07a2007c2b48375003a063425180cb01b62b2c0c540cb815e01b400e84a3031a021c1488065012f025c03640878a120eac00f80130902125c0e4401d815e006409f83cf00320f0c22980af083e106c0658569003a0e641cb818a803b034c081801d06f61aac190865d0d5100761ba806d079e0eac1d4801d01f203d448581870a1a1aa419786a5041e0a2c043410381a601b41e783ab07520074198810301f203d448581870a1a1bf4220869302e221fa081c06d079e0f24081818708b5036e036818d00260a441a680650516261a065c0190e6602bc20d83cf058602bc00c83ab0ad2145c20f86a105ee1484065845d0ab2026a065c019015e194c065865d0e0d032e2e58019015e107c35082f700da02b435c818d019604c400c86d700da1bb40da839103160a2437a40cb80da0064057841f0d4202b435c818d0526062a057c0190196041408e80af0e4a1c8c38f86970d5e13d428e81710c8902be06d811f0032032c082811d02ce0eac1d4840b015e1ae435b86b50d7619341b986030d66142c485890d0626071a057c0af0d3e1a7435d86a10c9a180c1d583a909fe0dcc34d86630a16242c34a4167820a02c4065c06d0196063c0c54131869a05da08fc56501b5047608e87250d7210fc393411d8886175c35740db803201b406d818f038615a206dc0190ad2126406d8399073e1254077811d12720b0208ec06d01b6063405840db80da00642b482950e55006600c811d0ade036c1e8801f039e036c03683d1003e03bc0e18065024e0a3a08ec0db020b01b40c680cb0e55036e00c806d07a2007c08e856f020a036c0c5411d8386036e00e80db02621074009841b078601cc00c83cf023a03d40c9834f069613ec18f863c823b059c00c80db00da0474098841d0836146c044816307560ea40a181870ade0c6c265845d0932125424884d30a86281c31e817f00662c7c204811f04f905fe46583f30c1a17dc0198a9716221404057869f0cb21a620b3c019023a04c420d851b079e0eac1d483c90636117c22e8543140e22b431e85f30212218a098c3cf00320f2422c411d85320f3c00c81178792263a06dc0db01df01b426c82b081b7006403683cf079205fc2b740b1863e0dfa043c6a90d6a1adc35182e50d4e28ac4878130803308c400980190a2e14b4037801f010e125c0e8806d0786036c00480d3056202541698073024e17bc3a380b081b701b41e8801f028102c618e870b01621bda043c0190a2e14b40378b17007215841e883ab003e05bc24d4039875600e200cc5610a2e14b4037853500da0f4400f80190792158c118811701fa0bfc03282b1051a0a0422e86230222151c24d8483043203bc04380910146062408e85f50bf617fc47c81670812112437d86970e461c5c36180db0d99059e4118455100904764ee8828822f08c42b185170a5a01bc11c84f30a0a140c2a3806d023a059c395808b04c60a34140811705ca1a8c35385af0d6d059e03681fd0129047600e806d079e092420e818501ea0dec134811d03c61c1208ec6bb0c96195c482857f04da047435486f90d7e0c640b3411d823a07aa136c6c115ae1c3a134c6fb0e1a047438b424988ae064a11cc45d0bc108c628b83ab075211742a141fd845202420b9c1fd0e3a05cc37c41fd83fa1c1c19386ec83fb0cb419541eb81661ab20f1c0b30d6d075e38e871b0d961be436f81b102e6174a0e3c6ab0d5e1ae42048af681bf14141d583a901bd070e26c818b8e5601b20bfc18708bd01be1d583a900dd05ce159832f065505be25f821282830a14109413f879e142439c41118a061782065c0cb00d9041614486b081970a2438a806c810309c4268406f8556141c278406d819619ec0368081020a112c33e83ab0752151c2a0806f0cee0bac08883150cf20ab407784f10cde146c33f86170d110446040806d0a96034a082c06d010219b42a5806f0cee0ca406940b1864e1b72037c08100da15042a3854b07560ea415584f105b21d62036c08100260f0c058806d079e0f240828561022202c408280810786004c036806f0ac21a34065867b06aa1a2428383530316153c335867d0a4605fc2944105803e007400980190d02032c04081050cee0aac28385e10add0416065867b020a020400983c300de01b41aa81c3023b0c5406940b18162007c00e801300321a0406582630102041433b82ab0a0e17842174105819619ec34482f1010228ac32b857f02de18a4337867901de19b40b98329059102c6065867b020a020408e835501a6041408e80b10282058c09f81c301020d5433c852f01de191c337868306c20ec434441c38cf21a1c107826d0ce904fe18a81c301620204082811d06aa153c29686870102041408e8355047206a418a814102c61a3433b836706a608d433386690cd619c42e4857f05de0e2a08ec0cb01620fe404083ab075211742a1811d0a0e0ffc0eb411d816205040b1810503c60ea406583f901020eac22e854301a614fc00f80130ade178428181d1023a069c372813f06c20ec209fc6dd01de1af208ec705064e1baa088c11101de117a058c1050162020408e801f07a20d1208ec105028202042b0831b027d02c624a8081020a0d5411c811d0ac202c42c0854f0a46062c34482f1038e2b7c0bf868c838f)) (q (ReplayFast.packedGroup 6 0x2aaa041c207039a079424d40818466022c1f482e9010602ac150401f90d6081c43b83db0052007a03bc3db162209f432480f30cb6119c280860f03b2161c2e382f312790176436887b007a02bc02e80771026025c4f9407781020f5c057879d00ee132c058c06102f502be43d8877015b0f6c2d240a1962209f42808632812f22e4135858f11c62aac0508830810f132c0b0408190da21fc43b8009106201f606289dc80ef1334440407383e60f2a037c47300db0ebc2dc85f480cb055c4ee406391e607dc062858309c2131c1d6405380520f6c204827c80730f6c3248b1104fa03cc305860f0a02119c0ec85ff0b0e11ec3198b1b127a18ac05e8182803f2ce45884019854e0aa42b94013810200e400c83d10756007c00983a900a6018c24b84930dce1eec3de806f00f9018e029803900c6123c06d86d1091e1cbc3738271003201b41e8801f0f7a22dc44e806503fe230c1f082af108a010422a86050b4215da032c019038a02bc445406380a600641e883ab0792126c45b80630c0e07a4234825b1089018e1e883ab003e05ba029c21b00720064036806300a622dc3fb8309007a180430285910b1a168445c882100ca009431f804d009621dc0478089015a2274422826b11cd014e01c821b0032014c039881e80a700e4036801900ee21d445987f5007a021c045889b0eae00643db88b30f720eac1d48add00a60f6424288bc810f287c0364077803222cc10d806d00e6207c04780890fea226c420803d08aa18142c6807680e7006403987f480ef10ec116888880e7006445983cf007a22e42c785ff00a60ee445e841313ad018e00c88bb003222dc10d80390fee0c2430086050b22163445c8821045a222c031850706a20b1a031c019116e1fdc01e843b113a054431f88768073006403683d10792120c01c8069116e22ec031810109360a3417d81c10fee2274445820d007a10ec0f085870986183c56388c280c701dc03186ed0dd613d400c8039117601cc3728467016611e2039c01900d21ba43de82ab038a125c0d481ff0d8a230c0ec8909099a1652031c0390556141c2f08077090600641e883c900d213044618063020208d424d40638dd212cc377403980e6120c00c806d00d21eec3de8063093600e404385030222188c2b78541031a04c2043c06d00ca15c4148818d012d00e6241801900d2018c24d80770dd62c5c36d8039111628ac15b80870dda1934370860307a61b8a031c019116e01cc07e807700da07b424b87f7004a00f402685850b22018c41080650dd61b9436d846709ee1844176407380320f0c1d5801307521eec3de88b70162033407787f7117e009401e804b0b0a164453e882100e6107c08e854301a602d4116888a8163006445b87bd0f7601a403b848300da0f441d483c9088a02c406f80c1082215c428488bb0fee0e04148849b004a00f444e81ed009a196c2c584cd0ba209dc46140c181be0f0c1d5842c816b0adc09186a88167177405a4077890601dc059807d84360064034849b01820f4400f821300fa15c2060c0190f7a01a410d83d10786007c009820704122274109821706ee03042b4896f06f601cc09383a30ae10306186839c816701dc10d848300320f441d5801f00260ea4040849b0f761ef4037c54301a602cc445806f03a102ce10d801900da0f4400f821d02822272037c9b500dd020600c806880ef02cc0f6821b092a01dc58b80c10102041407c821b07a2007c2f8850e820b086c1e8801f06850306060821b016607b406d8495090600641e883ab07520f243988271020a0444260873509661efc2a188a8820b006406985c31139030603b821b016607b406d8495003201b418980810e6209c406082050f7a22740ff8289118612d437940c18436125418980810e6202cc0f68077162e036c241801907a2007c1e4811109821cd425987bf136a0572040c21b016607b403b8b170352076417a8b270436125400c81fb0722098c2be827112de1bc438c85ef06e225e203bc21b092a02cc00c806d07a20eac00f80390902071404384f300ee05cc10982890102087444540818032227203bc08100ee0412040c019159a1c1203bc27103da086c00c806d0c860bd448480c10e0e1bec329864d0cae16b4301857f116e222c069889d0102133c1e98389007a06cc1cb82af03ae21141ac816b00ee0e32082c7310c861c0a06dc3ab002613a42cc84808167086c1d58013092a02cc2748481092e1662059c497020a0eac36b86d501b6034c08b8481038a142436386cd037602cc29386a30d920cec2b8411781b6034c00c87bd043603e458b40db80321b4c08286d70f7a0eac1d4832f06461b1c364850b038a242c0ff80db0db1041610d848300320f4400f80130792125401c8503092e1664369811109821b6425987bf09dd040e09c8a0881f30c340ae40ef879e0f0c22980df0531036e25988c2815b1c0c05686b48033006406d40cb87b6037452083b6803b0f6c09d83f08033006400e80cb0ada156426c806d07a2007c0c580ef00ca049c09989e28197032c26c818b00320074036856d01f2061422b40f9879e0f2422d841d0325032e00c801d09b201b422e83cf0786004c1e4818b083615b4077851708b615640a781810c4601cc286822f0caa032c06940db803200742b840cb803a006414340af8362) (ReplayFast.packedGroup 6 0x7c01f80db0082105c04140db8ffe036c45f403f9346007c0308141109622fc3eb8039086608cc14d4039801222fa018c01d006200e400f882901f6208201cc039007e007c041c0fb0fed00fe3ff8039803e00f420b80f9006e06a400f884b117e010c01f80391146048c265823308e6020a07cc01f11a6118c01f88c2806b0024461403180621fdc01e83db003e22fc5978a488063007c018846300ea04740044031803e00fc06f401d803e007401880ef104212b403080f3100e00d43ef40f387d610ac45a800904a2093a077c0ef0062007c41580f30fbd03be01880eb9042201c075882a80630074061803081b712b401a40c387ae029e25380b4807300a401c865a806b010431f80d50b0a160c55885f7098e2a5a018c01d003e036c01888c311161fdc02083db004e266431f80d50b0a160c2c384e300a216e4307814307ee05a442f812f085603c40ad80f48063036c00f80c301de03cc036803507ae10ac053817d01a60adc08a80f90b72168c2f285f5075a10040788a1b0fce14d404e89d3006206bc0ba833681f30f6c15f86490802182c07888e3049a1f9a053c54d01ba051430687e70bee029a079c0410602040432440ef8fda032e0198043008218fc08280768187225c0658139100601041ed863f018604442c140c38082048c31f80c50b06131c571406d806a01b406140cb808200d42a680dd0196051c306860b0bee238c2ff83ad075e239c561847503be154c31b848681d7013c00440db81b6007c07788450fee00f442783d711862274165863f03ee162c2e880eb0856040c06940ef81b6007c16e87e5007a18fc2c280510bee2b8c20081d301e2034c201882c81bf03e400440db906e225c02780091115030e1ed8035162100fe01480ee803b007406d801f1052205401f8820803b036c00f880710522054410846301be1f7c027882b09aa007201fc03f0082118c08b803516261534065860d0c16051c2fb88e30bfe0eb44738ac308c22bb201fc3db0186182c471803f11ce17fc020805708c60e9c08b8035019624b456184750032144c0ef855301fe187421385ed01e60fba0a0c0fb108904e601a83db0c920afc58884c70c150176128805c81cb144c28a83b281b7007c06d813901ca1fda09fc3e7152a22d209cc8bf01b7007c07d80da82631f9407cc04f1005036e00f80db04c603e408f4123924a05b439e40f98082048c32483db0ffe044407c411f909e212a08ec8d3009e212a06dc0fb01b5037e589860b0bfe238c30685f700120f6c1d38117006a11d41d680df00ae0104473803f08aa2b0c00c85530a26077c07f861d084e17b41df80f3893e121a06fc7e501be20ea06dc0db1126048c32484cb023a00d425681610ffe228c57183af09ae131c2c140db801203cc08e804107b6048c32480dd01b605e408f85850b0605b42fb88e30bfe16e455885e715c5048e18087fe823f00d455a81f711450476004884a822f2c4c01a8b0c8223238c2ff85b911ce00fc22a8ac303be1902082c5b90b0504062dc80f98b0618fa079c8951106010c41a40ef81aa0d62072c03d082d037e5898a4709ad036e40084cd0fdd03261f3801380262552060c013141d02d600989cc8167004c47a40b180260f52010c013004102a626680a88157132c04b404387be010a054c24314d5025e25384768123132c23b40858a66085a021c665149a2b1200fc01f0fd5005e12883eb010a21cc00b8a9b008613541018383053d022e11780c880df009c01e83a70c16006430580970bfe144c184405d8a32127200fc08b00de007c02e887b102602440518876812321dc048888107d6204c04c8309090623ea04cc601052e1812048c813004e00f402780911062097c2c888b912420aec10d80d30132132c2dc8583072e16c4026409980aa009c01e83a70c92196c30586150356238c2bd8a2f013203942d58852811701bc02e887b00c2204c3ce808b1102092c127408b90fe013c418814b04bd01be045801f00ba21ec05484d50f3a01ba033c0270c1a182c30785f70b0e0ebc03383ac81532204027883100ae21dc013803d07b60e9c05583f30b72160c2fa804d00960ebc1d681ed08e606b4054839b0016120c30083088157015c013803d07b60e9c306860b0c1e17dc47185ff0032161c4738a2f061229ec02681df06d202fc28981f9059e177c304863b015612e42ec80af87f61052055c8790c5a0eba04bc057004e00f41ed83a70c1a182c30788e30bfe161c4738a2f061229ec02681df06d202fc0fc85bf0bbe16dc31d848708d60efc2148148811721ec02e801f0116132c1318061012e12b443b879d015611cc427883112b211dc12782830976134a055c027007a0f6c1d78ab10bea17f42ff858d061229ec4dd804c812f21ec02e801f0116132c013803d07b60e9c43f88771102013c41880570b7200742c185f5009a0ebc1d681ed08e610e424d84830612180430283bf0b4212c4473408b8c9218342fb887f13ba21da040c03d11c617fc55581ef0611007e43b801f00ba21ec040804f0146204a040c86b03b60172037c3d70161007e43b802910f6017400f84cb10d600dc1198081095a013c418806f0105020643d805d10d6007c4e182070052132c01b823304c600f403087a30f3e1e840408833010611cc55883af09c20bcc2fa88e3096e))) (q (q (ReplayFast.packedGroup 6 0x2a2a010c0051029002e4b9801e800b002c002802100b600fc005805b026a007201fc01d000a26b40054005801600fc09783d71296011c01f805b000a02dc07740478186002a002c005001600fc097843107ae27144228095006627aa002c00b07ae00fc097894b0082015c005803f025e10c407183d700b60e9c00e8163000a221444e87f100ce19242278401152e01642fa4005800a010c4018781001600fc00dc1b9025e10c41eb844f081a103c0594005800a006c0218063112d006e461825711150016012800b007e04bc21883d7089e100400280c5152d0016005803f025e0f5c218844f081e10340dc83db111601a43de81f709ae129455a85830162050c096808101ea03dc06980a5097a242c00d800508e611c2008c0391095002e070800b0022014c01b81a900b600c409380b700d6212c45187d70ffe009445f8047018a234c1d7807b0346252c03f847303a20f1412c8255039a0bec04f406b811e049c4ed40118022014c02d8031011e276c093806a8023016c0188071002202dc04487e5008e24fc426407180a60044093804107b601fc4a5823b078223bc2cf85db1586104c540405380a600fc02d8031016e212c038805300b600c401f8127011e02dc42287e513ba17f42c6893d019a2942038c03f00b600c405b8053108a270404a405380b600c4029803f00cb049c0478a5280b316e447185ff00b1014e03283db00a6227445180290812277407c827c80a701940298075008e225c03188c280cb1fc402980410152200a029c065095a014c038889300c622fa038c4ad00fa02aa029c065095a058c1ed889d1146014c4ee80f907e5019603883c1078a1ffc03287f680e3030401fc08500e200fc005408581b601c603889b1001501c60388857001602140b1805b007e0072042c01f010a002c09a807107ae06a401b815512821fc444e883b004a01dc0ea840101f22a5a042c01f010a034c00583d704210216042801e8113079c41d408582120274005813507ae043400580710fe2221444e802503aa0adc20080b90ed22a5a038c085001601c401f408581b601c6038800b04c61f9c42f8025001220b4062809680e3002c09a83d71296002c09a826307ae02140448009157201a404580711186034c26681090e85021600580850fee21144458257015502161eb8085017e20dc02180a7112d02fe01984d70b0a17dc04bc3ad08020752042c7e50086029c401407b845a224a009c3e70026129c042400b801622fc008c05b0062002c42f807b00160044035c08f11fa0f1c15e8233006e068c4f184e504c2081c4a982c5092a082a008c7f7007a0094114884f108a0e9c214809d0216023c04b806b0266004453483c701da085c11d830511ce237c491409780d2222c069820b056e0b043a583a10ade1d4c1bd83170ea101ee04b800b00b600c444e885f00f6211404489a30c3e230c1828ac71542248a03dc10b013a10a41ed8041015201ec4e540978016227404b805b0062002c4458845017e2b1c27588c2817f183c2c384d70fed025e0058041015201a404b88c281571fdc034888b118610641f38087894e2c0a005c05b001600c202cca2f11ce1154561836903be02fc0a4861b0b6d002e08080870156023c11988fd10ce0f041e287ff023e00f4019809d00b2098c1d3820115c60ebc2058a170b062abc02680d70206068400540ab810e03ec00488a31096011c30c80ab11a5021e080803701c2021c047823300d6034c082802913ba094c10080451059041601b806b01a6094c3f340f98bea17fc1848029007a17f42c6804d03b22abc1ed8a7b017a03142dc8640810f04041ed8009020a215c07c882d00661024021827d010e21a2082c42900662774204809d0216094c2fa85fb01a623842d488f9026608dc49180b906b6111a080c10110ce0414047810101f6016404e811f074e00f444980670c9200a4114820115c60ebc081800b033606b402689a70b0616e446941058202219c07d803d0202058c1d38059013a228c449806701ba00a401e83db11e607dc563858309ce11942ff819f033a189c2af83b6820303ec014803d07b6040404789dd081217f413e858d099601340f68229149d040e2ce86010c1a1d34324410181f604044ee85fd0b1a002442a882d0832215a080c029007a0f6c1d3805913ba102404e810b163e15742fa85fb0bfa09f44f688e10bfe00642d4858d08da248c1db83b5074a14ac1b28513095e077405e80d70bbe128207dc7ff01f6023c07083db00662774204827d01fe011426585f50fc216e40b087e881ff0e840df40fb8fe200243f287ff00860f6c01989dd081209f42658161100503e64ee8866800b095c1ed8027083207dc0de85850b062ad4153819f033a170447185ff000a239c53d8309056a08fc28a80bf0b79036e02d801c818f049c4a140a5843a034a037c9c31181018e014806280a700a402b860d0c1601bc2fb88e30bfe014c57183af11ce115420383dc812b20ec3f284d7106d01fe19a894a808f1334563860b11c619944228053109500fe01f802187ae1d1401b8233129a081c1fa81a3137e254c23f82fd058a0b5c16a80470042031c05283fd084100fe01b83d700fe025455d4031803e036c589860f0b0e007c00e8031007e05e43ef40db803a00c401f882881072564144824e807f) (ReplayFast.packedGroup 6 0xc3fd4023824e2742010c003116d007600188468033000c41240178482129200ac003113d004e1f28a1c80230304009400b8992005a002c8b913e628ec2c7826b0e81000e00580210006008c00883db000a0064490801507e21cdc00f80590b7500660108023007a015400e81a907b60e9c2c785930b22238c2ff80190b0e183447380e510ba0fcc1358078802b008445c8023007a015400e81a907b60e9c305860f11c617fc00c858701ca1732002c00b0042000c011803d002200740d483db000a163c2c985910bfe161c3068a7b15ba217402583f30826120c0f680cd108a0054131805f1372007a00ac7bd108a132c0708089158e00d41f581a509a6108423f840d048e026a002c003004224842dd800300422484005801d000a211439d80cf0019002e010801500ea028c01080150a7a03f403a8003004600141ed8093004e290c0054027804216440138abf01a5009e01085f71506100400a853d002229fc006401580060044010801504c6009c0184015802a000c010802f0b2200b4556402f804200740d4802f01a6014c55f402f87b6008430683f30b0a269400e81a904e201ca016c0d30442022200ac0150006098c01880210022009e051806900b500560108011000600740d48089015a01cc1388027134a03f42a5858508a217dc57f40038fee008400a80750082028c001880301521fc2001c021002a01d405180110fe212b4016802107da086c00e83db09560884133840101a6068c253821713122a9c18287e70006007a016c021005e00740d483db0c9209f458a860b0a02238c2ff88e708aa077c31940158042007402b80a3009a00b409840118022005401c88bf008e010c01f4047804201d405188a2807f008401f80c509560fb42378271098e160c4d240398042004400a8121004224843288061008e277a00ac7ff00221fdc010853d002a238c5178143001a046c00f8125003a065c0694015804217d43058a83087e0372008c01d0022005401c8843005a005401c884300220074027806e8073008401c801104c60484030c021004600f402a801d03520f6c49086510b1e164c2ff858714f62b7442e804b03b20bcc05e81fb0b8a18c4482841509be1094031848680730054008845d0fc6011400e804f13861fe200ac01104c6008400e81a9005e005403b84cb0062028c03e808d00a62ab4103821b149d00c6010801d0352014c53b401580621ffa008c011002a00e442140158042048400888bf004201841ed89210b1e17fc56e84830ca2004402a8a5b003e019c42280151185019e1ed85ff14f6104c26680631072108c49b406180221fda02bc0090fc90046008803182a60082013c02114ee164c2c3874f003a06a401e885d04e2014a010c005004220840188027003a06a400280cb0fbd00860108066806300840138163000a03aa010c057004200c202bc031004e058c0308005100e03cc4104031804e058c018404d93860072013c04d003a270c013404d80f601340388027095a0014253882101221862026c005010a2082013c0051056007c013804d000a201c002801d1042010402b826303520e9c3ef8029010201dc5478a130b720bcc2fa8ae3075e040c28081a115f5013600e802d840e0892013c027000a201c02088170152201a013c00500122082010c5e9148a050c20982df145d00760168005102a0084016801d00fe01ac002802704f620aa013c00508ba0114403806d004e00f4040804d035a07b449e847300ae00f41ed83a709b20e6c09d84830c922b7407c860115f62b8a035c02d00d502062c185870b72057a03fc02d00e300143ef4069811a01c2029c3db0b1e164c2ff85870bf22b744d2893d150611bc0ec82f308ce14042e3402d80d2290c0348935004200b405185910c1a1924265816308ba014c06f406980d2007a038c0fd007a00bc006814d025610c40c883c1019a0972034c02d027a008202fc023007a01541ed858f0b2616442ff85870c1a2b7453d804b10ba0fcc05e80d903b207ec32085c500c62414057405384a201fa016c88b00e2014c3fb88bf0042098c0b2805f0446007c03480d3072a00b4461893f0aea217c0f68278805b007c016825f0b22089c094885e80ff04fc127407180a601c43fb81f5117d01c6010801f08ba0114422405380a604dc00f40538042014c13187f700be088c069805980d2016202fc041005a01541ed83a700be28ec20289f30b1e16e40fc81f111c617fc00c88e7145e11541b480bb0a260912029c8450cbe0086010805300f5018e1d3807080a7014c010888480a7014c010800501120fb429e821b034e03f43f8809914ce27c41dd8ac3047628bc3078413042a050c32488570b2e043c45289af11450086031807f0041018e029807f010200143ef8063010b00244034073955a164430685930b0e163c2ff89270af2140403989a480ff0204029802f00fe022c1f6808504ce09c4473859f0b0e26943f6408b80fe014c004883680ff014c2da821f0b260fb403f408587b6192430588e30bfe239c22a823d014102061ed805300862b14307807f8b0e002404a407d8226007a03dc005102d01c62ec85ff09b5014e44e805300d700144104067800a20aa029c0531115016e521801e80b3152c083405393ea1fda023c26b11c900fe01183db15d6192451d860b04ca)) (q (ReplayFast.packedGroup 5 0x432f8009003900060028017007200041148021000600fc003825700610006000801f000600fc1f28013003204bc4a6800f0eb600c40a1803b0912167c2c380c70c7e009a009c001003e000c01f80070062004c01389b104ae0082009c9990061001e0008017005e000c00f8039007e00dc00a8027045a253400c8007002600c2003c02f0002007c00b8039045a00dc4a68019013a0f5c4a580fd03460054013859d0b3e01442c3802d0082001c0184015805e005c01c8001086a007a003c02501aa01243a44001805a00c4000802714460072000c01700720004010800700ca0062003c01d081200cc003825301a5001e085809d011e04cc1ca81950332050c06680e8800300740018031005200ec0b1801b0fb2000400a83e313ba17d42fe88e311c216344778045087608ec4918007045a173a00dc95f142a167200bc01d00ea00c4051801b07ca008412180168037000c01f4017805623542d9859d0b2217dc2458a76801b00fc027802c8007007401883e7005200ec03a802d000600e40a980a3003e008421589fd142e00bc2c78583001a26dc53b4003805a0f8c1f3845d0076008c010801b004e005c00f89dd0bea17f44718a170b1a23bc1e2843b047600bc08c8002803700f45128999003e006c00c402388ba13540218027002e023c011801f01fe0062021c02d01aa010a022ca2f11ce284c0688a8e80870f9c043893c801b129c006892713120a72006c00d1611002e173800a800300043e7403f8002234201ec0010f9900e60008826806b00043e8403180021ff2017c001111d00b600088c4804f000443e40218002228200fc001119d007600088ba8033000443240158002231a008c0010f81001e0008890800b00044244003834608b400840018042009c0038001003a007c002842b07ae000c06488cc800b006401d83df00520054002401f800200740628ae300061024464401d8002098c004801c800f001c013800304c600240738846802b00a41ef80151532193c30582650c250056133827104562352003c02700030054016884f0042007c0018001104a081c0ac89350226001c2c98a050b4e11cc0e587488003007c0018021104a22340ac893501aa044c0038593140a161c2d38749036e000200fc02d08ba011400f402d803a0084017802d136200a401883df0b0a16743068a1309122b040b6801e8063000c4d880290bee0eb4200801f01e22664430401787ae04d44c081d50a0a10ac1f380b5116a005a017c031109e00740108031005e00d44ee85f90c1e2c0400f4035811e00a4114820113b900c6010801902a600be00188c8805b00840518018804f) (ReplayFast.packedGroup 1 0xe80010012000c00284d50016117400380828017002c000400780020044027805d0069001600680008007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18332 : (runProg 6 (evenMask 217) (s18332,get4 s18332 0) p18332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h74 h85 h100 h108 h111 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6872 u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u116 Z1019 116),Z2117,Z3644⟩,⟨⟨(R Z348 u69 69),(R (R Z7486 u54 54) u118 118),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1230,(R (R Z2592 u98 98) u118 118),(R (R Z4024 u8 8) u112 112)⟩,⟨Z673,(R u91 Z1426 91),(R u57 Z2954 57),Z4452⟩,⟨Z805,Z1606,Z3341,(R (R (R Z6020 u54 54) u68 68) u118 118)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z6998 u54 54) u98 98) u118 118),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1109,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3746⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7664 u54 54) u104 104) u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1253,(R (R Z2722 u21 21) u54 54),Z4116⟩,⟨(R u10 Z689 10),Z1507,(R (R (R Z3077 u44 44) u52 52) u64 64),Z4600⟩,⟨(R Z852 u21 21),(R u128 Z1652 128),Z3390,Z6343⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7129 u98 98) u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1157,Z2345,Z3828⟩,⟨⟨(R u91 Z544 91),(R Z7757 u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1354 u74 74),Z2853,Z4208⟩,⟨(R Z723 u74 74),Z1532,(R u128 Z3187 128),(R Z4757 u8 8)⟩,⟨Z920,(R u101 Z1889 101),Z3489,(R (R Z6572 u99 99) u104 104)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z7367 u54 54) u99 99) u118 118),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1199,(R (R u111 Z2433 111) u112 112),Z3879⟩,⟨(R (R Z612 u68 68) u74 74),(R u91 Z1387 91),(R u57 Z2929 57),Z4336⟩,⟨Z771,(R u27 Z1559 27),(R u128 Z3292 128),(R Z5141 u112 112)⟩,⟨(R u91 Z967 91),(R u37 Z1970 37),Z3589,(R Z6732 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6917,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u116 Z1030 116),(R u10 Z2135 10),Z3663⟩,⟨⟨Z381,(R (R Z7523 u98 98) u104 104),Z381,Z381⟩,Z1235,(R u116 Z2621 116),(R (R Z4040 u8 8) u124 124)⟩,⟨(R u10 Z677 10),(R u85 Z1475 85),(R u121 Z2980 121),Z4468⟩,⟨Z814,(R Z1630 u64 64),Z3355,(R (R Z6092 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7024 u54 54) u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1124 85),(R u37 Z2285 37),Z3763⟩,⟨⟨(R u10 Z463 10),(R Z7695 u98 98),(R u10 Z463 10),(R u10 Z463 10)⟩,(R u57 (R u27 Z1270 27) 57),(R u101 (R u85 Z2745 85) 101),Z4140⟩,⟨Z700,Z1512,(R u57 Z3118 57),(R Z4684 u124 124)⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),Z3417,(R (R Z6482 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z7149 u54 54) u104 104) u118 118),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u85 Z1177 85),(R Z2355 u38 38),Z3854⟩,⟨⟨(R u91 Z555 91),(R (R (R Z7784 u54 54) u99 99) u118 118),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u27 Z1363 27),Z2858,Z4268⟩,⟨(R Z747 u47 47),Z1538,(R u128 Z3197 128),(R Z4788 u8 8)⟩,⟨Z930,(R u101 Z1894 101),Z3510,(R (R (R Z6618 u54 54) u104 104) u118 118)⟩⟩,⟨⟨⟨Z289,(R (R Z7395 u54 54) u118 118),Z289,Z289⟩,Z1206,(R u57 Z2497 57),Z3886⟩,⟨Z640,(R u91 Z1393 91),(R u121 Z2934 121),Z4356⟩,⟨Z781,(R u27 Z1570 27),(R u128 (R (R Z3311 u112 112) u124 124) 128),Z5341⟩,⟨(R u91 Z980 91),(R u111 (R u101 Z1999 101) 111),Z3613,(R Z6777 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6940,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1089 u69 69) 85),(R (R Z2168 u74 74) u98 98),Z3692⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z7544 u104 104),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,Z1241,(R u116 (R u100 Z2679 100) 116),Z4064⟩,⟨Z681,Z1496,(R u57 (R u27 Z3012 27) 57),Z4492⟩,⟨(R Z825 u112 112),(R u128 Z1642 128),Z3373,(R (R Z6282 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z7079 u54 54) u118 118),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1132,(R u101 Z2311 101),Z3784⟩,⟨⟨(R u10 Z475 10),(R (R Z7730 u54 54) u118 118),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u121 (R u91 Z1296 91) 121),Z2810,(R Z4164 u112 112)⟩,⟨Z707,Z1519,(R u121 Z3144 121),(R Z4712 u124 124)⟩,⟨Z894,(R Z1737 u38 38),Z3443,(R (R Z6523 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z7301,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,Z1184,(R Z2378 u112 112),Z3861⟩,⟨⟨(R u10 Z567 10),(R (R (R Z7815 u54 54) u104 104) u118 118),(R u10 Z567 10),(R u10 Z567 10)⟩,(R u91 Z1378 91),(R (R (R Z2885 u52 52) u54 54) u64 64),Z4296⟩,⟨Z755,Z1544,(R Z3233 u64 64),(R Z4826 u8 8)⟩,⟨Z934,(R u101 Z1899 101),Z3550,(R Z6624 u104 104)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7441 u54 54) u118 118),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1214,Z2537,(R Z3988 u8 8)⟩,⟨Z660,(R u27 Z1401 27),(R u121 Z2945 121),Z4408⟩,⟨Z790,(R u91 Z1584 91),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R Z5974 u68 68)⟩,⟨Z992,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3619,(R (R (R Z6826 u54 54) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6986,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1094 u69 69) 85),(R u111 (R u108 Z2203 108) 111),Z3718⟩,⟨⟨Z406,(R (R Z7640 u54 54) u118 118),Z406,Z406⟩,Z1249,(R u116 (R u100 Z2692 100) 116),(R Z4096 u112 112)⟩,⟨Z685,Z1503,(R u121 (R u91 Z3040 91) 121),Z4540⟩,⟨(R Z829 u112 112),(R u128 Z1648 128),Z3380,(R (R Z6338 u54 54) u118 118)⟩⟩,⟨⟨⟨Z88,(R Z7108 u98 98),Z88,Z88⟩,(R Z1147 u118 118),Z2330,Z3791⟩,⟨⟨(R u10 Z484 10),(R (R Z7739 u98 98) u99 99),(R u10 Z484 10),(R u10 Z484 10)⟩,Z1329,Z2819,Z4184⟩,⟨Z717,Z1527,(R (R Z3180 u54 54) u64 64),(R Z4752 u8 8)⟩,⟨Z904,(R Z1789 u36 36),Z3470,(R (R Z6540 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z7347,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u85 Z1189 85),(R (R u111 Z2429 111) u112 112),Z3866⟩,⟨Z582,(R u91 Z1382 91),(R u128 (R u116 Z2903 116) 128),Z4312⟩,⟨Z764,Z1550,(R u128 (R u111 Z3240 111) 128),Z4953⟩,⟨(R u27 Z945 27),Z1958,Z3575,(R (R Z6701 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z7451 u98 98),(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1224 u8 8),(R (R Z2562 u52 52) u54 54),(R Z4004 u8 8)⟩,⟨(R Z669 u69 69),(R u91 Z1421 91),(R u57 Z2949 57),Z4428⟩,⟨(R Z799 u8 8),(R u91 Z1591 91),Z3322,(R Z6006 u68 68)⟩,⟨Z1003,(R u57 Z2067 57),Z3635,(R (R Z6846 u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6881 u54 54) u68 68) u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u116 Z1022 116),Z2122,Z3645⟩,⟨⟨(R Z349 u69 69),Z7506,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1232,Z2594,(R Z4028 u8 8)⟩,⟨Z674,(R u91 Z1428 91),(R u121 Z2977 121),Z4456⟩,⟨Z806,Z1620,Z3351,(R Z6062 u98 98)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7003 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1112,Z2276,Z3749⟩,⟨⟨(R u65 Z450 65),(R (R Z7675 u54 54) u118 118),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 (R u27 Z1258 27) 57),(R u101 Z2738 101),Z4128⟩,⟨(R u10 Z690 10),Z1509,Z3105,(R Z4612 u124 124)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1653,Z3412,Z6344⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7131 u98 98),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1158,Z2348,Z3829⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7766 u54 54) u98 98) u118 118),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1355,Z2855,Z4220⟩,⟨Z724,Z1533,(R u128 Z3188 128),(R Z4764 u8 8)⟩,⟨Z922,(R u101 Z1890 101),Z3495,(R (R (R Z6590 u54 54) u99 99) u118 118)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z7371 u104 104),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1201,Z2450,Z3880⟩,⟨Z618,(R u91 Z1389 91),(R u121 Z2930 121),(R Z4344 u112 112)⟩,⟨Z777,(R u27 Z1560 27),(R u128 Z3294 128),Z5209⟩,⟨(R u91 Z971 91),(R u37 Z1971 37),Z3596,(R (R Z6738 u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6921,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u116 Z1033 116),(R u10 Z2137 10),Z3689⟩,⟨⟨Z382,(R (R (R Z7528 u54 54) u98 98) u118 118),Z382,Z382⟩,Z1238,(R u116 Z2627 116),(R Z4044 u8 8)⟩,⟨(R u10 Z678 10),(R u85 Z1481 85),(R u121 Z2981 121),Z4472⟩,⟨Z815,(R Z1631 u64 64),Z3357,(R (R Z6158 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z7034 u54 54) u118 118),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u85 Z1126 85),(R u111 (R u101 Z2304 101) 111),Z3775⟩,⟨⟨(R u10 Z466 10),(R (R (R Z7702 u54 54) u99 99) u118 118),(R u10 Z466 10),(R u10 Z466 10)⟩,(R u121 (R u91 Z1284 91) 121),(R u101 (R u85 Z2746 85) 101),Z4144⟩,⟨Z701,Z1513,(R u57 Z3123 57),Z4688⟩,⟨Z884,(R u101 (R u65 Z1704 65) 101),Z3420,(R (R Z6484 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z7160 u54 54) u118 118),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u85 Z1178 85),Z2374,Z3858⟩,⟨⟨(R u91 Z557 91),(R Z7785 u99 99),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u27 Z1364 27),Z2859,Z4272⟩,⟨Z751,Z1539,(R u128 Z3200 128),(R Z4800 u8 8)⟩,⟨Z931,(R u101 Z1895 101),Z3512,(R (R (R Z6619 u54 54) u104 104) u118 118)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7408 u54 54) u118 118),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1208,(R u57 Z2499 57),(R Z3976 u8 8)⟩,⟨Z642,(R u27 Z1395 27),(R u121 Z2936 121),(R Z4360 u124 124)⟩,⟨Z783,(R u27 Z1571 27),(R u128 (R Z3312 u124 124) 128),Z5352⟩,⟨Z985,(R u101 Z2000 101),Z3614,(R (R (R Z6790 u54 54) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6943 u54 54) u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R Z1091 u69 69) 85),Z2170,Z3694⟩,⟨⟨(R (R Z402 u68 68) u104 104),(R (R Z7554 u54 54) u118 118),(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,Z1244,(R u116 (R u100 Z2683 100) 116),Z4072⟩,⟨(R u10 Z682 10),Z1500,(R u57 (R u27 Z3014 27) 57),(R Z4504 u124 124)⟩,⟨(R Z826 u112 112),(R u128 Z1645 128),Z3375,(R (R Z6284 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z7080,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1133,(R u111 (R u101 Z2317 101) 111),Z3786⟩,⟨⟨(R u10 Z478 10),(R (R (R Z7733 u98 98) u99 99) u104 104),(R u10 Z478 10),(R u10 Z478 10)⟩,Z1307,Z2811,Z4168⟩,⟨Z711,Z1520,(R u121 Z3150 121),(R Z4724 u124 124)⟩,⟨Z895,(R Z1786 u36 36),Z3445,(R (R Z6524 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z7304 u54 54) u118 118),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u85 Z1186 85),(R Z2379 u112 112),Z3862⟩,⟨⟨Z570,(R (R Z7840 u54 54) u118 118),Z570,Z570⟩,(R u91 Z1379 91),(R u128 (R u116 Z2890 116) 128),Z4300⟩,⟨Z758,Z1545,(R (R Z3234 u47 47) u64 64),(R Z4827 u8 8)⟩,⟨Z935,(R u101 Z1901 101),Z3564,(R (R Z6662 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7444 u98 98) u99 99),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1216,Z2541,(R Z3992 u8 8)⟩,⟨(R Z665 u69 69),(R u27 Z1402 27),Z2946,(R Z4412 u124 124)⟩,⟨Z793,(R u91 Z1585 91),Z3317,(R Z5986 u68 68)⟩,⟨Z995,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3620,(R (R (R Z6836 u54 54) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6989 u54 54) u118 118),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1095,(R u108 (R u100 Z2251 100) 108),Z3719⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z7644 u98 98) u104 104),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1250,(R (R u116 Z2695 116) u124 124),Z4100⟩,⟨Z686,Z1504,(R u121 (R u91 Z3041 91) 121),(R Z4544 u124 124)⟩,⟨Z830,Z1649,Z3382,(R (R Z6339 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7115 u54 54) u118 118),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1148,Z2333,Z3792⟩,⟨⟨(R u27 Z518 27),(R (R (R (R Z7745 u54 54) u98 98) u104 104) u118 118),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1344,Z2845,Z4188⟩,⟨(R Z718 u74 74),Z1529,(R Z3181 u64 64),(R Z4753 u8 8)⟩,⟨Z905,(R u37 Z1879 37),Z3472,(R (R (R Z6558 u54 54) u98 98) u118 118)⟩⟩,⟨⟨⟨Z247,(R (R Z7350 u54 54) u118 118),Z247,Z247⟩,(R u85 Z1190 85),(R (R u111 Z2430 111) u112 112),Z3868⟩,⟨(R Z590 u44 44),(R u91 Z1383 91),(R u57 Z2915 57),Z4320⟩,⟨(R u111 Z765 111),Z1551,(R u128 (R u111 Z3245 111) 128),Z5077⟩,⟨(R u27 Z947 27),(R u37 Z1959 37),Z3577,(R (R Z6702 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R (R Z7458 u54 54) u99 99) u118 118),(R Z324 u8 8),(R Z324 u8 8)⟩,(R Z1225 u8 8),(R (R Z2563 u52 52) u54 54),(R Z4008 u8 8)⟩,⟨(R Z670 u69 69),(R u91 Z1422 91),(R u57 Z2950 57),Z4436⟩,⟨(R Z801 u8 8),(R u91 Z1592 91),Z3327,(R (R (R Z6017 u54 54) u68 68) u118 118)⟩,⟨(R Z1011 u52 52),(R u57 Z2076 57),Z3637,(R (R (R (R Z6853 u54 54) u68 68) u99 99) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6895,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1026,(R u10 Z2126 10),Z3651⟩,⟨⟨(R Z350 u69 69),(R (R Z7509 u54 54) u118 118),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1233,Z2606,(R Z4032 u8 8)⟩,⟨Z675,Z1447,(R u121 Z2978 121),(R Z4460 u124 124)⟩,⟨Z808,(R Z1628 u64 64),Z3352,(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R (R Z7006 u54 54) u99 99) u118 118),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1122 85),(R u37 Z2281 37),Z3756⟩,⟨⟨(R Z455 u74 74),(R (R Z7685 u54 54) u118 118),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u57 (R u27 Z1267 27) 57),(R u101 Z2740 101),Z4132⟩,⟨Z691,Z1510,(R u57 Z3106 57),Z4616⟩,⟨(R u65 Z866 65),(R u37 (R u1 Z1666 1) 37),Z3413,(R (R Z6390 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7134 u54 54) u98 98) u118 118),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1170 u21 21),(R Z2351 u38 38),Z3830⟩,⟨⟨(R u91 Z550 91),(R (R (R (R Z7773 u54 54) u99 99) u104 104) u118 118),(R u91 Z550 91),(R u91 Z550 91)⟩,(R Z1356 u74 74),Z2856,Z4256⟩,⟨Z726,Z1536,Z3194,(R Z4786 u8 8)⟩,⟨Z924,(R u101 Z1891 101),Z3508,(R (R (R Z6592 u54 54) u99 99) u118 118)⟩⟩,⟨⟨⟨Z287,(R (R (R Z7374 u54 54) u104 104) u118 118),Z287,Z287⟩,Z1202,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3881⟩,⟨Z619,(R u91 Z1390 91),(R u121 Z2931 121),Z4348⟩,⟨Z778,(R u27 Z1565 27),(R u128 Z3299 128),Z5316⟩,⟨(R u91 Z977 91),(R u37 Z1974 37),Z3598,(R (R (R Z6745 u54 54) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6926,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u68 68),(R u108 Z2144 108),Z3690⟩,⟨⟨Z387,(R (R (R Z7536 u54 54) u99 99) u118 118),Z387,Z387⟩,Z1239,(R Z2646 u99 99),(R Z4048 u8 8)⟩,⟨Z679,(R u85 Z1482 85),(R u121 Z2982 121),Z4480⟩,⟨Z817,(R Z1632 u64 64),Z3359,(R (R Z6160 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7065 u54 54) u118 118),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1127 85),(R u101 Z2307 101),Z3776⟩,⟨⟨(R u10 Z471 10),(R (R (R Z7709 u54 54) u104 104) u118 118),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u121 (R u91 Z1293 91) 121),Z2806,Z4148⟩,⟨Z705,Z1515,(R u121 Z3132 121),Z4692⟩,⟨Z887,(R (R Z1734 u36 36) u38 38),Z3437,(R (R Z6521 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z7170 u54 54) u118 118),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,Z1180,(R Z2376 u112 112),Z3859⟩,⟨⟨Z565,(R (R (R Z7794 u54 54) u99 99) u118 118),Z565,Z565⟩,(R u27 Z1371 27),Z2869,Z4280⟩,⟨Z752,Z1540,Z3203,(R (R Z4806 u8 8) u112 112)⟩,⟨Z932,(R u101 Z1896 101),Z3539,(R (R (R Z6620 u54 54) u104 104) u118 118)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z7431 u54 54) u118 118),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1210,(R u57 Z2506 57),(R Z3980 u8 8)⟩,⟨Z643,(R u27 Z1398 27),(R u121 Z2939 121),Z4364⟩,⟨Z784,(R u27 Z1572 27),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z5966 u68 68)⟩,⟨Z989,Z2019,Z3615,(R (R (R Z6803 u54 54) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6956 u54 54) u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1092 u69 69) 85),(R (R Z2193 u44 44) u47 47),Z3696⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z7555,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,Z1247,(R u116 (R u100 Z2685 100) 116),Z4076⟩,⟨(R u10 Z683 10),Z1501,(R u57 (R u27 Z3015 27) 57),Z4508⟩,⟨(R Z827 u112 112),Z1646,Z3376,Z6286⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7089,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1135,(R u101 Z2322 101),Z3787⟩,⟨⟨(R u10 Z480 10),(R (R Z7735 u98 98) u99 99),(R u10 Z480 10),(R u10 Z480 10)⟩,Z1318,Z2813,Z4176⟩,⟨Z712,Z1521,Z3158,(R Z4728 u124 124)⟩,⟨Z896,(R Z1787 u36 36),Z3446,(R (R Z6534 u98 98) u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7317 u54 54) u118 118),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u85 Z1187 85),(R Z2381 u112 112),Z3863⟩,⟨(R u10 Z576 10),(R u91 Z1380 91),(R u116 Z2892 116),(R Z4304 u124 124)⟩,⟨(R u111 Z759 111),Z1546,(R (R Z3236 u47 47) u64 64),(R Z4853 u8 8)⟩,⟨(R u27 Z938 27),(R u101 (R Z1904 u69 69) 101),Z3572,(R (R Z6663 u54 54) u118 118)⟩⟩,⟨⟨⟨Z300,(R (R Z7445 u98 98) u104 104),Z300,Z300⟩,Z1219,Z2551,(R Z3996 u8 8)⟩,⟨(R Z666 u69 69),(R u27 Z1403 27),(R u57 Z2947 57),Z4416⟩,⟨Z796,(R u91 Z1586 91),Z3319,(R (R Z5990 u68 68) u98 98)⟩,⟨Z1000,(R (R Z2035 u8 8) u38 38),Z3632,(R (R (R Z6840 u68 68) u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6992 u98 98) u99 99),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1106,(R u108 (R u100 Z2258 100) 108),Z3721⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z7649 u54 54) u98 98) u118 118),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1251,Z2700,Z4108⟩,⟨Z687,Z1505,(R (R (R Z3073 u44 44) u52 52) u64 64),Z4548⟩,⟨(R u1 Z833 1),(R u128 Z1650 128),Z3384,(R (R Z6340 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7125 u54 54) u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,Z2341,Z3809⟩,⟨⟨(R u27 Z522 27),(R (R Z7746 u98 98) u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1348,Z2849,Z4196⟩,⟨(R Z720 u74 74),Z1530,(R (R Z3182 u54 54) u64 64),(R Z4755 u8 8)⟩,⟨Z906,(R u37 Z1881 37),Z3475,(R (R (R Z6560 u54 54) u98 98) u118 118)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7353 u98 98) u99 99),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1193,(R (R u111 Z2431 111) u112 112),Z3874⟩,⟨(R u108 Z598 108),(R u91 Z1384 91),(R u57 Z2923 57),Z4324⟩,⟨(R u111 Z768 111),(R u27 Z1554 27),(R u111 Z3251 111),Z5089⟩,⟨(R u27 Z951 27),(R u37 Z1961 37),Z3578,(R (R Z6704 u54 54) u118 118)⟩⟩,⟨⟨⟨Z332,(R (R (R Z7465 u54 54) u104 104) u118 118),Z332,Z332⟩,(R Z1227 u8 8),(R u116 Z2571 116),(R Z4016 u8 8)⟩,⟨Z671,(R u91 Z1423 91),(R u57 Z2951 57),(R Z4444 u112 112)⟩,⟨(R Z803 u8 8),(R u91 Z1596 91),Z3337,(R (R (R Z6018 u54 54) u68 68) u118 118)⟩,⟨(R Z1014 u52 52),(R u121 Z2100 121),Z3641,(R (R (R (R Z6860 u54 54) u68 68) u104 104) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6898 u54 54) u118 118),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u116 Z1028 116),Z2134,Z3661⟩,⟨⟨(R Z352 u69 69),(R (R Z7519 u54 54) u118 118),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1234,(R Z2616 u52 52),(R Z4036 u8 8)⟩,⟨(R u10 Z676 10),(R Z1469 u21 21),(R u121 Z2979 121),Z4464⟩,⟨Z811,(R Z1629 u64 64),Z3353,(R (R Z6090 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z7013 u54 54) u104 104) u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1123 85),(R u37 Z2284 37),Z3760⟩,⟨⟨(R u10 Z460 10),(R (R (R Z7694 u54 54) u98 98) u118 118),(R u10 Z460 10),(R u10 Z460 10)⟩,(R u57 (R u27 Z1269 27) 57),(R u101 (R u85 Z2742 85) 101),Z4136⟩,⟨Z699,Z1511,(R u57 Z3112 57),(R Z4668 u112 112)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1672 1) 37),Z3415,(R (R Z6392 u54 54) u118 118)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R (R Z7142 u54 54) u99 99) u118 118),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,(R u85 Z1176 85),(R Z2354 u38 38),Z3835⟩,⟨⟨(R u91 Z554 91),(R (R Z7774 u99 99) u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1358 u74 74),Z2857,Z4264⟩,⟨Z729,Z1537,(R u128 Z3196 128),(R Z4787 u8 8)⟩,⟨Z927,(R u101 Z1892 101),Z3509,(R (R (R Z6617 u54 54) u104 104) u118 118)⟩⟩,⟨⟨⟨Z288,(R (R Z7385 u54 54) u118 118),Z288,Z288⟩,Z1205,(R u57 Z2490 57),Z3883⟩,⟨Z639,(R u91 Z1391 91),(R u121 Z2932 121),Z4352⟩,⟨Z780,(R u27 Z1566 27),(R u128 Z3305 128),Z5329⟩,⟨(R u91 Z979 91),(R u111 (R u101 Z1998 101) 111),Z3599,(R (R (R Z6776 u54 54) u68 68) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6935,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1070 85),(R u108 Z2155 108),Z3691⟩,⟨⟨Z393,(R (R (R Z7543 u54 54) u104 104) u118 118),Z393,Z393⟩,Z1240,(R u116 (R u100 Z2676 100) 116),Z4052⟩,⟨Z680,(R u85 Z1493 85),(R u57 (R u27 Z3003 27) 57),Z4484⟩,⟨Z820,(R u128 Z1641 128),Z3372,(R Z6258 u99 99)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7066,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1129 85),(R u101 Z2310 101),Z3780⟩,⟨⟨(R u10 Z472 10),(R (R Z7720 u54 54) u118 118),(R u10 Z472 10),(R u10 Z472 10)⟩,(R u121 (R u91 Z1295 91) 121),Z2807,Z4156⟩,⟨Z706,Z1518,(R u121 Z3138 121),Z4696⟩,⟨Z890,(R (R Z1735 u36 36) u38 38),Z3441,(R (R Z6522 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z7296,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1182,(R Z2377 u112 112),Z3860⟩,⟨⟨(R u10 Z566 10),(R (R (R Z7805 u54 54) u104 104) u118 118),(R u10 Z566 10),(R u10 Z566 10)⟩,(R u27 Z1377 27),(R (R (R Z2881 u52 52) u54 54) u64 64),Z4292⟩,⟨(R u111 Z754 111),Z1541,(R Z3209 u118 118),(R Z4813 u8 8)⟩,⟨Z933,(R u101 Z1898 101),Z3546,(R Z6623 u104 104)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7438,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1212,(R u121 Z2529 121),(R Z3984 u8 8)⟩,⟨Z647,(R u27 Z1400 27),(R u121 Z2943 121),Z4368⟩,⟨Z787,(R u91 Z1580 91),(R u128 (R (R Z3315 u112 112) u124 124) 128),(R Z5970 u68 68)⟩,⟨Z990,(R (R Z2032 u36 36) u38 38),Z3616,(R Z6823 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6979 u54 54) u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1093 u69 69) 85),(R u111 (R u108 Z2197 108) 111),Z3716⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R (R Z7564 u54 54) u118 118),(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,Z1248,(R u116 (R u100 Z2689 100) 116),Z4088⟩,⟨(R u10 Z684 10),Z1502,(R u121 (R u91 Z3038 91) 121),Z4520⟩,⟨(R Z828 u112 112),(R u128 Z1647 128),Z3378,(R (R Z6337 u54 54) u118 118)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7092 u54 54) u118 118),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1138,Z2329,Z3789⟩,⟨⟨(R u10 Z481 10),(R (R (R (R Z7738 u54 54) u98 98) u99 99) u118 118),(R u10 Z481 10),(R u10 Z481 10)⟩,(R u10 Z1324 10),Z2815,(R Z4180 u124 124)⟩,⟨Z713,Z1526,(R (R Z3179 u54 54) u64 64),(R Z4735 u8 8)⟩,⟨Z898,(R Z1788 u36 36),Z3463,(R (R Z6538 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7340 u54 54) u118 118),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u85 Z1188 85),(R u111 Z2427 111),Z3864⟩,⟨(R u10 Z579 10),(R u91 Z1381 91),(R u128 Z2894 128),Z4308⟩,⟨Z761,Z1547,(R u128 Z3239 128),(R Z4914 u112 112)⟩,⟨(R u27 Z941 27),(R u101 Z1940 101),Z3574,(R (R Z6664 u54 54) u118 118)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R (R Z7450 u54 54) u98 98) u118 118),(R Z322 u8 8),(R Z322 u8 8)⟩,(R Z1222 u8 8),Z2561,(R Z4000 u8 8)⟩,⟨(R Z668 u69 69),(R u27 Z1404 27),(R u57 Z2948 57),Z4424⟩,⟨(R Z798 u8 8),(R u91 Z1590 91),Z3321,(R (R Z5994 u68 68) u99 99)⟩,⟨Z1001,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3633,(R (R (R (R Z6845 u54 54) u68 68) u98 98) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6993 u98 98) u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1107,(R u108 (R u100 Z2264 100) 108),Z3722⟩,⟨⟨(R u65 Z443 65),(R (R (R Z7657 u54 54) u99 99) u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1252,(R u37 Z2714 37),(R Z4112 u124 124)⟩,⟨(R u10 Z688 10),Z1506,(R (R Z3076 u44 44) u52 52),(R Z4596 u112 112)⟩,⟨(R u1 Z840 1),(R u128 Z1651 128),Z3385,Z6341⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7128 u98 98) u99 99),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,Z2342,Z3823⟩,⟨⟨(R u27 Z531 27),(R (R (R Z7756 u54 54) u98 98) u118 118),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1351,Z2850,Z4204⟩,⟨(R Z722 u74 74),Z1531,(R (R Z3184 u54 54) u64 64),(R Z4756 u8 8)⟩,⟨Z909,(R (R u37 Z1888 37) u38 38),Z3477,(R Z6564 u98 98)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z7359 u54 54) u98 98) u118 118),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1194,(R (R u111 Z2432 111) u112 112),Z3875⟩,⟨(R u108 Z610 108),(R u91 Z1385 91),(R u57 Z2926 57),Z4328⟩,⟨(R u111 Z770 111),(R u27 Z1558 27),(R u111 Z3257 111),(R Z5095 u112 112)⟩,⟨(R u27 Z954 27),(R u37 Z1962 37),Z3579,(R (R (R Z6728 u54 54) u68 68) u118 118)⟩⟩,⟨⟨⟨Z334,(R (R Z7476 u54 54) u118 118),Z334,Z334⟩,Z1229,(R u116 Z2582 116),(R Z4020 u8 8)⟩,⟨(R u10 Z672 10),(R u91 Z1425 91),(R u57 Z2952 57),Z4448⟩,⟨Z804,(R u91 Z1597 91),Z3339,(R (R (R Z6019 u54 54) u68 68) u118 118)⟩,⟨Z1016,(R u121 Z2106 121),Z3642,(R (R (R Z6871 u54 54) u68 68) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18332 ok18332)
