import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (node (lf 128655344124076) (lf 1080973873006575656) (lf 128655344124076) (lf 128655344124076)) (node (lf 15906480325) (lf 8191147077034557440008) (lf 15906480325) (lf 15906480325)) (node (lf 1007733) (lf 1071986461069115472) (lf 1007733) (lf 1007733))) (node (node (lf 147337511018506) (lf 878307491057238046) (lf 147337511018506) (lf 147337511018506)) (node (lf 1466531) (lf 806222407751811080) (lf 1466531) (lf 1466531)) (node (lf 16711868569) (lf 8707556835206096961550) (lf 16711868569) (lf 16711868569)) (lf 16846250171)) (node (node (lf 3825410057) (lf 131954280783936) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504365) (lf 846775146571595802) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195679) (lf 990876586591518746) (lf 123710025195679) (lf 123710025195679)) (lf 1135043461647171776)) (node (node (lf 122606218076303) (lf 1008893188419354654) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559225) (lf 990899682174271556) (lf 12953559225) (lf 12953559225)) (node (lf 8121000009) (lf 14764703814) (lf 8121000009) (lf 8121000009)) (lf 3473719))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 130304812884109) (lf 1080962878158569516) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 1062924286098538504) (lf 7449731087) (lf 7449731087)) (lf 1859795)) (node (node (lf 9597722761) (lf 1026927928699289640) (lf 9597722761) (lf 9597722761)) (node (lf 1515687) (lf 1071955126732570632) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 120955809267726) (lf 1794139) (lf 1794139)) (lf 16980549869)) (node (node (lf 85232590957989897410068490) (lf 1035944475614822484) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399599773) (lf 135800424022048) (lf 103916399599773) (lf 103916399599773)) (node (lf 1585320401457348640) (lf 8117360113933724549152) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178765)) (node (node (lf 1297089473536073758) (lf 900814493943660588) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 97926681115941660810297348) (lf 120954265763920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941739) (lf 8707746005082144538672) (lf 1941739) (lf 1941739)) (lf 3227973))) (node (node (node (lf 1543626759) (lf 900827138058944536) (lf 1543626759) (lf 1543626759)) (node (lf 16040452239) (lf 1080990365949673516) (lf 16040452239) (lf 16040452239)) (node (lf 8043744303020015894674) (lf 720652910891106316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980549861)) (node (node (lf 221203) (lf 1135014320024813612) (lf 221203) (lf 221203)) (node (lf 4362543145) (lf 98415686582284) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 990869989521670158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093884494345342271550)) (node (node (lf 121508719730843) (lf 1144037463741677664) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592315) (lf 655411) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 1062937480237989920) (lf 15369789603) (lf 15369789603)) (lf 3326229)) (node (node (lf 1306097771362959395) (lf 1117002669220626504) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 1646665) (lf 8117197971152999383048) (lf 1646665) (lf 1646665)) (node (lf 139104396091627) (lf 8191237177614407335996) (lf 139104396091627) (lf 139104396091627)) (lf 3244369))) (node (node (node (lf 9740205152083657170950) (lf 107215269888064) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16174686383) (lf 8486529204579442917448) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 8707709956493916209164) (lf 1761367) (lf 1761367)) (lf 1693419988264583224)) (node (node (lf 5838725143) (lf 1026927929504596020) (lf 5838725143) (lf 5838725143)) (node (lf 9150449853405299277976) (lf 846754799298174990) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344028) (lf 122056126218266) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114734785)) (node (node (lf 52231030448159) (lf 1144052856904466556) (lf 52231030448159) (lf 52231030448159)) (node (lf 17114325179) (lf 96765009854512) (lf 17114325179) (lf 17114325179)) (node (lf 134156258156740) (lf 129754184122416) (lf 134156258156740) (lf 134156258156740)) (lf 3244321)) (node (node (lf 26940786663433) (lf 7895981169550786134046) (lf 26940786663433) (lf 26940786663433)) (node (lf 876623) (lf 8781343808202534502408) (lf 876623) (lf 876623)) (node (lf 13503584176538181550126) (lf 8191345268403510935620) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3359091) (lf 548871) (lf 548871)) (node (lf 33538393350157) (lf 9298122875837170237480) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 846751502105542664) (lf 15906480269) (lf 15906480269)) (lf 2023669)) (node (node (lf 918828892453707908) (lf 1026927928028200990) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103366442524850) (lf 12013600776) (lf 103366442524850) (lf 103366442524850)) (node (lf 14295834777) (lf 7231844330904412749838) (lf 14295834777) (lf 14295834777)) (lf 68727732019293)) (node (node (lf 10268893321) (lf 1144021520621748288) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 98416626106394) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699514015) (lf 96767761055776) (lf 140202699514015) (lf 140202699514015)) (lf 3252619)) (node (node (lf 8191075032088930599054) (lf 864783497901375528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953460897) (lf 1071964475467087940) (lf 12953460897) (lf 12953460897)) (node (lf 1621361843396968520) (lf 14764703824) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3522875))) (node (node (node (lf 73733) (lf 3359103) (lf 73733) (lf 73733)) (node (lf 61027123601455) (lf 8486367059599694495788) (lf 61027123601455) (lf 61027123601455)) (node (lf 130856783569038) (lf 8781713103371979554824) (lf 130856783569038) (lf 130856783569038)) (lf 8389599349)) (node (node (lf 11879440521) (lf 1135014319756378152) (lf 11879440521) (lf 11879440521)) (node (lf 1466535) (lf 1112473779751305228) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 7231916388498450808846) (lf 6376087579) (lf 6376087579)) (lf 16980484285)) (node (node (lf 102815008776339) (lf 1144030866671910996) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472885) (lf 990879885126164512) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321437) (lf 7231970441589584003104) (lf 15101321437) (lf 15101321437)) (lf 3293453)) (node (node (lf 123705863954589) (lf 963865988238589998) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 129749620490291) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925347) (lf 999895880608301104) (lf 1925347) (lf 1925347)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 1026927927625547800) (lf 4765048839) (lf 4765048839)) (node (lf 26941189365801) (lf 1080973873811882036) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933445) (lf 107761535320076) (lf 5704933445) (lf 5704933445)) (lf 16443547829)) (node (node (lf 14161240211) (lf 900827139535339566) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 1112511163147206668) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 990869989521752078) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114718431)) (node (node (lf 121508719730829) (lf 1135032463510175844) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341807) (lf 14764703795) (lf 4228341807) (lf 4228341807)) (node (lf 6778806341) (lf 1062937480238071840) (lf 6778806341) (lf 6778806341)) (lf 3490073)) (node (node (lf 3154452519) (lf 1144037461124431968) (lf 3154452519) (lf 3154452519)) (node (lf 5436416071) (lf 5682236760618164142088) (lf 5436416071) (lf 5436416071)) (node (lf 9298240007368016167116) (lf 1062952873400778812) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342675))) (node (node (node (lf 11342520453) (lf 123158389817440) (lf 11342520453) (lf 11342520453)) (node (lf 16174686381) (lf 9150620998433449492552) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419007622332438) (lf 990868890010042380) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2056315)) (node (node (lf 14429659287) (lf 1135014320561684532) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 78070694699022) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 792718201510559770) (lf 1826911) (lf 1826911)) (lf 16980582593)) (node (node (lf 52228882882575) (lf 6641539518842936737816) (lf 52228882882575) (lf 52228882882575)) (node (lf 1581121) (lf 1112511165563125808) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 12617121852) (lf 6912794663) (lf 6912794663)) (lf 3457315)) (node (node (lf 3825541129) (lf 9371720695450234617886) (lf 3825541129) (lf 3825541129)) (node (lf 1695949) (lf 8707583853505326350344) (lf 1695949) (lf 1695949)) (node (lf 140203773452463) (lf 130849266335814) (lf 140203773452463) (lf 140203773452463)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 12685025453) (lf 1080989266169593896) (lf 12685025453) (lf 12685025453)) (node (lf 6376005711) (lf 8781532959386884407304) (lf 6376005711) (lf 6376005711)) (lf 2007219)) (node (node (lf 9961593105863866925062) (lf 1144021518340046878) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134153036538034) (lf 846775145363636232) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711950489) (lf 8191075022739054264334) (lf 16711950489) (lf 16711950489)) (lf 14020088513050675216444)) (node (node (lf 12416393353) (lf 1026930679290298440) (lf 12416393353) (lf 12416393353)) (node (lf 11658900736126696767532) (lf 1062947928685772826) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 9371954918371161129118) (lf 10738073632) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 1035920283741765672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 16576544838) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 122060555403356) (lf 7449976939) (lf 7449976939)) (lf 3350935))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 11142328850567594819598) (lf 1080973873275011116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 184723389923400) (lf 8707502790911056789516) (lf 184723389923400) (lf 184723389923400)) (lf 8389566549)) (node (node (lf 11879587981) (lf 878307491996762156) (lf 11879587981) (lf 11879587981)) (node (lf 2023615) (lf 9396215820) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 8707655914397899292686) (lf 14832853203) (lf 14832853203)) (lf 139104664395965)) (node (node (lf 981886983952629915) (lf 131955758227542) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100905971869) (lf 16577331248) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321377) (lf 882793493264105504) (lf 15101321377) (lf 15101321377)) (lf 3244303)) (node (node (lf 15100813471) (lf 864793393506025530) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 130853897093200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792478765) (lf 999895880608383024) (lf 68726792478765) (lf 68726792478765)) (lf 3342663))) (node (node (node (lf 10134610055) (lf 1116999920173121560) (lf 10134610055) (lf 10134610055)) (node (lf 1369121227842879528) (lf 8412616123096857378880) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832804051) (lf 122055186694156) (lf 14832804051) (lf 14832804051)) (lf 1040503)) (node (node (lf 1243022086067339268) (lf 131954482987054) (lf 1243022086067339268) (lf 1243022086067339268)) (node (lf 12416622745) (lf 806229005224329230) (lf 12416622745) (lf 12416622745)) (node (lf 1567320846489067604) (lf 87971265249306) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 9408965512754617893054)) (node (node (lf 8117414157133615939724) (lf 1117019164512288870) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 15839158380) (lf 8523341871) (lf 8523341871)) (node (lf 64328745918533) (lf 8781650066171335786528) (lf 64328745918533) (lf 64328745918533)) (lf 3244315)) (node (node (lf 11342766215) (lf 1117019161895043174) (lf 11342766215) (lf 11342766215)) (node (lf 44535120437257) (lf 639585919246123016) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298226494919463764140) (lf 990899676335620164) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424599))) (node (node (node (lf 13490266249) (lf 136352529350776) (lf 13490266249) (lf 13490266249)) (node (lf 8855301943827497320616) (lf 1080990369707769956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255893) (lf 990868890010124300) (lf 15101255893) (lf 15101255893)) (lf 8523833435)) (node (node (lf 14429708439) (lf 1008913531397734458) (lf 14429708439) (lf 14429708439)) (node (lf 12819325083) (lf 999877188910473230) (lf 12819325083) (lf 12819325083)) (node (lf 69825498701903) (lf 846761397710192666) (lf 69825498701903) (lf 69825498701903)) (lf 16712081601)) (node (node (lf 88521357615247) (lf 8412490000317058220056) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222010417) (lf 990895278289027123) (lf 35738222010417) (lf 35738222010417)) (node (lf 135255904018598) (lf 130854501072956) (lf 135255904018598) (lf 135255904018598)) (lf 3244337)) (node (node (lf 101166412513416) (lf 9150611968144450551838) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695939) (lf 9127378952) (lf 1695939) (lf 1695939)) (node (lf 9372026984762365821102) (lf 1062971565098647622) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 15906349229) (lf 9298194933431208296488) (lf 15906349229) (lf 15906349229)) (node (lf 7449731143) (lf 1062924286098456584) (lf 7449731143) (lf 7449731143)) (lf 2023603)) (node (node (lf 11745222791) (lf 900827139132686376) (lf 11745222791) (lf 11745222791)) (node (lf 516119) (lf 990866690986631176) (lf 516119) (lf 516119)) (node (lf 1117015867253227672) (lf 103363622961166) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980599005)) (node (node (lf 10404224882845061103626) (lf 1135017070347386952) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115557187757) (lf 10738393120) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051153) (lf 130852622024736) (lf 53332690051153) (lf 53332690051153)) (lf 3227913)) (node (node (lf 53330676293663) (lf 1144006674798854184) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042054213) (lf 129754385449030) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355992209000642732130) (lf 130857722298476) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3522881))) (node (node (node (lf 107761535877253) (lf 878294296514854936) (lf 107761535877253) (lf 107761535877253)) (node (lf 11745419407) (lf 8412724198492798189612) (lf 11745419407) (lf 11745419407)) (node (lf 102157552558725185994768402) (lf 693631313126834188) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980582645)) (node (node (lf 96767761825932) (lf 1026927928967725100) (lf 96767761825932) (lf 96767761825932)) (node (lf 9076653869361316282518) (lf 1112492471449255948) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846151899) (lf 8781496933888400261134) (lf 16846151899) (lf 16846151899)) (lf 69826438225983)) (node (node (lf 103914654638235) (lf 1035951072684589152) (lf 103914654638235) (lf 103914654638235)) (node (lf 9298023808194401697948) (lf 16577495108) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843361) (lf 8781532972581023940640) (lf 1843361) (lf 1843361)) (lf 3178773)) (node (node (lf 12953329817) (lf 131954281513024) (lf 12953329817) (lf 12953329817)) (node (lf 98530627489893313900199942) (lf 1062971569863491678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639378441399517228) (lf 8707863098672456384560) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 107212988186654) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 8412724213885960978504) (lf 11879702701) (lf 11879702701)) (node (lf 16443482325) (lf 792710504929165324) (lf 16443482325) (lf 16443482325)) (lf 2089207)) (node (node (lf 2080579607) (lf 878304193998700596) (lf 2080579607) (lf 2080579607)) (node (lf 16711688377) (lf 9529876494) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 107762474844186) (lf 139103053717661) (lf 139103053717661)) (lf 17114800369)) (node (node (lf 18144022454287) (lf 138554572824700) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 16577839214) (lf 12953575583) (lf 12953575583)) (node (lf 134156258156770) (lf 11811733552) (lf 134156258156770) (lf 134156258156770)) (lf 3408159)) (node (node (lf 15503581351) (lf 1144052854287220860) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 693629114103578632) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 990899676335702084) (lf 69826438291503) (lf 69826438291503)) (lf 3277149))) (node (node (node (lf 221195) (lf 878294296917508126) (lf 221195) (lf 221195)) (node (lf 417827) (lf 1144046262049292388) (lf 417827) (lf 417827)) (node (lf 16711950551) (lf 8707863078881247084556) (lf 16711950551) (lf 16711950551)) (lf 16980599003)) (node (node (lf 2214797335) (lf 963877535526600768) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 12013748250) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 990876586591436826) (lf 69825364451359) (lf 69825364451359)) (lf 1144052860462170304)) (node (node (lf 122606352326807) (lf 810734804814692382) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806208975238779502624) (lf 135802839941188) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6913040425) (lf 122058944790596) (lf 6913040425) (lf 6913040425)) (lf 3506485)) (node (node (lf 12550791341) (lf 7084360464600666636328) (lf 12550791341) (lf 12550791341)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 132507192107185) (lf 1062970465587003472) (lf 132507192107185) (lf 132507192107185)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 128655344107682) (lf 9150485872852442087464) (lf 128655344107682) (lf 128655344107682)) (node (lf 13758931085) (lf 8707655911099364409352) (lf 13758931085) (lf 13758931085)) (lf 958515)) (node (node (lf 1206988890263601156) (lf 900827138461597726) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466515) (lf 806229004821676040) (lf 1466515) (lf 1466515)) (node (lf 15101239497) (lf 87970459942926) (lf 15101239497) (lf 15101239497)) (lf 16846119099)) (node (node (lf 10330428900450345598984) (lf 131954483134528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860085) (lf 1112492472388780058) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 999883785980477466) (lf 140202833862815) (lf 140202833862815)) (lf 3162371)) (node (node (lf 122606218043535) (lf 1026907586928869406) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557105825) (lf 999906881429028932) (lf 106115557105825) (lf 106115557105825)) (node (lf 8120999977) (lf 14898937926) (lf 8120999977) (lf 8120999977)) (lf 3522871))) (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1062952877965025420) (lf 8486340038001930223660) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16040845519) (lf 1071931485487497224) (lf 16040845519) (lf 16040845519)) (lf 1859763)) (node (node (lf 10805698701) (lf 1035935127954047016) (lf 10805698701) (lf 10805698701)) (node (lf 1515671) (lf 806222408020246540) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 122055320911886) (lf 6376104027) (lf 6376104027)) (lf 16980549853)) (node (node (lf 102815008792731) (lf 131955624009812) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021021) (lf 98417028759584) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585320401457250336) (lf 8191147090228696973344) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195149)) (node (node (lf 1297089473536073752) (lf 1008900885000749100) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 11953940565910645915652) (lf 135804450734160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943843) (lf 8781532981377116962864) (lf 16040943843) (lf 16040943843)) (lf 3260741))) (node (node (node (lf 2617368583) (lf 954870333587488792) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 9150620983040286703660) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 720652911562194956) (lf 1744981) (lf 1744981)) (lf 16980549845)) (node (node (lf 679955) (lf 1144021519279570988) (lf 679955) (lf 679955)) (node (lf 4362543129) (lf 135799081926668) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 999877188910628878) (lf 1810525) (lf 1810525)) (lf 17114816751)) (node (node (lf 103914654638221) (lf 1035953271707844708) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592303) (lf 1466448) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 1071944679626948640) (lf 15504007331) (lf 15504007331)) (lf 3375385)) (node (node (lf 1368227) (lf 1135023664799907924) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 8190984947447971807240) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091621) (lf 103359462293564) (lf 139104396091621) (lf 139104396091621)) (lf 3260753))) (node (node (node (lf 9740205152083657170948) (lf 109964250284104) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106114751766697) (lf 1080989268317077576) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641470535) (lf 882782497476739084) (lf 52232641470535) (lf 52232641470535)) (lf 2040053)) (node (node (lf 10268893331) (lf 1035935128759353396) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 882803942785318926) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 129752707727386) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17114603713)) (node (node (lf 17044242358287) (lf 711654513232298008) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 135801497845808) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 130853695766576) (lf 1892455) (lf 1892455)) (lf 3277089)) (node (node (lf 2751782921) (lf 8264916051025648255006) (lf 2751782921) (lf 2751782921)) (node (lf 647179) (lf 87970057289736) (lf 647179) (lf 647179)) (node (lf 140203907735783) (lf 120952453726278) (lf 140203907735783) (lf 140203907735783)) (lf 3342687)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 59927477755949) (lf 8486511172588747358248) (lf 59927477755949) (lf 59927477755949)) (node (lf 1062970472097415308) (lf 882780298453483528) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056437)) (node (node (lf 1171471) (lf 1035935127282958366) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925874) (lf 9127780360) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852185) (lf 720654010402734094) (lf 16711852185) (lf 16711852185)) (lf 68726792364093)) (node (node (lf 101715631349897) (lf 954873085252239432) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311917) (lf 135800021450778) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194702) (lf 103364830920736) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 900812294920405032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7121298999747529801888) (lf 5369282611) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621351947657871400) (lf 14898937936) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3195197))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 1080969475228434476) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412361) (lf 78074720927756) (lf 53331750412361) (lf 53331750412361)) (lf 8121131093)) (node (node (lf 11879587983) (lf 1144021519011135528) (lf 11879587983) (lf 11879587983)) (node (lf 1466519) (lf 806232303625043980) (lf 1466519) (lf 1466519)) (node (lf 6107586587) (lf 792711604440793102) (lf 6107586587) (lf 6107586587)) (lf 16980353213)) (node (node (lf 120409073901723) (lf 1008923977362178134) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557073053) (lf 1062947929088426016) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025212065) (lf 846764695573987360) (lf 123710025212065) (lf 123710025212065)) (lf 3326221)) (node (node (lf 10805829785) (lf 837768497206870068) (lf 10805829785) (lf 10805829785)) (node (lf 8412670172896167502018) (lf 129754385449040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056427) (lf 1062946276331012144) (lf 2056427) (lf 2056427)) (lf 3211591))) (node (node (node (lf 9597689991) (lf 1035935126880305176) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622121) (lf 1080989266974900276) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241820741) (lf 9395814412) (lf 6241820741) (lf 6241820741)) (lf 16443416757)) (node (node (lf 945853788618670227) (lf 954870335063883822) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120639513) (lf 1062947927746248716) (lf 8120639513) (lf 8120639513)) (node (lf 1567305453124927572) (lf 999877188910710798) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 17114718399)) (node (node (lf 846764701413228684) (lf 1144039662764933220) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341791) (lf 14765416540) (lf 4228341791) (lf 4228341791)) (node (lf 7852630117) (lf 1071944679627030560) (lf 7852630117) (lf 7852630117)) (lf 3522841)) (node (node (lf 6912598055) (lf 1035953269090599012) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453641) (lf 78074452492296) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167084) (lf 1071960072789737532) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375445))) (node (node (node (lf 13490004101) (lf 125357413072996) (lf 13490004101) (lf 13490004101)) (node (lf 12953460905) (lf 1117024662405972040) (lf 12953460905) (lf 12953460905)) (node (lf 14967038163) (lf 999876089399001100) (lf 14967038163) (lf 14967038163)) (lf 8523849851)) (node (node (lf 10671546515) (lf 878307492936286266) (lf 10671546515) (lf 10671546515)) (node (lf 12685107355) (lf 98415820800014) (lf 12685107355) (lf 12685107355)) (node (lf 53332690001999) (lf 792718202181648410) (lf 53332690001999) (lf 53332690001999)) (lf 16980517089)) (node (node (lf 52231030431759) (lf 6862900447727854010392) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738356260913) (lf 882808893070671932) (lf 35738356260913) (lf 35738356260913)) (node (lf 135255904018658) (lf 120958896275516) (lf 135255904018658) (lf 135255904018658)) (lf 3440943)) (node (node (lf 828759099802173576) (lf 1080962877219045406) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679555) (lf 96766150443016) (lf 1679555) (lf 1679555)) (node (lf 9372026984762366017742) (lf 999920069864292422) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 11879686285) (lf 9150611973642008690728) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 74772159971336) (lf 7449747535) (lf 7449747535)) (lf 2056439)) (node (node (lf 9961593105864873598986) (lf 878296496611885096) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 516153) (lf 882803942382665736) (lf 516153) (lf 516153)) (node (lf 16711753881) (lf 8707583856803861233678) (lf 16711753881) (lf 16711753881)) (lf 14020088513050138345532)) (node (node (lf 828750302635278472) (lf 1035937878545055816) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11658900734477227950124) (lf 1112518860668239898) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9371954918370892693662) (lf 120957017227296) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3383707)) (node (node (lf 1318945) (lf 131952670900264) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 120958292295750) (lf 1728707) (lf 1728707)) (node (lf 7315742819) (lf 129757136912476) (lf 7315742819) (lf 7315742819)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 11879702671) (lf 8265105209906579554348) (lf 11879702671) (lf 11879702671)) (node (lf 184724396580942) (lf 8781289767206029213708) (lf 184724396580942) (lf 184724396580942)) (lf 8389566517)) (node (node (lf 11879587977) (lf 900827139401121836) (lf 11879587977) (lf 11879587977)) (node (lf 1368215) (lf 16577036300) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 8781442890692871716878) (lf 16846135515) (lf 16846135515)) (lf 139104127525053)) (node (node (lf 981886983818403986) (lf 1117010368419266646) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100905906333) (lf 12616958003) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843421) (lf 8117450185926272122912) (lf 1843421) (lf 1843421)) (lf 3260687)) (node (node (lf 10805813401) (lf 131953878859834) (lf 10805813401) (lf 10805813401)) (node (lf 8412670172895966150788) (lf 135805658841168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792429613) (lf 1062946276331094064) (lf 68726792429613) (lf 68726792429613)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 1135014318682636312) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474381430828) (lf 1080973874617188416) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916741) (lf 129751768203276) (lf 14295916741) (lf 14295916741)) (lf 974951)) (node (node (lf 1243039678253383684) (lf 1116999921649516590) (lf 1243039678253383684) (lf 1243039678253383684)) (node (lf 16711622837) (lf 1112473779885522958) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 720660607472500762) (lf 139103053766869) (lf 139103053766869)) (lf 17114833145)) (node (node (lf 990895282651873420) (lf 1135033563021803622) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 16577822828) (lf 8523341855) (lf 8523341855)) (node (lf 130307497681093) (lf 8781713116566119088160) (lf 130307497681093) (lf 130307497681093)) (lf 3277083)) (node (node (lf 15503532199) (lf 138554572505212) (lf 15503532199) (lf 15503532199)) (node (lf 4899512329) (lf 8707502788712033533960) (lf 4899512329) (lf 4899512329)) (node (lf 9298240007367613317292) (lf 999906875724578884) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490135))) (node (node (node (lf 7379454317793297612932) (lf 138548935098435) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466419) (lf 9150621013826612281444) (lf 1466419) (lf 1466419)) (node (lf 14430150857) (lf 999876089399083020) (lf 14430150857) (lf 14430150857)) (lf 8523833403)) (node (node (lf 14429642887) (lf 1035935129162006586) (lf 14429642887) (lf 14429642887)) (node (lf 138001528610971) (lf 1062947927880466446) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825498701855) (lf 882790194058133530) (lf 69825498701855) (lf 69825498701855)) (lf 16711950529)) (node (node (lf 105014166282395) (lf 1080958478769815576) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221944865) (lf 1062952878165819452) (lf 35738221944865) (lf 35738221944865)) (node (lf 1108016365720846502) (lf 13153910852) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309873)) (node (node (lf 828759099802173576) (lf 1135039058096914462) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794255) (lf 9127460872) (lf 1794255) (lf 1794255)) (node (lf 9372026984762097385646) (lf 1071978764487606342) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3441003)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 1117024660258488360) (lf 15906218125) (lf 15906218125)) (node (lf 5302181903) (lf 1071931485487415304) (lf 5302181903) (lf 5302181903)) (lf 2056419)) (node (node (lf 11745353871) (lf 954870334661230632) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123072213014) (lf 990890333439754248) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117010369560772760) (lf 107761669537806) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980598973)) (node (node (lf 10404368998033136959498) (lf 1144024269602144328) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557187741) (lf 882803943993278496) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051105) (lf 7231916398394055458848) (lf 53332690051105) (lf 53332690051105)) (lf 3260681)) (node (node (lf 53330676293657) (lf 810742501396086828) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910847266882) (lf 135805524607046) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040960235) (lf 882802288686039088) (lf 16040960235) (lf 16040960235)) (lf 3547567))) (node (node (node (lf 1105927) (lf 878297595049787416) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 1080987067414741036) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 693631313797922828) (lf 14430150867) (lf 14430150867)) (lf 16712114405)) (node (node (lf 96767761825928) (lf 1035935128222482476) (lf 96767761825928) (lf 96767761825928)) (node (lf 4362543157) (lf 882803942651101196) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 882783596988366862) (lf 14967070875) (lf 14967070875)) (lf 14093884496544902529118)) (node (node (lf 121506840682651) (lf 131956429316192) (lf 121506840682651) (lf 121506840682651)) (node (lf 9298023808194401632412) (lf 573491) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7181475939) (lf 87966299504672) (lf 7181475939) (lf 7181475939)) (lf 3195157)) (node (node (lf 15101075617) (lf 1135012669683630144) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 76974940848136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590572) (lf 8781650074967428808752) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667))) (node (node (node (lf 9740061028098481635332) (lf 107213659275304) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879702697) (lf 8486511190180933402696) (lf 11879702697) (lf 11879702697)) (node (lf 16443416773) (lf 792710505600253964) (lf 16443416773) (lf 16443416773)) (lf 2023655)) (node (node (lf 1677910023) (lf 878307492533633076) (lf 1677910023) (lf 1677910023)) (node (lf 12416524441) (lf 12013649934) (lf 12416524441) (lf 12416524441)) (node (lf 139103053652125) (lf 10335338522) (lf 139103053652125) (lf 139103053652125)) (lf 17114800353)) (node (node (lf 52229017165851) (lf 139654084452478) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114341567) (lf 1112492473865175088) (lf 17114341567) (lf 17114341567)) (node (lf 129757741859012) (lf 11811815472) (lf 129757741859012) (lf 129757741859012)) (lf 3440927)) (node (node (lf 15503515783) (lf 8412471989217083588638) (lf 15503515783) (lf 15503515783)) (node (lf 13490487432) (lf 693629114774667272) (lf 13490487432) (lf 13490487432)) (node (lf 13503584176538450182222) (lf 999906875724660804) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293533))) (node (node (node (lf 1155085) (lf 878296495940796446) (lf 1155085) (lf 1155085)) (node (lf 417811) (lf 1117024664419237990) (lf 417811) (lf 417811)) (node (lf 15101255833) (lf 84671925010446) (lf 15101255833) (lf 15101255833)) (lf 16980598971)) (node (node (lf 1677910025) (lf 1008913531800387648) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026805) (lf 16577151002) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 999883785980395546) (lf 69825364418591) (lf 69825364418591)) (lf 1144052860462039232)) (node (node (lf 122606352326799) (lf 837756402578964510) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806208975238511067168) (lf 107764152664132) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8121016393) (lf 129755526299716) (lf 8121016393) (lf 8121016393)) (lf 3359031)) (node (node (lf 12550774947) (lf 1080969474959999016) (lf 12550774947) (lf 12550774947)) (node (lf 1925339) (lf 130851011411976) (lf 1925339) (lf 1925339)) (node (lf 16175194289) (lf 1071977664975962192) (lf 16175194289) (lf 16175194289)) (lf 3260781))))) (node (node (node (node (node (lf 90119) (lf 3309935) (lf 90119) (lf 90119)) (node (lf 128655344124066) (lf 9298059825442386935848) (lf 128655344124066) (lf 128655344124066)) (node (lf 15906611405) (lf 8781442887394336833544) (lf 15906611405) (lf 15906611405)) (lf 1007667)) (node (node (lf 11610988677) (lf 963877533244899358) (lf 11610988677) (lf 11610988677)) (node (lf 1482805) (lf 1112473779482869768) (lf 1482805) (lf 1482805)) (node (lf 16711950549) (lf 6493974567954688507918) (lf 16711950549) (lf 16711950549)) (lf 9372081034554964132026)) (node (node (lf 88520954929289) (lf 1116999922857476160) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860077) (lf 882803943590625306) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 1062934181703188506) (lf 140202699612319) (lf 140202699612319)) (lf 3195139)) (node (node (lf 122608365592719) (lf 1134993977985957918) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953559201) (lf 1112511166905303108) (lf 12953559201) (lf 12953559201)) (node (lf 6778593321) (lf 15838576710) (lf 6778593321) (lf 6778593321)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 7379562415175108132908) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 8707854069482969071624) (lf 14966972559) (lf 14966972559)) (lf 9224480056518695862450)) (node (node (lf 11879440525) (lf 131954482937896) (lf 11879440525) (lf 11879440525)) (node (lf 2023609) (lf 1112467182681440268) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 129751902421006) (lf 6241869851) (lf 6241869851)) (lf 16980549821)) (node (node (lf 102814874558611) (lf 1117009268907638868) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557138605) (lf 87968916832288) (lf 106115557138605) (lf 106115557138605)) (node (lf 1585320401323032608) (lf 8707655924293503942688) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244301)) (node (node (lf 10805829789) (lf 1026915283510263852) (lf 10805829789) (lf 10805829789)) (node (lf 125908377215173) (lf 122057803939920) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846282987) (lf 96762392526896) (lf 16846282987) (lf 16846282987)) (lf 3293509))) (node (node (node (lf 4764852231) (lf 963877532842246168) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 1080973873409228846) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995625029) (lf 96766418878476) (lf 51132995625029) (lf 51132995625029)) (lf 16980549813)) (node (node (lf 1812127763) (lf 878300895061114926) (lf 1812127763) (lf 1812127763)) (node (lf 8120705081) (lf 990890333708189708) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 1062927584633339918) (lf 68725987057755) (lf 68725987057755)) (lf 17114816735)) (node (node (lf 121506840682637) (lf 131956697751652) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592287) (lf 974928) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 990879885126402080) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424537)) (node (node (lf 1859747) (lf 1008923974744932438) (lf 1859747) (lf 1859747)) (node (lf 4899528773) (lf 8707493781512778776584) (lf 4899528773) (lf 4899528773)) (node (lf 132507057823917) (lf 990895278289109052) (lf 132507057823917) (lf 132507057823917)) (lf 3293521))) (node (node (node (lf 11342520455) (lf 116561320050772) (lf 11342520455) (lf 11342520455)) (node (lf 11879686313) (lf 9150611991234194735176) (lf 11879686313) (lf 11879686313)) (node (lf 52232641372183) (lf 882782498147827724) (lf 52232641372183) (lf 52232641372183)) (lf 16712114361)) (node (node (lf 10671562903) (lf 131954483036212) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751533025091634) (lf 78070023610382) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298154428528259072156) (lf 130852219371546) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16980582641)) (node (node (lf 34636696870927) (lf 864776900563173400) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 990888681219186736) (lf 17114325151) (lf 17114325151)) (node (lf 6913024071) (lf 107764756545596) (lf 6913024071) (lf 6913024071)) (lf 3293473)) (node (node (lf 3825606697) (lf 8412490003615593103390) (lf 3825606697) (lf 3825606697)) (node (lf 876635) (lf 720650711867850760) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 122052099571782) (lf 132507192058031) (lf 132507192058031)) (lf 3375457)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 1080987067146305576) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 882780299124572168) (lf 1695823) (lf 1695823)) (lf 2007267)) (node (node (lf 9961448981879698046982) (lf 131951999082526) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1098981675520925874) (lf 16577003528) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950537) (lf 720654011073822734) (lf 16711950537) (lf 16711950537)) (lf 14020088513050675347548)) (node (node (lf 10805780617) (lf 963880284506996808) (lf 10805780617) (lf 10805780617)) (node (lf 68723570810925) (lf 990876586591281178) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 107762877497376) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326211)) (node (node (lf 8191210140627843104910) (lf 1008898685977493544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 565315) (lf 12013142086) (lf 565315) (lf 565315)) (node (lf 1621361843262521384) (lf 15838576720) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3277117))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 11142112670088899641358) (lf 8265042159511796252716) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1513262256791076936) (lf 639588117598289932) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8121131061)) (node (node (lf 10805682313) (lf 878300894926897196) (lf 10805682313) (lf 10805682313)) (node (lf 1564839) (lf 9395658764) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 792711605111881742) (lf 8255135771) (lf 8255135771)) (lf 139104664527069)) (node (node (lf 837756402579759250) (lf 1026938375871692886) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472861) (lf 11811577904) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843423) (lf 8781496943784004911136) (lf 1843423) (lf 1843423)) (lf 3162383)) (node (node (lf 106113677910169) (lf 131953476206644) (lf 106113677910169) (lf 106113677910169)) (node (lf 7822338331541218279556) (lf 129750358917200) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 1071953475719970864) (lf 1941613) (lf 1941613)) (lf 3227975))) (node (node (node (lf 10134560903) (lf 131951596429336) (lf 10134560903) (lf 10134560903)) (node (lf 35737416605737) (lf 8486367067296275890234) (lf 35737416605737) (lf 35737416605737)) (node (lf 7852499029) (lf 9395896332) (lf 7852499029) (lf 7852499029)) (lf 9298276040562678857908)) (node (node (lf 3556974597) (lf 1008913530592428078) (lf 3556974597) (lf 3556974597)) (node (lf 12953526453) (lf 1071955127001006092) (lf 12953526453) (lf 12953526453)) (node (lf 1567320846489067610) (lf 1062927584633421838) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 17114587327)) (node (node (lf 990879889489084556) (lf 131956831207435) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341883) (lf 16577691740) (lf 8523341883) (lf 8523341883)) (node (lf 7315693637) (lf 8191345248612301635616) (lf 7315693637) (lf 7315693637)) (lf 3162395)) (node (node (lf 11342766243) (lf 131956697432164) (lf 11342766243) (lf 11342766243)) (node (lf 4899528713) (lf 6493893499862860808200) (lf 4899528713) (lf 4899528713)) (node (lf 8855504637150434525356) (lf 1062952873400860732) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359063))) (node (node (node (lf 11342651529) (lf 126456924700774) (lf 11342651529) (lf 11342651529)) (node (lf 16174686377) (lf 1080989269927690336) (lf 16174686377) (lf 16174686377)) (node (lf 14967038103) (lf 1062926485121712140) (lf 14967038103) (lf 14967038103)) (lf 8389615723)) (node (node (lf 14429642899) (lf 900827140340645946) (lf 14429642899) (lf 14429642899)) (node (lf 16845873339) (lf 135799216144398) (lf 16845873339) (lf 16845873339)) (node (lf 69825498701911) (lf 7231970438291049119770) (lf 69825498701911) (lf 69825498701911)) (lf 16980517057)) (node (node (lf 86441664369572614550798358) (lf 1080950782188306456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738356260897) (lf 1112496872717058108) (lf 35738356260897) (lf 35738356260897)) (node (lf 1108016365720846502) (lf 122058407919676) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178801)) (node (node (lf 101166882300070) (lf 1080966175753977886) (lf 101166882300070) (lf 101166882300070)) (node (lf 1794253) (lf 103363220307976) (lf 1794253) (lf 1794253)) (node (lf 9372026984762366017710) (lf 1062970465587003462) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 15906250925) (lf 1080990365681238056) (lf 15906250925) (lf 15906250925)) (node (lf 5436465167) (lf 990866690986786824) (lf 5436465167) (lf 5436465167)) (lf 2023651)) (node (node (lf 81605370723245044522893318) (lf 878300894658461736) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 516147) (lf 98415418064904) (lf 516147) (lf 516147)) (node (lf 1117015867253227720) (lf 8781370833098833657870) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 14020088509751603462204)) (node (node (lf 1269787) (lf 131954818703432) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696718380) (lf 10737836064) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 9371950412022486253726) (lf 122056528871456) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3178761)) (node (node (lf 35736342749209) (lf 1116985077034582056) (lf 35736342749209) (lf 35736342749209)) (node (lf 1859779) (lf 135804450734150) (lf 1859779) (lf 1859779)) (node (lf 8255283307) (lf 130856648556636) (lf 8255283307) (lf 8255283307)) (lf 3408193))) (node (node (node (lf 13221568645) (lf 107212853936152) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 1080981569856520236) (lf 16040468655) (lf 16040468655)) (node (lf 184724396580936) (lf 84671790792716) (lf 184724396580936) (lf 184724396580936)) (lf 7852564565)) (node (node (lf 87970460827784) (lf 954870334929666092) (lf 87970460827784) (lf 87970460827784)) (node (lf 2023591) (lf 1112485874379390988) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 846754799969337358) (lf 14832853147) (lf 14832853147)) (lf 9335178535360133824700)) (node (node (lf 981886983952621714) (lf 1144031966183538774) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7084401006900703232156) (lf 12617932860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101304993) (lf 8191237162221244547104) (lf 15101304993) (lf 15101304993)) (lf 3293455)) (node (node (lf 12953329821) (lf 1135009371148746810) (lf 12953329821) (lf 12953329821)) (node (lf 56630687899719) (lf 999920075568562268) (lf 56630687899719) (lf 56630687899719)) (node (lf 1639378441399517284) (lf 1071953475720052784) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457353))) (node (node (node (lf 747680011046158471) (lf 1144021517937393688) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1369129474381430824) (lf 1080987068756918336) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 121510330785989) (lf 130851279847436) (lf 121510330785989) (lf 121510330785989)) (lf 974935)) (node (node (lf 1243039680132431876) (lf 1135014320159031342) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 12953526441) (lf 720654009127665678) (lf 12953526441) (lf 12953526441)) (node (lf 121510733455517) (lf 720660608143589402) (lf 121510733455517) (lf 121510733455517)) (lf 17114833137)) (node (node (lf 990895282853224588) (lf 1144040762276560998) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953575611) (lf 15972810803) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 103365904662576) (lf 134706081079493) (lf 134706081079493)) (lf 3326235)) (node (node (lf 11745419427) (lf 139654084132990) (lf 11745419427) (lf 11745419427)) (node (lf 5436416009) (lf 8781289765007005958152) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 1062957271447289924) (lf 1957999) (lf 1957999)) (lf 3178845))) (node (node (node (lf 106507) (lf 138551552606332) (lf 106507) (lf 106507)) (node (lf 434227) (lf 1117024664285020260) (lf 434227) (lf 434227)) (node (lf 16711868629) (lf 1062926485121794060) (lf 16711868629) (lf 16711868629)) (lf 17114833147)) (node (node (lf 7895918115861830975622) (lf 900827140743299136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845856923) (lf 1062927585371848718) (lf 16845856923) (lf 16845856923)) (node (lf 69825364451415) (lf 882790194729222170) (lf 69825364451415) (lf 69825364451415)) (lf 16175079617)) (node (node (lf 122606352326811) (lf 1080973871932833816) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806208975238779568176) (lf 107756837699635) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8121016421) (lf 13153992772) (lf 8121016421) (lf 8121016421)) (lf 3326257)) (node (node (lf 101166882300040) (lf 1080958479843557416) (lf 101166882300040) (lf 101166882300040)) (node (lf 1925327) (lf 120955406614536) (lf 1925327) (lf 1925327)) (node (lf 9372022478413690945710) (lf 1071986461069115462) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3178861)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 1144046258022760488) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 990866690986868744) (lf 7449862223) (lf 7449862223)) (lf 2056403)) (node (node (lf 13892968591) (lf 963877533915988008) (lf 13892968591) (lf 13892968591)) (node (lf 1515699) (lf 999897532694511624) (lf 1515699) (lf 1515699)) (node (lf 1117015867253129368) (lf 9530032142) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139105067180253)) (node (node (lf 10404369013426501148682) (lf 963886881576763476) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 103916399665325) (lf 87965628260384) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332689952801) (lf 792721500045443104) (lf 53332689952801) (lf 53332689952801)) (lf 3293449)) (node (node (lf 1297071879269629976) (lf 837764099160358956) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 11953868501719538221060) (lf 120952453726259) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726115) (lf 882802289357127728) (lf 15906726115) (lf 15906726115)) (lf 3178821))) (node (node (node (lf 1006706695) (lf 878304192119652376) (lf 1006706695) (lf 1006706695)) (node (lf 12819226767) (lf 9371954890327439704108) (lf 12819226767) (lf 12819226767)) (node (lf 14698586323) (lf 87970325725196) (lf 14698586323) (lf 14698586323)) (lf 16712114389)) (node (node (lf 96767761809544) (lf 131954482970668) (lf 96767761809544) (lf 96767761809544)) (node (lf 3825639449) (lf 98415686500364) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 882783597659455502) (lf 14698569883) (lf 14698569883)) (lf 14093884496544902529086)) (node (node (lf 103914386186381) (lf 1117015865977405536) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298010295745849426076) (lf 1466438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15504023779) (lf 990879885126320160) (lf 15504023779) (lf 15504023779)) (lf 3227925)) (node (node (lf 8265006124671624773784) (lf 1026930676673052744) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217821732469624815622) (lf 630578719320277000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441399468076) (lf 8781713125362212110384) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3178833))) (node (node (node (lf 9740205143286557491204) (lf 107214464581684) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 132503030849705) (lf 1080987069293789256) (lf 132503030849705) (lf 132503030849705)) (node (lf 134705007206597) (lf 846753700457709580) (lf 134705007206597) (lf 134705007206597)) (lf 2023639)) (node (node (lf 5838675991) (lf 900827139937992756) (lf 5838675991) (lf 5838675991)) (node (lf 16711622825) (lf 792711603165724686) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 10335420442) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114800321)) (node (node (lf 52229017165847) (lf 1135043458626453624) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819325103) (lf 96761721282608) (lf 12819325103) (lf 12819325103)) (node (lf 134155788370116) (lf 120958090969136) (lf 134155788370116) (lf 134155788370116)) (lf 3178785)) (node (node (lf 8486285992611741450374) (lf 1080956280149180446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647235) (lf 8191047997842755108872) (lf 647235) (lf 647235)) (node (lf 13503516619794991923246) (lf 1062957271447371844) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342685))) (node (node (node (lf 147335430619140) (lf 878297595452440606) (lf 147335430619140) (lf 147335430619140)) (node (lf 1482931) (lf 12013461584) (lf 1482931) (lf 1482931)) (node (lf 16711868617) (lf 693632412638461966) (lf 16711868617) (lf 16711868617)) (lf 17114816731)) (node (node (lf 2214797321) (lf 1026927930309902400) (lf 2214797321) (lf 2214797321)) (node (lf 35738222026797) (lf 792718200235491354) (lf 35738222026797) (lf 35738222026797)) (node (lf 105784551419033653416149022) (lf 1062934181703106586) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1144052859925168320)) (node (node (lf 122608365609119) (lf 864778000343236638) (lf 122608365609119) (lf 122608365609119)) (node (lf 11806208974138999439392) (lf 135802840023108) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 8121016361) (lf 130855037943876) (lf 8121016361) (lf 8121016361)) (lf 3408183)) (node (node (lf 102266259734690) (lf 8412616109902717845544) (lf 102266259734690) (lf 102266259734690)) (node (lf 1053962173398220994) (lf 7231916385199915925512) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16175177905) (lf 1062971565098647632) (lf 16175177905) (lf 16175177905)) (lf 3309933))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 1080981569588084776) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 846751501434454024) (lf 14832738445) (lf 14832738445)) (lf 111830139851395718072385586)) (node (node (lf 11611119757) (lf 1008913529518686238) (lf 11611119757) (lf 11611119757)) (node (lf 11363716799950966136882) (lf 9127223304) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711852233) (lf 6936696425724523053070) (lf 16711852233) (lf 16711852233)) (lf 2072701)) (node (node (lf 10805780631) (lf 1135014321366990912) (lf 10805780631) (lf 10805780631)) (node (lf 35738221977645) (lf 98416626024474) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579551) (lf 1071941381092147226) (lf 140202699579551) (lf 140202699579551)) (lf 3227907)) (node (node (lf 7010483411371519295630) (lf 1144001177240715294) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526433) (lf 1062957276212330564) (lf 12953526433) (lf 12953526433)) (node (lf 8120770601) (lf 15972810822) (lf 8120770601) (lf 8120770601)) (lf 3440955))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 61026184060967) (lf 8412580083304722071596) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040714383) (lf 8707863076682223829000) (lf 16040714383) (lf 16040714383)) (lf 2007157)) (node (node (lf 10805698697) (lf 1116999921246863400) (lf 10805698697) (lf 10805698697)) (node (lf 1564851) (lf 806229005090111500) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 130851414065166) (lf 8255168603) (lf 8255168603)) (lf 16980484317)) (node (node (lf 120409073885339) (lf 1135023667417153620) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557138589) (lf 135800424103968) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321437) (lf 8781442900588476366880) (lf 15101321437) (lf 15101321437)) (lf 3260685)) (node (node (lf 106113677910173) (lf 1135001674567352364) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571875973) (lf 135804584968272) (lf 125907571875973) (lf 125907571875973)) (node (lf 1958123) (lf 990888681219342384) (lf 1958123) (lf 1958123)) (lf 3342661))) (node (node (node (lf 4764917767) (lf 1008913529116033048) (lf 4764917767) (lf 4764917767)) (node (lf 1450033) (lf 8486367063997741006900) (lf 1450033) (lf 1450033)) (node (lf 6241820755) (lf 103363488743436) (lf 6241820755) (lf 6241820755)) (lf 16443547861)) (node (node (lf 10403111059) (lf 878307492130979886) (lf 10403111059) (lf 10403111059)) (node (lf 3825541145) (lf 999897532962947084) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 1071934784022298638) (lf 68725987057749) (lf 68725987057749)) (lf 17114816703)) (node (node (lf 121508719763613) (lf 1117018065000661092) (lf 121508719763613) (lf 121508719763613)) (node (lf 8523358271) (lf 2023504) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 999887084515360800) (lf 1876069) (lf 1876069)) (lf 3473689)) (node (node (lf 1368103) (lf 1144031963566293078) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8781280757807751200776) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 999902477678067772) (lf 139104127590573) (lf 139104127590573)) (lf 3342673))) (node (node (node (lf 13490004103) (lf 117660831678550) (lf 13490004103) (lf 13490004103)) (node (lf 12953460909) (lf 1080990367828721736) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672278) (lf 76971183226892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2039993)) (node (node (lf 10268893319) (lf 1116999922052169780) (lf 10268893319) (lf 10268893319)) (node (lf 12819341499) (lf 98415820718094) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976408625308) (lf 7231916395095520575514) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16980582625)) (node (node (lf 52228882915343) (lf 6346391613663047041048) (lf 52228882915343) (lf 52228882915343)) (node (lf 9371810785588751483038) (lf 999895880608145456) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449927751) (lf 12617039932) (lf 7449927751) (lf 7449927751)) (lf 3326241)) (node (node (lf 3288670217) (lf 1080958479172468766) (lf 3288670217) (lf 3288670217)) (node (lf 12175328519692063621130) (lf 720650712538939400) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735727) (lf 129749620490310) (lf 140203907735727) (lf 140203907735727)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 8486529186987256873000) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465223) (lf 8191237149027105013768) (lf 5436465223) (lf 5436465223)) (lf 2007251)) (node (node (lf 9961593097067773902854) (lf 1116999920575774750) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134152768102578) (lf 1112485874110955528) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101141145) (lf 8117288046444081840142) (lf 15101141145) (lf 15101141145)) (lf 14020088513050675347516)) (node (node (lf 12416458905) (lf 1008916280780783688) (lf 12416458905) (lf 12416458905)) (node (lf 11658630518499585720364) (lf 990890334647713818) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 9371954918371161194654) (lf 10737991712) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3514795)) (node (node (lf 8191210140627843072142) (lf 1026913084487008296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 581699) (lf 7986610246) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 15972810832) (lf 1925227) (lf 1925227)) (lf 3309885))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567662002214) (lf 8486403088396713525292) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1513262256791076936) (lf 639588118269378572) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8389566565)) (node (node (lf 11879424137) (lf 878304193461829676) (lf 11879424137) (lf 11879424137)) (node (lf 1564823) (lf 12013633548) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 8191147080333092323342) (lf 14967087323) (lf 14967087323)) (lf 139104664527037)) (node (node (lf 981871590655615122) (lf 1035945575126450262) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996946589) (lf 12013928496) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101321377) (lf 882793492593016864) (lf 15101321377) (lf 15101321377)) (lf 3211535)) (node (node (lf 12953329823) (lf 1135006072613863476) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 135805524607056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68726792478821) (lf 990888681219424304) (lf 68726792478821) (lf 68726792478821)) (lf 3293511))) (node (node (node (lf 11208302727) (lf 131954482806808) (lf 11208302727) (lf 11208302727)) (node (lf 11215908654132681343016) (lf 1080989267377553466) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509879364) (lf 120955675049996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 991351)) (node (node (lf 5704687641) (lf 1035935128356700206) (lf 5704687641) (lf 5704687641)) (node (lf 12416622761) (lf 693632411363393550) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846287716436) (lf 1071934784022380558) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 140203773386943)) (node (node (lf 990895282853224602) (lf 131956831969382) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228243487) (lf 16577708126) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 8781641058972081029152) (lf 7852564549) (lf 7852564549)) (lf 3195163)) (node (node (lf 11745435815) (lf 1117018062383415396) (lf 11745435815) (lf 11745435815)) (node (lf 5436416069) (lf 639585918575034376) (lf 5436416069) (lf 5436416069)) (node (lf 9298240007368015970476) (lf 107757508804676) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3408215))) (node (node (node (lf 13490135177) (lf 16107724956) (lf 13490135177) (lf 13490135177)) (node (lf 16174817457) (lf 1117024664016584800) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553951382) (lf 1071933684510670860) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389615675)) (node (node (lf 10671546503) (lf 963877535123947578) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393243) (lf 990869989521514510) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690001951) (lf 846761397039104026) (lf 53332690001951) (lf 53332690001951)) (lf 16712081633)) (node (node (lf 86441664369572614550765582) (lf 1080956279746527256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738356162593) (lf 103358791122995) (lf 35738356162593) (lf 35738356162593)) (node (lf 135255434215590) (lf 129754989428796) (lf 135255434215590) (lf 135255434215590)) (lf 3211569)) (node (node (lf 96768366002312) (lf 1080989265498505246) (lf 96768366002312) (lf 96768366002312)) (node (lf 1925325) (lf 107761266884616) (lf 1925325) (lf 1925325)) (node (lf 8855513644349823500462) (lf 1071977664975962182) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 12684992653) (lf 9150620980841263448104) (lf 12684992653) (lf 12684992653)) (node (lf 6375989319) (lf 999873890375745544) (lf 6375989319) (lf 6375989319)) (lf 2023635)) (node (node (lf 10671480967) (lf 878307491728326696) (lf 10671480967) (lf 10671480967)) (node (lf 417815) (lf 135798813491208) (lf 417815) (lf 417815)) (node (lf 1008923978503880856) (lf 96766553096206) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 16980599021)) (node (node (lf 50031738740763) (lf 1117002671837872200) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557187765) (lf 12013797408) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 129753110380576) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 53328528793625) (lf 1134999475544096808) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 122057803939910) (lf 1613893) (lf 1613893)) (node (lf 8255299691) (lf 129757271130206) (lf 8255299691) (lf 8255299691)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 878288798956634136) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221903) (lf 9371909854331165917228) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 7231817308207136849932) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 96766553849992) (lf 963877534184423468) (lf 96766553849992) (lf 96766553849992)) (node (lf 2023575) (lf 846775145632071692) (lf 2023575) (lf 2023575)) (node (lf 14967070931) (lf 846754800640425998) (lf 14967070931) (lf 14967070931)) (lf 2089087)) (node (node (lf 88521223397517) (lf 1026943873429831776) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808194401697964) (lf 13154803780) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101304993) (lf 8707745996286051516448) (lf 15101304993) (lf 15101304993)) (lf 3326223)) (node (node (lf 15100813469) (lf 1008911880117026880) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768226848834) (lf 1071977664975962163) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639370194860933164) (lf 8191345257408394657840) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3162443))) (node (node (node (lf 1122313) (lf 86871888125982) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414440) (lf 1080981571735568456) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832804037) (lf 7231916387398939181068) (lf 14832804037) (lf 14832804037)) (lf 2040055)) (node (node (lf 1237015) (lf 1144021519413788718) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 806232303759261710) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766813) (lf 96767358402586) (lf 139103053766813) (lf 139103053766813)) (lf 17114833089)) (node (node (lf 1302559) (lf 136355549569144) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 15973376110) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260036) (lf 107763951239216) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359007)) (node (node (lf 15503515811) (lf 1144050655263965304) (lf 15503515811) (lf 15503515811)) (node (lf 12101424440460528091144) (lf 84671522357256) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826438324271) (lf 1071964470836248644) (lf 69826438324271) (lf 69826438324271)) (lf 3195229))) (node (node (node (lf 122891) (lf 139651064234110) (lf 122891) (lf 122891)) (node (lf 483379) (lf 1135039062794535012) (lf 483379) (lf 483379)) (node (lf 15101255881) (lf 1071933684510752780) (lf 15101255881) (lf 15101255881)) (lf 16980599019)) (node (node (lf 1253401) (lf 954870336271843392) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 10335182874) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938719) (lf 84667764621338) (lf 52232909938719) (lf 52232909938719)) (lf 1144052860462170336)) (node (node (lf 88521357582479) (lf 756691609286148126) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806208975238779568160) (lf 107764152582212) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6913040457) (lf 120959433146436) (lf 6913040457) (lf 6913040457)) (lf 3391797)) (node (node (lf 11745468579) (lf 9297933724652820332584) (lf 11745468579) (lf 11745468579)) (node (lf 1794243) (lf 122054918258696) (lf 1794243) (lf 1794243)) (node (lf 16175194349) (lf 999920069864292432) (lf 16175194349) (lf 16175194349)) (lf 3195245)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 8486313016404165951532) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989263) (lf 999873890375827464) (lf 6375989263) (lf 6375989263)) (lf 2056371)) (node (node (lf 927837191354310790) (lf 1008913530189774888) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1564857) (lf 1062947927477813256) (lf 1564857) (lf 1564857)) (node (lf 1117015867118911640) (lf 9530114062) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139105067180221)) (node (node (lf 10404369013426299748362) (lf 1026937276360065108) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139100906021045) (lf 98417028677664) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 792721500716531744) (lf 53332555735073) (lf 53332555735073)) (lf 3326217)) (node (node (lf 1297089471455674392) (lf 864785696924631084) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11953940559313576148996) (lf 120958292295760) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 8191237171017337569328) (lf 16846266603) (lf 16846266603)) (lf 3195205))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 16040583343) (lf 1080989266438029356) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 7231844329804901122060) (lf 14295916691) (lf 14295916691)) (lf 16712114357)) (node (node (lf 1204243) (lf 1116999921515298860) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 135799081844748) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 78070694854670) (lf 16846119067) (lf 16846119067)) (lf 14093884496544902398014)) (node (node (lf 121506572230797) (lf 1135030264486920288) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808193998979228) (lf 2023494) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772459235) (lf 999887084515278880) (lf 15772459235) (lf 15772459235)) (lf 3277077)) (node (node (lf 1335331) (lf 131954818383944) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 630578719991365640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873125) (lf 882808885755805756) (lf 132507057873125) (lf 132507057873125)) (lf 3211601))) (node (node (node (lf 9740205152082650513412) (lf 107214867234874) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460911) (lf 9371954905720602493000) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364932) (lf 846753701128798220) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2039929)) (node (node (lf 2080563219) (lf 954870335466537012) (lf 2080563219) (lf 2080563219)) (node (lf 16711622809) (lf 1112485874513608718) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 120956614574106) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114734817)) (node (node (lf 52229017165839) (lf 1144050657881211000) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325087) (lf 96762392371248) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260036) (lf 122057602613296) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211553)) (node (node (lf 1384489) (lf 7084324430306089467934) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 8707556831907562078216) (lf 745551) (lf 745551)) (node (lf 13503584176538449985582) (lf 1071964470836330564) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162463))) (node (node (node (lf 1206988890263601156) (lf 878304192522305566) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1532083) (lf 806221308240166920) (lf 1532083) (lf 1532083)) (node (lf 14430052505) (lf 693632413309550606) (lf 14430052505) (lf 14430052505)) (lf 17114816699)) (node (node (lf 3825475609) (lf 1035935129564659776) (lf 3825475609) (lf 3825475609)) (node (lf 68723839311931) (lf 1112485875318915098) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664121374) (lf 1071941381092065306) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1144050660901912768)) (node (node (lf 105014032031887) (lf 963857192145567774) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575585) (lf 990899676335603763) (lf 12953575585) (lf 12953575585)) (node (lf 6912811049) (lf 655430) (lf 6912811049) (lf 6912811049)) (lf 3424567)) (node (node (lf 128654538801314) (lf 8486403086197690269736) (lf 128654538801314) (lf 128654538801314)) (node (lf 14832738501) (lf 792708306576998408) (lf 14832738501) (lf 14832738501)) (node (lf 132507124990128) (lf 1071978764487606352) (lf 132507124990128) (lf 132507124990128)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p30955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ba40518c6a9c63104c2088f0517ca3c5429880a30826103477a8f1310421b2438b85110a1e0fdc1f683fb0cba3c6c6368ded004e38c42158241013e00ec790c1e700bd3c6e20683e107be16e477487f90ff631a440888030f421f6426784cd088610ac120809f0bea003c02987951c6a0ecc6314f15881a028c7898f071be23ba46354f139bea3ba46374be5882a104c7828411081a0f841ef8f1300f6028478a8be518323c342dc8f2118293c5678284111e2a0dcc78d8f251ddd3c6e78a8f1b0fb70f8478283730fb63c9c2dc47db9bda147c3ed4f2786e63c963fb88210ede3c02791c51f09991f6e78287db1bd93c8628f87fb1c5a133278dc4131e353c7e04f801b1e3b169c1fe4f1b881a3c6678486c91b0d3c562098411081a35047788d3f1a861b243fc87fb1022200c3d087d91e2a3c5e29685109e2b10342088d3f0826350c3648f091a7a2c841ef83f707da0fec26684cf0856110c120809f0bea003c02987951c6a0ecc6974f13848e103478583731dea20843b78253044a3c4604f8f0f809602f277ac3e10fee16e477a4f0d982e306c783c4af0d923c1a785c411082610341f183e11a7e350c76f86c91a7a3c262578f078a521442782cd67041636125f2cc8b188202845f24f0387aa10d2780c1e704ad3bfe1298225013e006477d4ee9804e3ba277ec24701793bee1888ef985c63bde2d382049deb31b41f1872301013bce25d812e8fb738c46368415198a0f7c26687db0fb21f5c3f0880310421ff43b987c30ebe095c21a80a1014630647788059034538c61f183df1c613bbe1f08df11dde371a778c3e11a8234ac777c20b0b713bb6013807e9dd73ac43e24ee987c23af2773c65d0cb21452772c42b07c60f7428b84e309c23b242218e7a9dc7197432c850a8adb0aa4311856c9d9b3b3403f4ee183de280276ec02700bd3b6e17581309d933b2476e8eda9dbf35047628c409dbb103c20984151dba147c76f4cd382f606046694edf9b0e0fa41f685170d92144464e817b1a1d3b761ff8403081e104c20a83e307be145c1f683e91bde330463486c90a22055c0c08ed919f13b6e764840f082610541f183df0a2e0fb41f48cbb1bae1b24288815702f606046978cf30a3e37442038c631db33b34753475390061d4a76bcc631baa0fbc1f482f9041e0204390881f0e9a0474171824104023b562f885fb04451d6e2fd85f081bf047408f80df0eb605ba769c6c90a213b4601a80728d371a6c35286249d9f0bb43424ecd8e423b2e40f874d1d0539fe3fa87fd103e1f843a687291cfd3af675e807e9d93103c763c4111b053b16345820f1c2b16e470a80809d873a843ed4ec186fe0e1c15c4ebf85060a040114ebd9c2a16e275dc5ff03ce280271fc02703ce38fa75cc241013d3ade07b819b00e63ad60ef82569d671c042f386fa9d631f843b94eaf82f61432756c7c70fba10bc1ef84ca9cf700bc73d4eab80223aa620480889c5710147154ea780ea00b403e4ea58a3e10d2751c02d010638542db4ea18fc21ff2289c4030111143e28983f30a1d3a7e01a83d907613a7616e81f2851b09f4168828c8e5b1cb440f87149d370a8c14f81909d3314ac27147bb8f760f9a74bc79f0f7d3a562178e938e561e443e34e9190221c62747c44309b939b673688289d1b1cbc745c8210fed3a26151829f030d3a1e41588289d0b12a40b3811a9d07030408d4e819cf201fa73fc07d0006046a3cfc8210f3d3926724839e9cfb38643904e7b80fa0e7473cc72b0f221e9a73bc7ad10221cc273ac7df103e1ef23c2c82b0f0939ce0e9856e9ce304340de4e4188a218923e6ce6d0f9905b60b6875b853639043ad432984fa0ca41668645051939be32d87949cdb20ac4094e6b8f2e39a640c88169ccb040c387881a852309f4148418d84fa0b34146418983120abc0c6479990421d7a388c7110f31202673281028e8b20643a247138e26202430347958a7a15ba3bbc795104e1dda733c1d90bca15c2732c74510321e5a731c6750c493986324828e9cbf0f0c54a474981ea0ae2387c70f0e91397613f86590cfe189272dc33302a50a2e13e828a851f09f41474e598cde0b9613b82e49caf20ac3e64e55873a034c729c7a31ca3200c39f4e4f896a04ba144c27d051127e616282bf13f11e4e32086b50ef7186c2ac460d8c861ad22b0c34306f60a6c3bd87928ab7156c30685609c9b191c2ab47f185b607ca385c70b0fe1392e7198e351c931fe4723c8110f41383601b8e0c9c8b0a6c721c76b1c8320643bf41f583a615c20f7c1ef054207d271fc07f1c7b094471dc72310421dba710c3cd1c4138e611a85ee9c6f079c1284e35871a1534015839e8e1301fc39287090f420e7a719c54d0b6d38c604084cd1c5f1c9c716c8030fb138ae2d083fc9c53166c1fe4e27838a1892174c21b0b9905ce17481730259389611580909c4712ec1fe407f80ea01fa710c03f00bd024603b80908f9f181c3e7882710151ea640f87a88ef720ac3bd4e1f808a0242517c567145d38763908e1b903e1cb2082c1050571386640f874c9c2f1d3c410872e9c2b1ff43f087288d23131c31886908fd31fac3f44e13886e119a708c3610cfe0bda707c427013d383620183ae9c170d140cc837a8ae707642b94e098aee29aa703c46f01d2127a702c0870445380e15d82fb06e9) (ReplayFast.packedGroup 6 0x10542098f311c620dcc73f87290e421c8c3f0881f10421dcc3a6875f04a6089475c80591e923c440ab81811c2a147c67c8f1b02393ae6662868b198138de636868b18d10166620840b072e3b24718872300b220840ab875f1c2938c61f183e11dbe34f270ac37303410166620840b072e3b2439587910f8e10d439188210ebe1ca43f0877317ca103478583730346094c12b822500b2027c0258f3a98832f940668c411d7238547a88ed71bce319c6f2841f197e14dc20683e11e3212d47a68cf71b9e39fc39487210e461f8440f88210ffa1d3438b85b70482151c71b83f70a6e2e345c880a7013e304c007803b00a6014401383b3075e3b0426a83c11c6206f278cc68707c60f7c27184dd0276110c78c4ed797ca0f8c20a8411198631ac29b8ed707f612d467d80810e521c843f0881f0ee61d3420683e307be03045ec811f02ae0b8c17f8253044a3d2e1028019013d3b5e34383e307be138c26e813b0886020476b8cfa9c2b2f9434383e307be12bc29584e309ba04ec2218e1518ce3c667a58cf69c2b12bc5f2840d07c610542098f19185a331c63e80810e423b4c40f81571c293c662098be51e313d2e0408ed7805a03043908725103e20443a6873d1dad3c66206817b014e12bc27483e31e323c3404080270e421c9440f88110e9a1cf478383e307be33fc0608ed7823e0c0c06a4eb997ca0ffc76b83ff18822f941f08eb91bce319c6e7802f1e953d3601783e11e973d4c03f4eb98826105429583ed019a1a1c2068eb9198e3b4c36481a5035e142c2708f2788ea1bea78cced318dd3ae6206841302f63c62620cbe51d7231047a48de718ce39fc39487e107c23c9a7a4cbe5082237c41f0841118d639fc39487e11e4f1ff42db8547048e02f47ab8ee5872200d41ec83ae98833ae45f280cd0d0e091c2578c4118ce34ec73f83730e5214a43f084e30ee6094c112840d0172334e05e804b1e99310606684131d722f943438247081a02e405e804b1882334c2578c6f0a523c1c7a584e299a70dcc257840d1cfe1ca439187e110421dcc3af8253044a027c0ab81810342052c7724c4188263c2c6208d431cfe1c8440f8cd29d730ffc5f28eb91daf3b5c7ab8de69daf2f942088f551be13ae66bf824701723d2405e804b07da2f940668687081a0f8c75c8d4118da0dcc0408ee50e521c8c3f088210ee61d7c12981a1044a055c04f4eb98826091c05c80bd00960ffc5f28d871d72055c0c08f2717ca0f8476b4f4987fe2f947a48f571bce10446f84f579afe3d561f183e1082231ac6e980811ea71ca43f087fd1c653d467a78de9083a37927a7c413082237ca7a4c247017202f40258be5081a0f8c7a48d4118da0dcc04087290fc21dcc12982251e9b027c7a5c18102953d2612380b9017a3d246c3804b07fe2f9412383e11d72055c0c08f271daf3b5c7198cf29daf0f841f183df0d9238cc76b4eb9881a3ae27a4c4131afd3d1e0ba8ef29e8b2f6467c4f4383ce2fc27a0c2e3040504c625d81309e7f07141024ed38a623b4a367c6cf0a213cf66f88ec51bd53cee1f183e1177a30647628c149e7319ec1024f378d9217c242cc859035e218279ac6390d693cce1ca86248f1720843c542d785ae0e2a041c3e307be1fd43fe881f0fc21d34394811b0006020a793c3e30ffa3c9c3f08c390e520202798c3e307c237d46378ec51bdd3cbe00881329e5b0fec1024f2b8886133a066c0cd1afd3ca625d81349ddf200c3c64be58416082463647db8f221caa066c3e1082a3c145f287db198a32d42dc87f5103e1d3420a80cd191610542088cc302ea31f471bc15717b138c607b805c819b10543fd88030fb238c466087fd0fc21ca473f8c2d080e104466184af06e61e343fc88110f421fdc410875f02ae0f740ce81a1062a145c21580cf019a38dc1ce8c7d197604fc741c45709bd39fe1f180808fb72f940ab841107c60f7c3ed817b02e23bbc67d80a31cfe31aa3edcbe502ae3c1420887db1b8e37240c08e8319dd3b2e1f183df1cfd3a0e1f08e370b7138563a68bd987c60f7c74147db9d8e1f6c5ec476390061d8a5eccf0517ca055c0c08ecb1c2a3ca40508bd89e530f8471b85b90142306271bc3e307be38da70acbe502ae3c1412383e307c23ca461c8e1519f93ca61f183e107be3c9c2dc8ed918d93c9e1f183df0fea3c9640f874d023a090478dc2e31de3169c11182008fb73bc43ed8d0e9dfb20843eb4ef197ca060477e8f0502ae3b2c1f183e107be3c6c2dc8ef119fa0dcc780876f10421d3c7414f238b4e17c278dc40702ae1fd43fb881f10421d7c669837301fa0672669c74d095e055c20683e307be334c1208f150182048278ac2e31e27169c102802107f93bf602b8efc9d97104c1f183e107be37d467f85b91c6f3b2c3fa4be5882a104c7828411081a0f841ef8be5198e33146618cb51e0e1b242dc8cc10fee1fe43fd88211022200c3b787ef0f421f647188c8b0a6214441fb83ed07f61334267842b088610341f183e11d8a30b471b80ad179d38de71b82250bea158c71a81e71976162c01b8ef58a8e0eca5f2c4131e0a104420683e117ca371c6e48dcb0b723c1c3fd8dc510061f647188d2b014e301c77480a318b938c61ef8f2297cb104c208840d07c60f845f280a71c6230647868c151d8a028c5de4e3197ca3c142088e311be2)) (q (ReplayFast.packedGroup 6 0x1dbc3fa881f0e9a106420784af07ba1cac66a89b89b9309047894cd586e6094c112840d14573c5418849b986e610340508c231372055c0c0875d1a0d26e678486d50dae28ac04389b88e571064207840d1a963c1c1dec15703022f6466a408387c2082c22a85b90ffa1f8439480590836103c1de80831cfe30ba1dec417081e39fc639408380b2082c1f084550b721ff43f087290e561fdc410876f081e091c20683bd1e0e1a640ab81850302020c1b98e7f04a62b0411282f71de1334e73f8bd91875020e621808319a91cae20c840f1cfe31da1dec20b00b2106420783bd19a5115602c84190836105c207840d0d0e1154203872b1996333c2578ede8e571154343805907ba103c20b8d47081e105c203837304160f840508c1f0e56376c1c8803703ce095c3b7845710420ecc3fb85470b6d1cae20b840f0142307c10583e1078e392a1eec4070832103c123840d095e2f9427184dd1a9604fc68380c10886106420780a118460f7422b8dde87bb00c41ee80fd078e395222ac6870416016420d8417081e1cac22a8ccb185e12bc26e84571b91115602c872b0d0e082c20c8417081e091c20683e307be334c6ff8c73174a2e9c6a383731cfe1ca43f0877304a6089478881571e9a376c22a84b51db2340a669c247081a12bc2718be518ee091c2068d4b06e639fc39487e10ee6094c1128cd28e57082c20d840f07fe1cac6178dc99e9a32f2395c3ff0416105c20783bd18e63d346ed43bd87fe082c20c840f081a0f8c1f083df07ba0ef463b8c651e0e055c0c08c3b078a153471987f50ff2207c408874d0f42046c001839e877b0ffc1f68419081e10346e486c91e0e142c0ab818108c2082c20783e307c20f7c1ee8e311a6233d41b98e7f1d961ca439587210b6e1f843c8881f0ee61ec43a68257023615e42c28007077938c61058f4c9b93082c123840d07c60f7c6a583731cfe1ca43f0877304a60894788815703023b646834dc3805e15343844c078996033677e87be80b338c402c8dc31b92033420a8cb51e0a028c6e28415196a34ac28f8eb91b7e100c01b8f0d10421efc75283d50142301a786c39107c20f7c3fb87d70b6e132c2a3844307653ae61f083cf1c6610d4724c7f710421efa718c0591b8610446e3852d00b2370c62e84130822371c0668415196a372c78282471c6205ec0538c07004e01fc39188210e2e079c71f83d500be089401d8e0e9c6f08941294e319b8a34ac28f822302aa268a066c0591b86105465a84111b8e104c6e580cd0d0e103471880a3080e091c5f2cf07030a2f92718c0591b8631742088dc7082a32d42098dcb1e0a37240668687048e12bc20683e11dae3c1c0ab8185030233bc5f28ecb07fe38cc6df4c1981a62e5638b873b90421cea031c063000201824efc2251c7d1f46719854d1c9111561c884dd08ba115462047b390321eca3cac0d50ecb204439e471b8e9a207c3ce44eb90321f42215c3950b520ff202cc0cd0d0e01642158de71c62082c38d8de5083e32fc0518de5080e1a1c2758f0d02ae34ec1b9841f197e1e5467b475d81fa2f640ce84f18e9a207c3ae44eb880e3c342068de5083e32fc69d83731ea22e4467b815b0482027c02884eb0a2e38da275c40709e2021c2718981096213ac237897e89e3277c4f189e709e21b844f4471b880e12bc29484dd09c6051409f87650a5212bc2068cbf084237a478386c90e36142a3b2c529080e12bc27181451a760dcc09f8cf709ba110c206876502ae1e565ec874d103e1d740ce80fd0142304a3b2c13f19ee03040a28d3b171a02847848c131c2203f401480d30e7a20443b88253044a027c043801903f910ae02c80cd082a10442158eb90f2a028c3b247959bd61a2c6f84765819a10542158eb91e0a01643ca815703022e546a08ded06e6147c70a80a10eca3064780c7e10ee63c025cac68b1a7a0dcc0508c1503ce095c3b788210e9e3d123cac0cd082a10ac75c8f0500b2028478b87951a8237b460c837317293c661208f22972b079c1ea82571dd63a923cac68b182a104c6f786c9172a10341f08241013e006c029852d001e144428783fb0bea1e541ea8e4b1ba20ebc23983b29e2f103420983ed1e2e3b1c6fa4f1787da104c206868b1bde3b1e3648f168857104420a8059019a1a1c203842b028a3a640518cc29d3312bc74c442b88563b1a786c13f096a3c2e29984e28ecf1e443b3442b80b2101c2098415019a1a1c20684af0856331c2948edf9e0e1b2427184dd0a1604fc38dc0f1030e0d64793442b8826016406686870856055c0c281810e3538de70a875f10421d3c5ec471b880e091c2068be50e35310639f83fc97cb12bc29486c909ba142c32e843b08ea116437d838b053a0a8439f83fd072a15bc3b0c2410be91cfe2d285a30c491c6e6a18cff06e62f643a6881f0eba067407e80a1183510ae066868700b23c14257842b080e10341208f1e88571034209841101423c3425784071a8614a41b984e309ba04fc2218cff01fa030401480d30e7a1cfc40888030ee21d8438d825303460894215809f0076017202cc0cd17ca310471b8e31082a104c20880591d723cc476f817b014e3cec013807f0e46208438b840d0482027c01d83d51e413b7e1f183e11e793b5e0bd8ed29c63379c3458de280b303346208e3717ca091c20683e307be) (ReplayFast.packedGroup 6 0x109c11b85ee9b9b00d41ff839108ae0f641d64dc98cf6080a66ac04d19a92f9603a8be499ab013c15c4cd38b22177a665c687196f151c2de4c5f85361dfc40c876b045d310621184af0a5614325d6c44317592e861e1802f174210c25f2c02717c9302602e871f8f221c7a5f2cba115d92eb623080f7092d2ea609d8e4e97431efc391807c964b0f242184aed879610c24ecc22503fd275e2d3823503fd275634584cc887b10f426049b989621892414ce111e31202e7a88417083237fa3c1c29b0f361e0a401c6fd1e6a1bfa3a7c8210e9d1ff62d48f3e8faf0ae40298239013d1e663cc87d68ff7079c03147f98e2e1c8e41087228fef1c8c41087170fdf009c1a447d984fe38423d0c7d910061e8a3c6c68b0b711dd601381e700fe38ec12b47739c76094a3afc23d05711d363f082250ee6094a17bc27f06be0bda39ec35907160a8c0c547198482383a22ac61b0b4a15bc2fa43e384fe0bda1eec2410b4e07fa1dec76303390dae3a680d3103e1ce206fc37304a501862d5862480b3016420780df00c2106c65b8dcd06d6028c62f436b881e106c65b80a7181200fc1f1820d004e020439188210e2e0f3479040df80b2106c2078c9f00c2028c0308059082e103c1de80df02ae05ec0b88d030e3231cc12383e307be02047928720862b169c10041e18f221dd206fc061014e016420783bd082e0f8c1f080df177e307c61084551d8a307206fc05901be0c5420783bd0e3210341f181e118ea020439487e10ee61e3c1298225013e006439e8efa83c3016406f8315081e0ef438c840d07c2078420787190e790c562078719082e0f8c18a8c7301023c04394431588aa0ef20f0c5b90fee1fec41088030ede1e3477f40df80c2029c02c840f077a1c641f183e1062a037c5df8c1d1d8a308206fc05900c20ef42078719014e0c5420b83e307c20f7402c8061077a103c38c840d014e0c541b5837106d2064c20d841707c60f7c39e875f17522eb463a80271dae020425d87210e46341440f882110521d3438b80df03c238823afc06100b2103c20683e107be16e43fb87f90ff6208440888030e2e1fbc3d087d91dd231c426784430a621b2476b83f707da12e43af86b50c82079c1e68e351c42319401283b28ebf1bec32f81e7079a38d4710858d18ca009477a473d881e0f8c3af868b0e7a31d23afc40f07c631c439ec02701021c8c410871706910c5620b840f081a0c547838c1e8e33082c6c6431586d2105c20783e308aa31cc6fe8ee9004e14dc040868705fe1c84392881f10221d3439e83151a0604ec25a84e11c9e06f422180bf01ee034a18ac3e307be0c5222ac40d1e0d0ef620784191b1d0c56060811e80c3016403083148693079c7104315881e35a2041c80b0c0d018602c84190836105c207840d07c20f7c04180611bee37fc6fe8ccb1a8e1a2c10583730b721fdc3fd882110061d7c3c687d9062a0c44267882902ae1ff2030c05900c2103c6c640618692020c02c841b081e0f841ef820b077a0dcc030815708aa332434585b90fee1fec41088030ebe1e343ec83150ffa133a22ac0610302055c105840f07c20f7c22a87190b721fdc3fd882110061d7c3c687d91b12133c1b983150ffb033c0ce471986e6082c20683e307be1a2c68086c90e3204743a6881f0eda1ff238ccba305c609042d387188ffb095c0f380a1183911561058419081e0f846fd868b0b721fd440f874d08a901861b9820b0832106c207840d07c20f7c0308aed1992333c34585b90fee1fec41088030ede1e343ec8311099a0b8c28b86c90a220fec71b87198bea08140e281c30add018620683730416106420783e11b1e1ff4050840f0d16307401f83730416079c1e682570ee2204438c80fd00c11ff62dc87fb10061e344dc43bd8416020c02c841b081e0f846a28c8d0d1616e43fa87fb103e200c3a6878d0fb20ef402c840f0832352c20d8c8d081a1ff44dcc31110530b8c40bc2410b4e3d2a3fec059081e10646a586c906d60dc459280831a8a105c20683df099a145c28884bb0972053c29187e70fca2064415881710521b044ec89d50dca1ad44eb86270cc10d260418059082e103c1f183e106920f766fb8c731d8a37f21a4c08300b2106c20783e307c20d246178cc91d8a33321a4c059081e106c04189b906e61064123840d07ba01642078083083626e420c83e104162f940ab818106921a2c2dc87f50ffa207c3f0874d0e52334a1a4cba1173a31c41a48d0097cb0164207841901062f94123840d04823c425f2c3e307c237ec7628c7693730f8c1f08d491a8a3b14621408380b2105c2078d8b0a4e020a22ac419081e2f6468343dd97522eb463a82091cfe1ca43f0877304a60894788815703020d24682408380b2106420d8417081e091c206808317522eac6fe8bad199a38046a484af1e0e055c0c281811a0a0d2463a840717ca1a6417b8dc886930dcc1f183df041239fc39487210e461f8440f88210ee61d343af825304ae046c08e819d03920d2406282c70536390c118408380b2106420d8417081e10341f0820b08aa16e43fa87fb103e200c3a6878d0106101c1ee8aed15d6332c6678c8d095e3c1c1b9815717b20c4463f82e3027e04cc271801f01921a8c62043dd882e103c1ee8d8a8e5710ac31243dd880e0f8410585b90ff6200c3c687f71042))) (q (q (ReplayFast.packedGroup 6 0x1c02e4fdd81823f7280dc03d00623ecc73f8f6980623da280cc2f50d09405e2d58f549fa3057c28d8fd0a02b12fc25e90138aa615543125011807e00a41e68fb3201f1c54806c7a91d71402e0858fcb20131cdc3ee50078b560ff2802c5dd100a1cd2801c03d1f9d4006014803d1f661c5c38a874f1c363f3a7ffc1591d093ff609f8ffb84260222798c079071e01140ac800d1e613fe629384dc9fef10142e64ff58b2216da7f2c0350722100474f83ad0aa63e3c7f28f548223044408482b89fe71c8c7534eff894a3f7428d8e191dfd3fc60ad88209fdf19042ac4fed895e38aa7f5c41d0ef93fa644c8583122d3f9e17181188ebf08e43af41838306061415c410b8a36042a7f2c4bf07f93f8e38b8fe18e463a8a7efc4a910413f760ad84a90235207e2c8881e9fb714cc26e4f7b9ef63eca7bac38d1ee93f66028805305713f5e7ce83fc89e313c40cf4fd5894a056479a811a9fa71cfc7114fd19f96067c3b1c7630e653f2e20f8fca9f9f05645ec808e9f9b03040694fcb82be023a7e4c46b08813f1e1e28fba9f8b011420d8fc382b23f060478e1d00f93efe2cd8e229f7b00f402e4fbb805e15347dccfa100f93ede2d38e229f6b3a447d9c0fd00b93eb62048fac9f6300dc10d85129f5f07fc00980889f5b086c0444fab9cf210e27d4c1c50a893e9e0b388109f3f3e7c70f4fa5883e059c0494fa38832159c1db4fa19cf20e7a7cfcf6f0e5d3e762cf859d0c493e6e2028f869f3308544eb4f9781821fca7cac1c50ab93e4e2fe86a70b9d3e461dd82250ac617ba7c7c59f0b3a3d527c6c58113293e2e12082049f130e4420083fc9f0f1a9c2e84f73883e3dca7c2c3bb1cee387a7c1ceed0ff23b727c0c5a1042a07fa7bfc171013d3df625e86249ef33de43f74c0998121ec27bdc7f900f93de63fc8eec9eef1c8c7764f75889620927b9c167011d3dc616e81ec8eff112c06945998efe16627b7c72300fd3db62028f6b8d4e17227b4c44b07393d9e709872e9ecb1c8403f4f638e021bfc33a86189ec3069404f4f5f86c219fc30c4eb988323ae27aec3e907ea17327adc59b0bf217327acc1c504053bee2108efa8e1b0e3401f83c70e1a1e9c1ce4f5789521eec3aa811a9eab114c22d86249ea7129408f410b8946132a082c10b02093d463d38f4f8fb601f27a6c72100f93d2e3d4879c9e930d741f14e27824e12f425f8e2704053d1620085550ba2190c1d94f418f561c8c03e49d9837e276279fc6c90a153cf634182f69e77386c0474f358ea61ccc0474f318e5e023a792c53509c53c863cf86d09e3f084c4eb4e238846388a78dc0911e331cd475882509e2f0eb478ac6470ab13c4e1ec83ac9e23110c1d94f0d8182129403b8f09044a0244397874f001a3b340df8f409e1307fc10081bf05c61c1c3a8811e9e0f39fc1cf4f058e5e1d3c780c0c102351de63bc870f02053bfe3ea84ca9df700f47124ef58bea143c2b18461077d3b7e252811c8a97152c3bf47898f1220ca76cc5b907ca133276bc4bb100110e622583a28187111c23180c308713b4e36486fc80173864252811b00161df2766c4a51d97030408f4eb98ace0eea757c8050f5d3a8e013807c9d0b00f40474e7b807a0242709c7230101382603f80010121381e11181fe9c0708ac70f4dc382ce1fcc5f2c007011d2c962c8822b0bbd2bb601e87211c360242415c3ff1d3d209e213881688ab184c22a482580ea39ea410c0791db1207e03a8ea28e1300bc38448198cba381a408c02d1d5d203e2078be4901b103c592480b881e2bb2403c38d1b8520062118ed28d9f108c36747f380f23a121cec38d07390e861c683a087470e341d1439b871a0e6a1cfc38d073d119e32a84668fd7195470946618c9e1982234c65508d11afe32886be8d83194436046bb8ca21aea35ec6510d790efe1c783be824301e4090411980f2046208fc079023d047603c811c876f0e3c1db43bb871e0eea3f0c5751c11046e03c811a812701dc049428784ea0a1a046c0770119025603b8094811f01dc04743b9871e0ee23efc3411c0501f603a807c810301d4040479b8f36202a3e9c4271e311e6e2078f4e8f23108c78347898f361e223a5c79b0e951dfe40c877e8ed320643b4470d8f221c323aac7910ea91d063c887408e6f1e4439b43e790420f9a006c82100191f263f587d28383201c0e047b5900e1ed2041c82701051ee641388248eaf20ac3ab478f8fc21e3a383c8110e0d1eb640887ac8efb207c3be4703903e1c0a3dbc81f10011e0640f87de8c0f203c303477f901a181a2ccc7f30b3110e63e4843887cf1ee41f3477d8f6e0f9a14dc78105351da63bf829a8e0b1df414d41c18ed20702006c70500191c36386800c8e0f1c1c00647038e06003270fc41b00ee387a74fc035075d39ce1c88e9e9ccf196c7394e358cb6399a4fcc2c913f107d632d81f48da30f4c71a46198cb21b42220c39308810eb61c883ac81970a0c065456f8cb615ba2b9c65b0ae515ae32d856a8ae3196c2b84545872a15121d5c39107550ece1c883b287630e441d843af87220eba237c65d08dd15b630c856c9c1b0e447064eaf80ea3b32741c01d03f604ca73fc79f0e2d395625a8e4b8a6a390a4dcc4b31371390e1ff8e829c770fa41f984de900b1f844024e378722115c1d94e31884a12bc2958eae9c23) (ReplayFast.packedGroup 6 0x25e65cd83c9175d151627081bd096a12cc5328369095e15144ed8979016e2a9410389eb04a61db47588e1b0f8a2b2464f880d15a210c41ea8bce95a310446514ac99f4a362c70f841508620f5460b49eb895e03044f58b6921b22b7a4f5c3fb13d52ae601e805e954b0fec1f680890026080a4bcc28b095e0fec0568aa512f22ae41038203038a2d4c4dc4ab99572261453b8cb0957329dc6dc497998f230c44bc8c60954b12bc25083fb15522a944dc81c5156b088c1014aa5956a094c3b7876d0e46386c0408aa51f4a2b2255acb6915be3e9c55a4aa987f6081c10181c513722aa4105820f18892aa65ad820d1571276e25a83fb13b627ae4dc89eb1f51276e57f8b031626276c10580ad04a62aa44f8ce130edd276e5428ad3161625ee1ea803d210d15160de84b50966299425783fb07da0fdc140862312f6080c11180ad010a15640f68ebf007615145848ad115060f5484345458a8a0f040608adb210e43645d24545875e27fc4f6854513a6059c5408aeb07a22b8a4e9cba507aa2a722a2c9db0b0e27c20eac1bd0b5e26cc36b84b509660e14532837f070e0fec1f986f70bde196411d89d303aa15141014a778ee60202384c38d0e11151637b8659037a0e141c48223015a02142a2497b92f62c42525d08715b515161fd8a4f1372292c2a24a4f87ee0aac02a8ebe949727ac27049f39b3e436465449eb88ae156a4e9c9b30dee196425a84b3070a29941c490ca93670fec1f986dd0de217aa2d7c6d709c206f425a84b3070a299432d90d7219a11d432d81bd06d20e141c38389096a12cc53286d707f60dfc86b81d50406081c2d789b904fa138486684870bca26cc5808b1108ae155c4f549b3895e196c4dc897b09c2274c22b85570cb626e4270845704fa26cc4f6c54d166d274e2708d6908ae26fc1e78b6a930b030486c497b84fa2bcc5b98bb912f3059c4bc45af8cb6435c86685e5044a138425a84af0a7a115c243828b0b5e26fc4bd87351d62094c6d583c91b6525ee86283c91c3e33324bcc98512f20c0c4bd488d82ce22322d7c4b513da16bc4f989d319760f244df49f39ad232f42a689b293db27ac67889d319d927ae4d9854d19b126ce53b8a4f0606292a2d7c9b30b5d274e1e789d2911b27cc4f5830313d916be03b84af094235a420a8dc11f4a059c39789f313de22342d74dc19b8e37041e489d38a9a298a4d9c9d3135a0c0c4d950d99f4a1fce70b87f2a1af3bdc3fe8281137143362f485e50ded1b5e0de84b509660e14532838907f60fcc35384d30d461ba436b86ed0bd6433424c50d59c3e2e5c7cb8b0683ab0fdc00e8019002603d40ea50d3a1a6286c2c28a74a1a7161c2c08a10a1a3335403950cf9402298c2c18a6aa19b196c865c4b1095e0fec1fb846f055603cc07689b9038a43261018023218f021411150c59be233f47d28cc4a18712cc25a83f3048202ac8608f3d01463bc2860c1bd14ca205a85fc443217542f62c884130ef93cee01e8f3b0e4142ee21a85b70782151c1d8475b8d921d6a85cc20d0b7114360ab850ca16f1c8c39c50b59d4e42ce71784caa137426c1e190b18f7e42be3cf8f6889cf01141dd44e189c20fb427350ad808a0ee2855c4bb02ea1432854cecd01aa0c0c26750a78d16133a852c4a51e01428e10d90a18b42080a3aac7550fb9427e1ce87a1099542767498432a1370f0c82a509987de0fb417590978266425600e8202a12700fc1dc50039d2e0e7239cc02f00f9174e07e80c101a61ce470d8e192005172e2e583ef0ba515ce2f285728fdb073c0f646798e961fb20eac0231d7e075415c467781b2065c081419f8cee19e41fe415d86a21af207cc15d01f2067a848c3c3085d423e1c883ff07f929a6203814509bd29961aa83e294c319ac35e4a03868e0dda1a2c34506ed0cc6198828c85ef048c17b49ff94c2280c4ff857513f9298653285830afa2982532ca690af22992846c34521170b143308e6b06ed42263e08430a10f10542189059012142162cd85cea06b01dc0b384a9206a023a841c4af08460ff283bd07717d942064dc869d09b941de83b8d66a0ff41543e08e911f6541f62098430a0ef41dc6aa507ba0b2387a83bcd6920ee0f040588fb51a1541e628c842ca0ef41dc6b447af807e41d475c458b8b161c2c3d75077901e311a83ac7a90f7a202a30cc3650c3141ce299904ea0e3163c34385cea0df1df43fa85b8a0db04ec835c4b509bd41a61128e1ea0cf14a479f4fb380523eca832c45108b23e72831cea31d264152830d053085d417e087810705713cfe2118f3ea0bb3cec38a505b894a132a82cc7370f8d3cc60608f30a0af056404750558a3e10ba829c71f0f8d410682083baa0a311048094f7b807e009c7bd504f8d4e1372826c7ad0f81412e212850ca09339244065047804e2034822ce9300fd410e25283e69eaf03047ab4fb5805200fc4068fb50f8141062bc8e20a07f386c3b6503d883e057c04947d1871a1f4281dc79d2073386c8134017802e01ca81bc4bb031d40d639b87baa06719241454f8b8b4e3e2a818c5470d0e1742817c67b07c540b638f805ea05714f431250078972401a814c4b9096e404a2d7c5af07cd409e022841b011d409611580929c4b1084712502388963da43d0810aa04308ac70f87310f5a3ae280fc7a30f4e394438f901d81a6)) (q (ReplayFast.packedGroup 6 0x8fc1f148298e023acc2fb8ef0874f01a408688290c2209fc0fd8241046a0a041fd820305520aac16f84b1095e11bc02a8a4f006e25d41118c3103ee0e9c24a48298c22188c2ae8828986f3a5c2174bcf805e01fa589c415012120a6034810d16862a0441449f393fe17944f94a81879e0f54549482980d20a041fd827f040618440fd823503ee04341fb882900763afc4ba90c694f32b6c536c03d151125d6308829d04fe051c4ba482980d209fc30881fb03ee090411280f7168629b453c882900ba1c5c3cf8dc1073d29e68438a8094db421c571482980562cda16fc6570cc601a416f84b507f60fcc083848b105226e44e989ef0ffa1f642f886e5036701a40d984e08daf30dc36b8b13181927be11d823f0571274e0a386ab09c120a613e827f1052051c1c286ab067120a633186230cae11741fd827f040601a40868493091620a42ae84af020e12d415381fb0482064411a8bcf09c21a9c37286d31b82298c53c8a6d13de13cc4e94dc193da2d425e7c4d7028a2f3a414c45d07f609fc101820703f60904112862307da12d425783ab075a15640128037105201fc3908e1b1c3243546e041f78d4e07da524c20d1491041611d823f020905de1018235044501a60bb866300d1370e70c8e1b083e370a74dc7530f85381e39187bf086101a674d8e0702ee12d42598069028e051426b84d50c9a384c7408ef11d660e1c1444e9b896a12cc0348147028a135c0bb863b1c26381c7408ef1036a3aca740c7d914ca1bea709c3890bf61c02703c17700d2135c2fb81f70c7633560da8700956b15341e7839e83ab17dc842417787e60fec25a8069028e05140bb84d503aa07ec63c845d156a080c10384d709aa051463c822519aa30ac25a8c35095e26146284dc780e207ba66ac1f719aa37062a384b10966327c6e08adb202537066768c9a99ab335411284b501021c8470d8e1f19b53356016822519aa12bc03f87211c36089470f8d8299db0f3c6304cd59f4a436439780031edd31e632e865709312ad60ea81fb046a01a40a2814707f6117455a4c61805e3ee25d7c0ed004520a65538ac7130a2a8a22ec281038a26e20fdcbaf21ad07561fd84b5096601a40a3814509ae09fc3ec83e314ca1bf4158823f0bee17ec4dc81c51c0d05de1208f61015600640ff8ef704fe20a42fb822280d312cc25a83f300d209045d781772186430435381f71e7a075486b417780d22dcc25884b507ee0e143558217037a1384053809702ee3184325845d0672032c01c81fb0045318635584e1042e09045d790d703f630c625884b507ee115c065803900452ee63a9872700fd2ebe1fd83f30cb619642fa4b73848212c425a83fb03fe080400c8281038a383c0d78f3d0d560cfc270864b1372397432b86fa94af192c1474a53841e3552524cd61148b08246b749db911a314a4bac3850d56197e147833883ab1a8c32384e0811b00f404640ef86c60d7c77b408588b226e2034c4af096a07541fd83f700d2138435386ab0d463cf4042819105560adc07780eb1372435c0e282352191162627687ea812b3a1c3f2408585620d8c86b406983aa12d4257845900d20644158836306be435a034c1d508b230c422b84d3088612bc25a83f701ae0aac15b80f101de03ac4dc81c50046162438084871d36021401281570942064c01c828f016601a432f8207012a0ce40fc8ced149209d452b8a5312ea280432a82c3148a0e8612581c90ac10256103815709420fec1f68f3d04463bdc2e482250a8e0e8404a89db18ca2dcc7b2409599aa2ee404a8c78874330dc1d08baf0f3a2ee470d87a5882a024a32fc3fb0cbd02161fd8085051e197e101833f1e7916261fb80eb01de0adc15589b9038a008c22183fb0bee1624042855b03fe17947d4458987ee03ac07782b7055626e40e280230bf617dc01280f1095e12d40ab84a107f602dc035855b093a3ea432f85631c6a07fc1038ced18c22b446268adf0f4a391c38587c10b1210c4406854d082a3312630cc61189201fc408872319e633c63df880c99db30dc6308cd5879231e6631881119e5318667a881118c930de1e783c513b530c60d781d4979f07dc1114bb99856204463d4095812a1cbc391874f0f3e0e8403f8f01186d2ebe4ed8b730e421e741d0807f18c92dce70d8e19012a3c0463f4095808a106c04a4b5b8dae2c4c60683c518252c4e1e983cd1b9d1b5e1e783c907aa302a0eac6d709c211640ea4b03882a10c257fce9708612b7e018839c95a710c4018900293e7434c86749b383ce2fe2446c20d0416311a0fbc3fb07da17dc2e441d58dae06f425a84b3070a29941c4837f070e0fb40ea85f7210a086c2d790d703ee089425a84b314ca0da42fb85af07da421410380b705160fec1f685c90a8e138422184b5095e12841fb84570aba188c66a89b3111a27cc5698cd893e702dc4df806b004602fc4f98ad395a20e6c3d28e471d621f04129880d18b52b460178ac99d020e724f9c9f304a61db47588e1b0f8a387c65e89eb881e10c2446c9db111a0e6c3d28e471d621f041298431082a32aa4d9c9b313b60f3c446ccbb1ba633cc4468dbe93b733dc6338de51f4e32fa4d9c3c9078a35a467a8ddb111a32f22d7c3fb07e6151632d86590bd5075636b81bd070a0e241c383fb07e616bc4d981d50dc217d4112823b0a89) (q (ReplayFast.packedGroup 6 0x138a88ac07d041244523cac02f04f609d43ca8738a2cb0d5c12251638b421acc2e85161879e0e7c74b907ca2bf0f3c83e5095894613f273ac2eb212a04b22ebc4a30a32175c86a8e7509fd0c3e104830ea2bb19242ab515b846a43227a9c27b04ee3d4a8acc02f04f609d4753844b0f293eae0178fab1d4d1e563ca8724904b0e344125157841a0202289c0370a25455607e80d0a2a709dc13a868b06250c3e13b8275061d45462599012861f0dcc187514fa16241528a6c40f079641aa8a5c4af1ff1452625a814109c905ce09c8172a28f146c8a2c4a32169450e3ed8ea6a043011481051419cf2020289fc20d227b3a4c87e513b844a41ea74dd1331d363f722f9c5f309fd41e620890789fef16847fb502d89461332799c3931e65201e1068806a03b0f4c0f3902d0da13ab601e83d31f651d0628f83d10056112c07e8ead0e3e1d0480e501787220ff42159016a273009c3f787f9209d44de1c784a3082e1df289ac4b50276392a899c51d086944c625184ce902f132c2088e2d102d44be2d081fe9e7b1e9c38f87fa9863101c618412b82563cf2896c20703fd42b61e390aca25700dc22b8dc08fc7057c20f851b09461f8a894c41520a9449e20f808ea05b40b43d34feb89463faa892c3c91d711e261e68eb88be70d3433982e50f121af22f6c5f307ea17b2146c64b0519384e16581fa832303c40c8480981b20b0c404834485171914145462d8c5a384a891c66b0d7d3cee79d8ea28bbf10842ef508b8c52422a890c52b0379447e35584e2a23b19cc35f4fe3804e00f47f1805ea2370b3c730511993d63a4e749808081b7151c63040438082010c3b440c581b6031288bc2d30c7e0a2a7c8c41b1f2144561898eef9dde1c9a062c0d9018a0f7c04751138d66173a4f8c9f104ad44460ec8244a21f1b340be85108fc71f8c27e510d83a607b2885c80d21121ef2884c093207e094a775ceeb04a5441e0ab90a4a0f741ec406510584a20b041295103842e06ca880c13f011143fe1048080a1bf105401e81e721bd3b6e25a81411db5031606280d902353c6677d822b1e3106760ac837301fa06721d3c41f074d1d7620a90fe833b1d740ce87631d0943fe1ea8430a1fb147c21950fb87f217d287cc3cb1f65414e01f83cb20a6202a87bc2d1051143d60ab90c2a1e71f0474890f181fa018a877c5a70be9177e2ef8090a1db011475c40cd819a1332875d0e30861417682e805c9fc33f843df50e9807a3eca2efc735100a177a873c56b0ae2186c3fe842b055a12ec1f150e58a7a15aa3f1c7e30e6e023a871cff30f7d43861ea8415007a10c4829d05300bd437e1ea843120a63b7286ec135003a07f2807c03f079a403c71050db845638f404050d9859e0a22763c4231d8d38be7178080a1af427475350d58a32434e20884329d9310c47648434a19f00d41d84ebd8d16164475e50cd84ee0d2c3c1504180561efc3de87c10f3e1ea47489041073d432e2098432a1930bac100508988364222863c82f0d7d2ad61e78aff15693e460228e1b0f523e4404850c586e6095a861c4a502353c4e01984031e25430628d84a313a942ce01583d1073942263d48e1b008a42b404784610a1941ce20283fb0b821392835c03f0775418634385b4a09f083403f4fb9899a3d3c3ee4e7d9cfa01f27d2d0b301013dbe2578ed5880a41ca74ac405209d1fae07087ea9d0319ac35d4e13857e1982077c0ef031d370620183ac94af00b452b4c31827e41aa0f9c06d05b62ee415981f2977301b416d811296e7060409a4aa981ee126252bc07d149f103c7034a49807a105402e8e9121110ece01b83b293e700f420a89dba0c201724bcc819092925d601f83c700b920a621782072089205e3e1842e8fe33a5403e47d9882a122236bc1590231193e01a83b28bd3106c85644d3805e01f439187bf09130f3c21843a782ce3a1216fc3ff075507ee315866083ef326c2a68ca48367101c0a48088835b193c16580d90ed105de01e905d00bd039e060802d1772047a034ca4913b500e601c86ab0d4605dc07384d70d4e01a41118b73021a02da0bbc4b507f60fcc11a85fb03f604163ec85f081cf02b401c86ab09a605dc16f84b1096612d425780e707c60abc237810481cf00e435183a705be01a40fd823b01ce196c2f485e509121bfa073c0390d460b7c35380ad09a605dc1d383fb01ce1974082c3db092900e603481b905be06cc26a8039096a12cc5278a57020a3a04759845903f504161c28974807306cc0bb83a705be0fec01c83850e021bec2fb86590bc61164073c9b90ab63ea201cca4f03660b7c0bb83a700d212cc25a8e81035a17dc0fb85af0c8e435c22e810513de00e40734489820e3b020d6c2df096a12cc7408e131de208ec034882907e606b440b81b302ee0e9c22c810d020e12243f88ec10c2a393477884b5095e12844f9897915521b5a527c10f00d125d610b833e82ef115c0d989d3074e01a41f686a70d4605dc01b83b30ab218540e2853d01ce25d425a83fb07e6435c3ec85f481cf0fdc07380e3004525d608789ee82ef1a8c35389d3096612d41fd83ed07e605dc4ba83b282ef1a8c35384b3096a0fec1f9801302ee196c52790d703fe1f6476a4a4f846a08fc11183e3040525d62ac81c50a7a05de4ba85eb0bde1f640bb49758bf61b5411185f50406) (ReplayFast.packedGroup 6 0x3f742998c3117ad03fe3558b4881f3101c2218a871516022c2ea84270482169c5b88bed04160dcc86280df039228ac5fb851d02c203e40d1823101fe3912515c4af1ff228aa5a4c407169245248b5cbf71fba2f5a8b4c0310fa1458e105868b22bf16442dc4ff9895e1a1c7fc4ed984161a2c76c5159805645062078ab4a1df0dbc05e50d380562ad284cc02b08262ad2839c40f007e3eba13bc07904ed41be2098f48a08b1f0474880fd0ff53ebe820880a9f0f109c32c865b1efb0904877436f81420dba090c01d017e04821b7c36f18993d5e25290bc95ef01e47ab439b86b20cac1c540c7818e008a1b7c0a10736314a0d0c04b0e3105861b7816103412966176820481bf082c06f439b961a0e6c625840f101a090455a87bd18aa0004806439b961a30f42a683970ab6312c207880d156a1efc3de80010f3e1ea41dc83bb073645bc23085630886315421385a70bde17d436c86df0d92314428e8a5900de1262075c0eb15ed3d260188ab49e5f00c41cf4ef98a0e1bea3bfc02b01fa03043bf478d84161e32777c2b303d92bbe1e78aee82433be40904e8f879e2d0a676c59120dd2dc62038149042e3eba5b2c40722012d7603c84a521fa42f43de4b498a4e101c257814909bd2d06063813486d703f47ee80c106d52a9610b82eb027a42645528f2f01112cce225810a810b14cc0424b0d879e2bc41e780a118992bf61ac838a95ef0d7c094818a95e30f141e98c1295df0f1463347998a3643043cc8e14810b138c04284e095d30fcc1f484e50906138a572c3ed07f6173a570c4050b9641cc2e849ada2823da23acc02f0eaf411421846059ed234f2301c413081e350a281c5030a0e1262189c4050b920fec26e430f87d245e214bc5fd084a08dc2cd8f36852b45b48994277882212a43be4275894a128c681411d8952056c08e41f1850609fc0994171878610c208cc1f10eb205c4103802f00fe1ca43c7811915fa2cca08cc171040e00bc03f827b0e423864394878f22d610142619169052e181414a860304ee09d42d6830f03262ccc189868d10461d5c4d6811915ed05be1e189ea8233047c08c84a902dd26b609d89ac8eb305c4570916b02e208543ac4ae1842a2d7a56ec5a10b912b562c7877c861f05c4103802f00fe1ca43c7830e8f2b055c35b84fe83e308640b8c1f122d205c456e879515c208240178ae90b4201fc394878f22b22bbc2028b0d0ba2151c8c08ae48f2b45a40b88ae902e245a43ca915915de1acc20281471d322bc4208802f0b4217442a39172935b12d4792479583e245a40b88add15aa26b4570915915de1e5457449ad805e3bba3cac40522d205c413d8277005e1acc3ca8acf135a01f40ad87210e4a1c8c5788e191c8e1efc257811f07be16842e8854708660e8c28b8e8e8f2b45242218794861f2ccc1878b14965312fc7be417182e22d042a38cec961b082457ec27704ea1a1c1894a9984063d240ff417182e2277e20285a11f0d1d6613d8277005e01d403e87211c321d6457e811f07be2e845ae4759896a1e542218ed4863f1474869417196522d240f88b6522b2064c8b4829704f6181414a860304ee09d42d6802f16e2082403f87290e421e3c70c8171161a046408f8313095205bc34687b90eb105c6017838d00ea09e413d8b71041201fc390870300761ca43c7827704ea05c41898687063e029c04f89df15312ca60f88b49165139d674b8434976f168473a4b9d803a04b25b2d15916c92d265a4840522c52d265a48bb7173944561f683fb0ba12ede8ac802f00fa1c8c3df85f722be2eda7fbc51d082242725a4c1f10b961a1c5a48ff722b24452594d1591651445613b8275005e2dc488a8b64965300bc5b88b6516523bbe104830f1dde01fa5a4d1590b961acc5a44b9da2b22e7273ed15f15b342dc3df41f183e245a456c4b55a13a01f24d6c27b04ee00bc73e81188653109404f431f87d20fd42e842cf8c16186c2ae42718cba03c415c41f183e217e4017807d0e461efc5aa915f168107c618f85a1046607fc0e28019040209d41cb81f104e20b3c2ae860b0c8219242e783e923150b3e13a85cd0b960fa433d8329231507c6055831f0b4208cc0ff81c3038a0064100918304ea0e5c03d81f1059e46342ae86410b9e10140aa89aca31b09d42e685cb07d219ec8c5c09f05ee26b218fc2330b4208048c1831f0a8e462a18fc275063e172a8c5cb41150e0f4463051898b423e54101431f86460c7c4d65187880a1acc0a38e98a30b19042ae5183a2d202a456c5181805e20341e1916c8baf0f842eb4ebd841e3af21d0c2c1074140d620f90349e63106c798470d80561c32713c3fb1c4d002e03c800a9c1310547044809832a20227d3c4a91f4d4236314908c8f5f0f543d740c3871e030a762c0751d89454e1079152a15b106c856510f8a62443a2e9c0290ba545fe107808094a708345294a45841a291201cc537007145f616e87ec838309e40e04439806210e28bdc3472245139e20d84e6a23b0d3488e49d38a6e274a7e4c4b71f913b5e0ba8ed69b8300dc6e043b388060eca7d4c5a91f510cc63228330a2f30fd42e75177878a0e7a8bace17024145ce1e79171a2da10c2889c405222545be1e28eb8a2db3a5c1cf5169a2d22cea8b5d159169145a61c6802f00ee09ec13c80450e063d328b3c4b50276))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc745851d158e1e445668abd0b2241f41e183c105be2aea5ccca9d165d2a9e0ab827f05062a8c553815f026a12ec56341f1854e0aac13f8283025a40dc0f84b83a0721c82550c27f0506055c0ac815f160a3ca45c14a9f84fe0a0c5878f2917692a76140827f042a4282549c2251ded29fe58b8b2f2402481c5498a7f07aa47fa53fcb3d1f6a02a454e8a7f15422a5420787f10a2e147c54d879107fe115c2578e43030246ac8a54a93a40e2cbc0548a8115262e647da8a7f1f76472c54f4b9997322af2549ca8115262aec7bd8b76973302a472f91cb1731397e8f58e5f1f752e665cc8a9f07863dea8e5c2812395481e0528b2e822f045c1f35201965e029490091ff95420a0413f91fea4030a0413f92011fef3fdc751520587aa1fc2550c0a91542110454a5203846e109c2cd85f90bdd480655e8441159a47fe11b8ef6a3fb0f541e48a948fe300b43f851f1827e47c283fc40f079600fc83f49f387aa27ca8fdc04b23a947e60ab8f28a3ef05048f851f584423aa28f9c0c11fa947c625a81f0a3df021c0aa50bd800a002485e51eb87a23eea60bc54708860ec2605c591088202a460591eb082647bc5de8ea723ba1ca43918c151d421efc18f907d182e0f0416f51efa3d61104830d04518950b7e1ff84572296418416f51eb888235fa84cc6490c4941be0cc896c9817110405491eb213241bc60551ed879e3eea84cd09923d61104631904587aa411284cd09923d702a46ba8bf3189a47a61e98fba9d3b009c74e500d81fe1ef2719c7d11c66000480687f4a0a3155471382f520a147862218dc0888302948f040c9819211028f3c181013d47268e48724a09712ec0c0904aa3cb1a1c26851e38a661a9c202831320ca17228f0d1e101522fcc8088d10a0c3151c83051e1879202a43d790451775454625891508f1300fc3c451df8b423e227f6c4251fd947068e084e0a3bb147c86b51db878e3dea2c5c58b20d5476610890c8a3af1a2c26851d5872200d475f51d39b9a36027c9c3f507d23e4a8e8cdcd189d3ae64f5904d1d71295e1e48a56a39f39247fa51cd879e0f146f351cb84663e028c2c39507d60fe42e791850b99472672383a2a38f14cc35386fca38b03940c551c38612269a8e0c4b5029529ae5358a670afa28028d9d037026511468d9839e888311442205199a33200bc03e87230f7e3eec8e04be582b22f9486151c196063632848c1bf0e052b861cf839d0a8e110c57045cb881e424206dc0db0b9537266e48a98a37f08542e751bd82b631fa8ddc1c30409417620f905c9ceb39d41cf51b98d6610142e851b78d662b828dac15f204d46ce806879ca3632b6c70f8b3c9c73169c71c51af9eea36228d6c2351ded46ae355814aa35314b479f51a78d923c8e11a8f22a34b3a1c35f4af1879e2bc28d1c27f0502081273cc0811cf210e28d0c41f0ef9467e0df89d78422275a8ced1411f75417601e905ca33719642f65199872e07dc63051978a6a381a8cac3e50991464e23681790a1d464677687f91f7945061e79140a31f195c32c86fea31b10543ab518b82ea04e41758130a3072ca409a5003a00610c230cc619037902360ab82250119460626e8e4188b23902564c02f09ba110c564502d8ca2194c2ed4061840a1ff40304e9d88261d5a527c51b205912b62568f008253073c74e40cb8252032a07cca4f01f2356a8bbc02f0a9a45da8bcc44b0946429a8b9c385027206f2719c5911c6545b60ff8321044545260f3900ea0e703ac10245978b2e07fa384c54d078a1c2207cd07301f200bc82787251c8e293c2a6839f22830f146bf459785d6088a253c597094e1df2877c1d90ae1438e25a8134a0e73634527c3cf149d157e320855e812b1afc04a85209c7b38f48274e07828e13825d0ce070101293e07c8a4f174235640179140974301d46d5840f1741293e07c8807149d4116871907ca03f09fc1408ef6949f03e46c2840f00ea2e82367ca4f00fd0ee629584af0d9d03e607c80a307713b0e3ce86d08f0703ec3c143b9877231323aacbc70eaa4292718cec30b79334e28c87a19ed21e845e3c4a50896132a5e2c79d1ed10ee607c80a307712f0e32e86590a1d2f06105901e87730f3c1dc8c5321a6103c6254b49840e16e21dccb4907722f047b48e470f8210c42078bbc877303e45a48bc500620ee45438bc2877314d4212817b1c6212bc28884610d6e2ef420781710f8a1ef440287a9077200ec04f82250482334c5e34c379ed2146461b4b49814e03e2586ce490b7928ae32b849c86df14642088b4881f32c341b780f91456356a80fc68b0b790c461b483108fa316443e84ff98d0e1382790cf210e2d3d5e3a78fdc945734445f98a2b1b193cf62c884190ef9394e2c8841907cd391601580fd1ed2112c80f477f9ed2394c3bf4ced84161a2c67640f986de2c3407c90ee969342c4216478b8f7e3a9207ccb490f1603e4869840f1ab12d2607c8bea95173ea4312478b9ac203e607c878b20e6343a543c41115691e5621382410fa61e5404f478b81f21e2c515c0fd1e7a1b423c5c0f9208a202c6c2446b84164312118c46b1e7d058635184dc81f303e45f140ff80f23d5a07ccbf901f210c42078bf081f300c43df87c50f8e3a2c3a7878b0f3e3ac43b3839d1ed2110c5fa840701f22fec2c880ff17da082c2dc8ff917ee) (ReplayFast.packedGroup 6 0x1c8c2218ea10f7e42ea8a7c24103020ca28a2c3cf1ad12f963df8be50f79449e0198fac8f17086c2e8416d8e461e2a07dc34f058e072407d816ca1c7029407c49db805203f44ed475d8e461efc3ae50d3882a434a85cc3d11ee9276e20783cb13b5428e31085589d1b3a3470150a18b2242e22ddce9f006a151c1d685bb088629b2812c42120490ef61de87328ff70f4c3fd509b8422456a83ac415156a00048435047841a3612757d0ed1d5e40fe2b385910832177281cc35d040540de1b18244a0570d8c1384f51805e472403f43a3805e3d441d147ed84ba1fb280fc167214a385c8134f4f9fe61cba3eec10b20161f740008f4e9f77085c2894f258d4e3c92785c6a71e151f0e81985c88997146425184cb1c5a1f0c86a4fb588de12627d9c54707653ebe1d985130b8e13927b3c45723c615542a989b91da916a601a8e9f075a191c2d44f2d88461b242fa4f298456094a787c22103653bae0088fac97cb1d3c70d8be49dd316842d4c5a90ab13b660ba8ba89da7108c8d34ec98a623b4a75fc4b709720fec21186c90bee07542e685eb0d4240aa752c51f21fa1efc77e8e8b1db13a4e11086a903a939ee04389968653012c194454383ae150c2b74e5f82b2409a704c1950689381e01f840f07a23eba5dac39107fe420a339c67305c92e6620286a703a92e5e104807e972714cc88f4b89807a449a5c3c11716f52d4683a914c96570f2459e4ac595b62adc8ce828104fe2c0c3df8723166e2b14843822503fa081c0404ac58076475453c411b8e9e046a55bcab7158a2cda58fc4151cf52aae25d827f05062aaa587c4231e6d2bce3598e06958b2bcc5a88a8907a200ac54d8aaf161e1d5c8c68413158a2b6a58dc3d120fa416477d47d980fe1c8c3df87d89603166c202908295e72bcc56d80a7022d2bce0458b51153629dc1128aaf2362387439c4ad7815203e2565c4431e252ade5a88ab714ee089483d8b3c956f2b6c8fd8b51156e2a24587904716792ade54d8aae955705d409a4a778b42468a4f5c225203d0b7e2c2918c83e314648a2411794ee2d440f8824714ee0b7c07c811723f62cda08bc1f1022e083474981f1048e045c1068a7705be03e455b843513d610c4764851708222aac58f8a95172e3a947748b930d0e12bc22b84dc958b2a8c5ab4ab7901a0f5454a4aab83e2091c53b82df01f22a044f58b76822f045c5574aa3850209fc7c542df95b60b7c11281f1050209fc58042df94ee045c0f88247136e081c16f8acb16562a8c57942df85be2b5c83d8b1e954f1efc3de87231c36382216fc1f1048e26dc10382df15b62a8e20a8f671c12024c39487231d621efc129819908650b7e0f88247136e081c08b82a705562aac5518415154e442404983731c362adc3de90fd08662b1458d82de954f2a8c0ac8aa6963747dc0c34a77959a29da58bcf0f1c1d2c462b785f494ef2cd4588840f03e22c5c1b982810b4209fc1028225048e2c3c08b80bd017202648ea8a7715763bac0b84a77961e29dc0f84b1183e22c5c1b982810b4209fc1028225161e045c53b8abc961f081c5504b058a3e00c48a7844b07be427a566c21915430a0413f90a0822f2a6c566811703e2091c5828b1b170e2ddc20780a115c626dc5508045042e023c5b587351d62037c140827f044a08ac77b8b88960b07c412380f915b607c459e83c3008a0a0413f9087044a2c061158ef716ad2be6207909a959b07c412380bb153607c4123811701f22cda08bc1f1048e045c4dd8217160a012c4dbc2a9054e0a0413f81fd0406169c12249b18052079c829496592ca065c4db4117953607c458b8247054e0a741c589bb1602169c59a811700962d5c4d88acc822f07c42d383fb0b1e091c5828b5703e2091c08b80ba936308ac56d411786e626ec59e838f082609fc1418097010e04d45448af9101601e43df89b1022e25f2582c9bb050209fc0fe809901752c0654d81f1162e2cd4140827f040a08945808b511512037c75887c510162cf2580c2251376012c566cb5123622a7e81f80de95370a0413f90a29507386c53fc7bd101929b61f284ce83e32cbc53f8b17173207c24ddc391006e3afa0f8c1f115b525a628f90ca866b009c1ea875683e32cf420a833503e201ec0228fc51376000c7ea80b5166e37345a541f1866a2cf40f8804512d22be24ddc3c3233125a620a80810e421c8c70d87bf011e3f2c0ab896921fa2a7a0f8c335082a2d441078af9166a07c40a091dd169525b611281fc92d309fc14190e2866b2abc0578969082a0cd45368e1b050209fc141808f0122055c1128f2d02690cd619a8aaf12da26ec4b48e1b082a0a0413f8a83007a0244112814f043a07f24ddc1f1161e2a0c4dd8741160926ee5878b110c3e184413f827d0a26087413386b516021a2c4da89af05f626ea4b4c96d0e2a1ef45668969153600f41ea8fb2959b02bc557496d955e0cd48f880af15062c1c4b5c3cb1f690cd619a896a92c710544b1496b82b210540608b4b21861d4c3e190fc92d3105487e49679c36258e3de90fc866b0a9c1558115030e2abc19a8159053a0aac0578113015e09fc13e8963010e25b454480fd12d6259c180896892db02bc140827f152207f407e826112d9258e4b180fd15110cd6140827f04fa052410e833504be07f2563c28104fe46b216fce1b0f7a)) (q (ReplayFast.packedGroup 6 0x18442a6855d0ada29c42b38abd1d1e46624dbc233165e02cc5c34383965e2b1c5ab4233965e08cc1c1482b953a2eaa141c4431ce508ce11980a901660a0a401c7211d4d0a0e13f8283022e2c8c575802d00fa1c8470d8803174a2e347e2902723f22c22401ce1b23aa3f2a3e8c27f050612ec5b945d38d92200a1c1cb2f070608cc4158b4287072cbc0558ada846708cc5a1425da00247842e9423384ba2aba02ac055040e2a841198055040e26dc2ff4233953a08cc5a1825d8162045a119c6110c4615645d58055040e0a0413f827d0fa22d0c08b83830bf60cdc2b686e5155e07f412e823313a22b123e8caaf041e2cd202acaa704d201545a18aa7014a2abc549856d154e015405490950fa226ec54a83d51d3926ee1e48a2e8fa32a4c55381170712064c2b6805501524254123827f04fa0f0474e8a950ace288c50f8a2906820bec15d837b15221e5c19b8e690dca18b452144c595da3bb202acb43212a2adc262805515022cdc01887d080ab13144158aaf05520aac02a89ba905747f456244c5a12a27b453c8ab7155e01d456283c101021ca439087231d421efc7fa915f2196151c4158b4b098a3cf459e4a7993da425455b8591166e467455d49eda12a2adc2d686230c22156453c8ab713da3fd43fa87a915c6449459e509595262d5a816c02722913c6e28d909495c72b8c7198ae68ce308ac2108f1a8087104c2c887f50f6e40b43ff81e11c3608ac5928e250126094c8828347217a13e40218671218d475601d91d49657104c2c8902d1c3608ac5928e250126094c882866b068e42f427c8043218d2a9e5498b43156e16b42ff4a9395262a245a18aa7050209fc9124a93952602b456dc11716852a9e5518ada95272a8c56d8b43155e2a4c5958b0295270a0413f8a93154d4896549897aa2d32adc5a149b7954626da55dcabb079e45a2911c57b128d488656b91fb16f529e61ec8e0c949729e4525521f804e1d5a7fcc7291ea23a842218ff90b793dee2aa8f7aa43b0f44524521b87220e542ae4e75806239d290cc39307220fac271845e937b1a1479942d1937a0b4473051b3808a45ba87bc0bd15ae02e24ded1b3243206e487b8327177226f290cc2d10c7e0a3a90bc4151e9146ce1688a0f8372283a8c8c057022543ee07c8da09f1b00cc0d94a7b80663aa253ac9771319273e2b5898e8eb30f443ac40958cd613cc1a98094932b13cc1a99122932321ac011486390c6008a4c7c98f132a273a4c7c9cb131e15d44c849cb8afa160c4e5499987e243ea4bbc99909e625da4dec9bd14ea16147c64a75939e161c4c749c9803a08124e0c4b509b926f64e089bc8fc31f844e44a7387d20fb42884a6b87d60fdc26f4a6789f61faa50dc6570cb21bda50bc3910aad271e4e38a6b0af6161c50a4a138722170c2ab49c794d629ec2bf8a1a825b04b40c347e18fc2271c5334a0f80de044a4e2c9c512ad27064c58583138127fe4ff89d193a215dc2c28581142d27464e8857b0afe284a4e8ca0f0b0e29ca4e4ca6314e215ec53a49c78b0229ea4cac9d10af22652096d1b3025927162c188a4930f009c8c84981930228542bb8a00930315e42c28a6692ff25fc4c089c509f627224c0c4f309de271a4bfc98112fe13b44c349c38b223b120e8c68b0896270a0e6c1d1039940de0e7809b206d47861e091e0a40b146490252158792203482685e89c8f3da472387c102e1484e565810aa423169c7965125808a4492907c4152167112c859520d895e05147254e37806e101c71b520b8d0e457a904c1571711143603b8e1b0efa023c250850ca0bb057c82e4a33808a0f245199124a40f38747e5416d82da1ce2820c03f208241e27d0c02b1f423bb2880c407043e440478fc0131e3d258e20a8159011e386c4b1520182be4092217c4150f3a391c70d87a90f82409c2f484ef085d42468488204a3ff08d418a41cd839a008a412cf6f08862092714c4271c5147de35384e0a1670f4457f90b2a3971b341b18510a3931684100477b8c161dea815c397203b345c2a68d0c9faf00f47cbc02b20393dee1c890291fad3d0620a8be522513c0e81390590b9539660138f4109cd39162cd84231f11385e28f8f02947b169c5da4a37808a44ca1a6c785069928ce8268b0293d33e5c70b83a6936b10548ee49afa39e432a4d5c3cd1ef51a561e98e448d2711648a54601803a04d2121c2431c1d0df60e7902a86f31a4c300869486970d2c72c429386fa0a4c1bc4305860a0c0418689b4860b26ac18289ae93c703f4069406185ea01824f0c9e11466278c27d8a3c93c328dc4f084ed13d128de27784f3146d44ce89990591f9546c601b8fad028a02ea8d3cfcb20b20c7a8c2c44309913f560ad8fd49e4b10147924e0985863822719c3c51c653a4e1c891848737069c1cd436b80520daa5dbc219176d030e25180c2964b108459246738a56469a1a6c34d0ce50ee62048e92819312c4064417d82fa0ee284dc5a721352c8e08b8b2297572adc5d54f0980f23c2277ac4231de941061e99040a35b03f47e84967881e259c70151ab8976060476351a7895e29a27c2c0450d92108c2f885eb044a158c7c249db807e276a8adc41f00ee386c3be80091f953f567ee851d09e303f42784f3d871e3cf2005c42102b2002c390807d0002000c7ea475b88461d6a85dcfa50e52) (ReplayFast.packedGroup 6 0x49ac46d48ad91620c2445648e58cae196437c484f909e49f4472529792ae253c2ba8944a52b0e542b752938c92486a948c39301e211ba947c3f707e205d4288528d872a0e4431386290c5e155c4a3528b85961982944c2cb058624123f2c8fb11ee131c14c87e50a414a1e6eb83c91bbd4a16911925d122616044a852838bb20572172c66f06820bfc1724ef9872603c4237852d1df124d62778934a5030bfc479515586820bfc1ba49e38052278a1aac35b06a9425e2d0909692eb00ac4ba46af959a1aba882c14722093c661108f18943f069450f482b8bf620aa81bc25b206d28be18d8a2ea0a309fc8284f8588363e1275fc3ed1d7d3f961ec8fe49f5f0ffc7d74c0b80524552253c1931815107620e84a69ca70e3c729527f872a399a93ec0cf124549ee1fc802104ce07fa93cc57b114549de0b38cd0a4d7033c47b49bd87220e4c93541bb837606d4434463f8b8a156a1aac3f907ee0ac41aa89bc862f09f432b83f907ee18fc7998685062e445a93ac5c5211517961ca85e4a25b0fe4010912ca4e70e441c9864b08bd45761ca839122b949c62c1889ea4df0ed44a7526d8666008491d526b8c7a117a845c3950722422a50bc395142d178e1ca85e2917b22f44a285b312b127164e28944a4d30fe401082190405499e462883b019e232a932c3950ae5491e1fc83eb072a0e4492385c8a4c706bc04f45e59226399c44c4249872a0e444a888bf0ad6399c2f288a711a609246ab45e38bc615aa930c39512aa399c4554897872a225c47f525f8b0a161c4a3525d872a250c73388a0a4b70e446b25241a482255a92cc5791149495e55b8b7aa4ab196433a8f32a48b24142ba88fc8d5f0fe41f586af04321742911d24524462442922c5772489494e470891f019e2122928c8951136124c06788388aff15f42bf8916a49f131c434524d872201c41ed524b8722368c2b38d9aa4930e541c892478c761572922c575122d490e4ab894f248315f4452523f917e22ec2be8892a47b15f44894bc7978e3f340cb90a490ff21fc443819b11013cf62528f3c912f399c44b4ba1879e2e8291dc323040548e63e08e9121d123c60ac8a8285fb0bf4458830111b50bf617e82fb115921fe0cb819511f520f643f88f1032e20f291bc03122e148d628f9128a387079c5324f4da1123d3275cc0311d713dee2008f7a9337266c8e1899e8b530fbc2d452338b420bac10c86010405425e1758219212d385620b804502be023c3b1c7631c2948c6701905920f948be0ec8e6f0bd53fce7f987aaa45b195c24a52078c824622538cfb308020eba4c0c98114c628442bf8a709c7b076c2b749c9939204ca718cdc11c1a110c2a38e31099d19c610686710456000471e42e7847e169c10281ff05ce088a1f9c3d9006a45d42008fe508b6114c74f83f320260bd430080608b13481c753429989da3a1c72b9123053216221abc35704be06e416b522b8086457a914c67b0d69422e31d85569ccb18a4845866105323992063c04d018d18ce314866085770aec31941a98352026c05c522789b218324f6c12306be27b2131c2d504c60e2a912c14d0142061a8fec4af09c547e622b84e0a3c30f647684fd99fb2027a8eac83510ba033c43251b7803a3bda57ece690c5917c67448afc83b317ac0ec85f0a3430f64631472ba00e1caa8bac401075945462a1856f072a008a894c41517ca10ca802cefb0456108480249f186e627c2181c303133528ae32e8a2aa23f05ec0de511588ae465a882c537223d427684e904e8efb386c2c8877d00123892870c5a10432444a863d151222942a634390a0a12b00e427150718bf2421214fc2a3053e063a16dc2db05ba12727e2c6a9043207527d9d0291c893e4e1c8855a848b0fe41f5802103fe080c12f835706360e2c7b682a103aa09127b6c6970d423cca357c69f0d5e3cca2dac3e50b693cde10d85a1084e090489782010032008404f812b16693c660a491b69d730304252844b1ed21e743d18e191ca238b48544e9d827a08742894e8f86b2063a715c343211514ee317866d0a76181a619c415011e41648944c079dfa0f9c83884cc975f128c5214a4981fa00a452448178a32128c40b4b73841a3fd43fa87ff1c361f6c7128001209d2d5e27f82250d6e17c25a5c3c91d712cf610a8f931c552bfe20a83d115fd2cde6e485ce95072a0c8134b358b4210241fe43a782ce0e9c254917495db1fcc1d34ae383ce4382563c4a91e09046e08d872e958b07fc10081c505da3d5255ec0f901751c6e766871b08712aee115907a953b2a746884aa78a32435a54eca571a1d2a5628c8a0c9527079c78c4a91853e0912216cc0708592a2610d912e95030f3c4034a798a8e3db2532c03d15721cb47124a4b884617dc79b4a4380ee468204ac4c7032e02523e6c62b14ce1f343304a2f8d06049c53246338c660c241434a2981ba040a197c32f144706dc8f747c989f60d4c53391230f9220c250fc12301360622169c63f05a60a3a079c0f3175d27b6191902e93a30f5483e49bb88863eca4dbc415082630ca415c3891d911eee0fe8233166d15b62ae85c883fb07f44158b2e8503164421087ba83fb2d0c59781fd014a467455741fda33a2abc1c18b2f050209fc10981fd044a2a241e88a4a87072cbc0578383165e2a745d589b70baa02a411980550c46))) (q (q (ReplayFast.packedGroup 6 0x2cc44038b52914b1a64799471180e21c42448c8410d21220e42e80e90d220fe4010886f0dda1b94441884100de02cc0de88910c16190c352822309324a449478a9891231a444378a13249a1b94435c87110b7216c2c1886a91071b9402a83910d423db41ed865d00de4a8c24c48638b06252a42fc905049a229a42ec3910d220f6c3488071091a1c443758e6290830e441ed48338abe2712172c3eb002a02241fb801f025e0fe401082e5017120b632b86391e650bf617e88eb115e23622afc3950722157a40cc8db112a092c46247ed866638123e6c85d05f6217a078c393093206f4078850308dd1e5e8d78c4c81d31b540744785816602bc0aa898e81d31a4492686d30e2203a44e24711802a006c00f82a900aa4544921430787ee0fc4362850a84b309641024285860e241c14288da860f1c44474830711811c4618588ac8d7f1fb42fa46bd872217f42ad4691a2820392322c13d23e90c6e18c831a851b14e437d81b9036a0a32319c3930c66126c24f852d08de0a8c77746338c8e486a153c2b1054e3db22f2c2a706a916062c0889a8af7241447b88f9121215ec4404581914e227445588790af727e43e644f3913623dc12588ca89b30fdc00f81f902651256072847b8526255a1bec64124350dee1158377805e3e7a1bac51108dd0d161ca925f24464a1492e8e670b02229a198c331128224d444843318662221c2768884866313cc27d892a8597250442a82cb11210c6e18d808885970b2c33b42d1872a0e4c3224293872a161c2bd829311490a16142830d11590a4e733894e851b127c0fdc3f70c8e48620ccc08721ed03a6320925481cb0dd448780e911ea245414682d1122e0b140fd83410daa246407281990f2e39a431941998042005400d801f22aa0a4c70588ed05f2220c33f82f710c5039648c88f5122e0b141fc8021002a006c00f81930332218c441836501ca18cc40e871122aa23b433f812305ee061c19082e5813607fa0fdc8f5121e0b4448b82c50042005400d801f0df607ec0cc819b10c6220c420833113da237445a88ed1cd61f7a0fdc91b068e245c162837b0f2e39a40fd84d912150b4647a86d905a2246a146c91501d20dd41a686d906ea03a448a834d11ea243c48b82c50daa24641a083770c66204c40e87850e220df41728883068a0be4184828d11b90b961ba80e911ea24541a689170daa24641a082c50c66204c3c280e503560b921bec1930332220c07282e597722264126824b116623240fc82e511d90dde48b891911ea0b14487890b098e07ec40d87e906ee06644418ef909290dde48783930a4213a44bc4341893e23d436a8919072a0e4c1a0830905fe2374476864b1cb90d06487891711ea1b5448c862910824a2c40e871103360b141ca8393211a38ac1bb888311920d0475988ed206e397432386bc869b23d4487891b05a2245c37d847b121e246c01080150036007c1a6837d12150d361628021002a006c00f81fb1026207443187111406066444189ed069a23b223dc90f12360b4448b82c507ee0e4c1f8847b09b2242c0fd88131cae179419888dd05f623b44f6851111062064533890c8bcb008400a801b003e218a26cc021002a006c00f837c88f7008400a801b003e127c1bec64308f50b46372891905a20be4184911711b90b46372891905a220cc388882d0f7219ac348890b09b2280c0cd837c89b30b0c1bec48b10810b468bd899509d213b44419291121903a607486ed1229097e12f927a81d303a4370891481d30dd4074889906fa0b44489437d89b20df448d890f121a13b448c866b122e1bdc16492650c66232440983512349136648c891b0cd6243c168891306fa245c37b82c924ca18cc464881306a23a1c35f899509d24a44441437d8de2256a168c57f0de22452074c919123619ac1ba890f03be0b5448a80550de2179448b862909b203a44098e8725062654464837d110503a6316928b11ba210407482d089b3245c48684ed09b220bc734862d2446446c46e44d98cd64a0c26c8e811192220c2ea903686eb0dd448a44d986a613ec891447b89b2218a1bac47b11321bbc48b82c90dea1bac36f88f51232246c1a386290cc220743888fe91222237c1ba46bd922e22642c1891088f711c4377891688e3077c2f286f50dd61b7c47a891912360b14314866b068e1984409881d1d0e1c448bd86bd250617544649037110613ec486847b08e221044858e09019e0be486c88dc91bf1bd447a824b1192499491e437586ea0c2c18488b311ba17148ae48c38b5a393245fc641142522de482924511fa160c44b464584fa191431248af860e22ba2bac925124215d448f48b5a53e18ae31686610c56237a43dc8bf118622d443d88b725570b143e64a13872a284a936c3f924d948ee199923aa553082c68b52a79d723532952c8f909da242294dd29b11554a8e1c8839308bd4a8615282b107154a7e32184d987220e4c26c845e9cc70e541c99243138a196c4ad86411cc5256e1ca926b0ad517664ad85d9129d4a6e94d84f310f10ad615a82a91ed94a764a3857d1285227e44f8579126d4a6e27484ed2522227246ac8d524ca254a450c8a70aea22823e1c3f907d61f0a94cc32b07f20fac2e78f92a4fb2524470830911f949ae1fc801500360fc400f81d922a217aa84cc395072609f484c48b1907e) (ReplayFast.packedGroup 6 0x192492682e10df61b340fe85c5050a17dc1fb83eb1fb61af41f8826f066e0b8c18d87d701710c6e050813d05b300c415382d9063637ec6f190211b5d0c6e38d8cdc85b331fc38d8cc8854f45c4209840f082a331a137cd6902aa00c405091710826105465c4267924a131c4ae42639cea31c20c6c12d0c524a2c33082c5107d04b61ca8391031a04b4323855c825b04b434886e105b206341fb83f108e6142c1318d8b04c604b4348818d08860f0416c83f70dc20fc4239850b1b06103c5694263825a1bc4348924d031a098c0da84730dc20b6419882a705b20fdc09686e107e21a440c684730a1609bc1ca856f0ad60acc2fb80f91d1d098e09686f10d224934435412d8d220c6c096818d05b21a441b181b501d20c6c37b835b06da099c195826307160a84737924286db0fe41f583950722173c7264363831a0b6407481fb0d220c6c096432d84ce0c9e1958e048637121c0c642f1890e1a42172c58312910b660c684830d210abe72e820485470cac8f741fd8932140c94841b983fa21d20c6c18d03721b74370825f9f2604b20fed24f10c906e61f583f901d2063412281fd0dc217240da81b9070a0e1c81991d484b30e44403424587f20fac13782670b9d07f6348924d031a1b840c686dd06b603a41fc83eb0b920e54921856f05420e2c94c886e831b063437986f50d2249344ad9242831b1a441c8818d037701bc1ed418d81d2063c1c883db01d20fdc0dd8c790dee09bc02a83f9048a0634799868501d20fe41f5831903fa43dc90d85d0831b03a41fb83eb09ba06ec12285e50dee09bc926805507f20fc40c692a107163ccc15182a10d0a0abc044825f0142096426c84550bfe171416c42598dee09bc1fb839307e217c412c42d9802a006c00f9151131d02261f580150112097a157c3f707260fc40a7812304b1091607483eb03761bdc13783f9002a091432482cd055e0c9c19280890ba243da157c6f704de0fdc1c983f107160abc1ac82598a223ed2122c0e907ee0fac26e81bb0dee0e44326825904be02842ad80e90c9a182402a83eb002a1714122808884bf05548ea425981d20fdc1f584dd03761bdc32684990a8e1824137924d00aa0f041f8838104b243dc05c85f721ca097c04d85110f3648dc3cb425f8042006c1f8809f03ba060c948425981d219340fe92691f2506ee074818f0cc60f0407488410de206ec16c865707f20fdc2f2838b248e43dc0fe868515b63cca0fec3eb002a0c6a0ddc0e907f20fac13380af0152173c84588bd2332314a0c7c369036a21940dd8859106a21dc04a8874825b0e5494b8e67138903a60c7812d10ba03a434883c103fa1bfc8c7825f051609642d686a70d2e3db41688ab71ad22e7c17e80871eea2b0212cc85d01d2063c0fe86ff051604b41fc802104060fe401082590fd90a2e13f867b1059097e936812c83fb1a44420869110ba04b40fe80e907f20fdc01083f104be14440d289ed04060666134819884bf1a4442e88bf0dca493407480150726006c00f825f051611bc1599151054f0a9c94d82cba53a160c2bc8950854f24dc938893c85171a44037812d10ba4a7c24c425f8d2221740fe86e50d2201bc096885d002a0e4c00d801f253e126423782b322a22b5c07483f900420fc412f82250bea17fc13481fe84bf1a441e08d971b1641d465141fd80aa0f041fb839107e21a9c7b683db1dc601bc63c8443169a2d3c40b8b46831f07f4376818e83fb04b419681b50d2201c413582d5157a0a9c1c5418f825a0cb40da818f048e4a840fe82a711063db20fec6e91065063e096832d036a07f412f92a10dd23db4419413397be30945f48f4117a504b643786e500aa2244388885d01d21a441fb83950726007c0c7869b108201bc56b812d05a219ec34c813307ee0e4c1f89273051612641518e8906e904b60c7805510ba0e540968a6b0d323902096c69100de0e4c02a8395031e1a6c376871110ba03a41e083f707e204b415782cb05e20d8c1ae91cb08de0cc41728d6d0f9a259444042f1825a0ab434880e9249a007c00a839300aa0e540c7869b1122006c1be915113321e142ff42e5915e35b2165c3f7003e0bc4099412d8d2201bc42e80e9249a1bb4170801f002a224456b839300aa0e540c7869b0e220fdc010801b07e215ec239837d059613a4288846d030e09c409682e503ba15ac2ea836d205626421b6c86910ee0db46b4851f1ad50db6438836d13f239b4315436d8d820db41a888c685cb1c4413081f905c90b2e00a869101d22174239806f003e015c38883c107ee0e4c00d929108de04bc1599151115a35b443889f90c56204c40d8e870e1e0b2c88e88af205e20f2457d2a719a122b6434929b139621c22bdc69100de2174074801f11222b5c1c98055072a063c34d86ed249a1c441fb83f10a1615ec45683308af70fdc1f8850b003e35b42bd88ad831204cc33d860d093115ee00f83f7025e15ec305864311620f8c3e6457b87220e4c914845f0f9a15ea0c7c69110ba224438880e907ee0fc477182b1056e197445690e3031e0cc45a748ad878243dc42080a923322aca448c691072a21bc92685c3112217dc4e748918dca21ba441c29d03fa091c1c5471187221a443888807815a0f6a388c85d0d22220c53584871106224405986910e221a4442e86a714d6190c1e088a51566)) (q (ReplayFast.packedGroup 6 0x2241c8808516ee04b41ca801500360a4c0cc815116b634bc4ab810d0c7a01cc7998e67031a253c7268577128906660448391010a2ddc0968395090a0d143238e4d031a3cca0a8c089072202141498b77025a373c4ab863d08ea3ccc1838dd30a3a24ea042c395072202142458b5b00da054409e856b138d05460968089072202145ad810d170e122c0a88f32810b0e445ad83c9010906361fc83eb072a0e4434b856c810b0e441f583f1031a02245bd8015003601cc0ef812d07f204a404280ad0166029c6328d9d197a00b40cc85c91bba413c33887211bbe386c70f822524fe17ba0ccc1fb24923352042c39101122dec09483f9072a0e4c04292490c8e07ec380845f06aa0b54135838b0656444c7264085872202245bd812907f20fac2e480851bb904a61c883930c86229422f40858b5a02241c88b7b07d60e5445e81991bb20214196870108ea49fc0944199917a130c4de8701054621ba0c6c39107261214299845f02a3191c1a2413d8d8649aa096c08907222de448a83c916f904a693789308113063404440f584b604a2074c5191e05039620785cb012b41341dd4089811202548a080e501d212344e240e981d204b404a88e501120e5438086fd0cc6035c2b7856b05521b0c79940d7928a49644a7409581ae0bc404a8865025a04f404a80f5033203a406b869108fa21d40a888668333066c430415181ea025406b812d0d220e441ed805708fa04f437786d902a2242495287e482a30b0c5148743053221da07ac0d70dde21a404ac0e907f20fdc06b86d900aa195c34883910cc63ccc34286ef07e211f428583db07d613740a8809503ba250449f892b0f92221a04ac0e9025a0e5406b86d90dde04f41fb83eb09ba0e4434883db07e211f428583f900aa195c3318f330d0a054407a80950ad617ec2b781c70ae60cc40cc818d1252226c47b891d09e6232c32882c101ba2d9c2b041dd81d204b41ca80d70db21bbc09e83f707d613741c8869107b60fc423e850b07f2015432b86631e661a140a880f5012a15ac2fd85d50ae60cc40cc8669031a077435d890912c222ac46b84c7049636da0eec8310fd2112c29040959116254c4aa8921012a24e207ac0e90d220e4406b847d0dde1b641fb83eb09ba0f6c1f8850b07f2015432b86631e661a140a88331003e006c09e80f701ea0664333818d011200842b181fd04b207dc2e8832103f2077415c82f302a507de1c880e90d220f6c0cc801f0036035c23e813d01ee1bbc1fb83eb09ba1b641f8850b07f2015432b86631e661a140a880f5066207f405985630cce07dc2ff41fd8ac6035c37783f70db20fc4348847d0a16199c32b805507f234fc2b38d5103ef27bc2fa4151811203a41fc83eb034a05420ccc0e907f20fdc09680d70db2015432b86910722198c79986850dde0fc423e850b07b60fac26e813d0112064c43f81518246062405480a101f2054419085d0831b4934348413d81d2035c37786d901121a44249847d090e214c4238855109221144218631098e0a6433588230a9a1a3206bc08907221a4492683db00de07dc0968089116e1a44926813d025a03a437d85e30112035c0cd889f1271035e06b8691011206342398574831b04b4944869107220f6c02b806f033203a437d8263031a07f440d892b0e1e28a2131c089051107f60c68e6510360be417f870f145219dc4778867110a19fc17b4199811203a40cc40d78d220e441ed806f025a03a437d844303fa126402b808904c64a2443f80d71036384c144c2cb114d035e3f4870f0726040c06b80d9089611bc44384e90a41098e348839107b601bc04481f6827b1a441c883db00de4934044813d03ef21444248583107104f634880e9249a022409e819991520b944ae413d8d22120c9268089027a247c4928583113504f6348924d07220f6c02b806f01d21b7c24184770a660a9c0ab851701120fe41f5813d128e21c422580cf11ce0cbc2e88ad70a9a07dc6f6413d8d22493423b8089027a22742c1892c827b1a441c883db00de120c18d8815019e1ee44098e57249a022421b80dd08d2112c42d8691249a0e441ed805700de03a436f848308ee14cc15381570a7214b428b83c101120fe41f581990ba22b5c14f818903ee31844708263027a0a220fbc39103ee15347818df88333066451185ad05f20de2153c089054e0b64096928901d20364170819502061d2c40e831b124a25744af87c912650c6e0748e13031a249a170c0e9025a23dc47c89070f92242216cc889111e160c43c42a7825a210c428883f10aa2114955883684df00ac90e40f1a34e415c670408981d204b41ca83912492157434886470c920224380848f109d0226924869107820e541c8855d0c92191c2ad854701d204b41fb83eb0d7a49342fb85c51fb60f6c142806f01121e6c0788337067e3d7c37d853908ee22c4153923704dd0a9e0108123143e2a240a6426f825a160443d824d1ab503c691b8d6881130e541c8855d0c8e1924924869107b601bc074812d07ee0fac2ad8fdb0b8a14b437d826f01e20cfc044426f80421a44074812d0722156c2fb83950aba191c1ed86490b8a0a141fb83eb1fb61af41e0854707f209bc053820305c600c416c82a7027235a2137d2490d220f042a380e9025a0e442ad83950aba191c1ed806f0a5a126423686090c22) (q (ReplayFast.packedGroup 6 0x495432e8ee312aa24bc2768b8482bb02140a886eb129d054609182b5252904a609181290dda0ad40a8927f1cde27120a8c1290dda02144a74129824601b412281510dc204a46e39242825305441f583f902461b8409485cf0dc619640368395002a006c00f856b22a21b0c15982a905423ccc0fc815d141e47520aec1b503e5054603683910376048c1ca81510ad617dc4ad415182a2048c2d6808512a2254c4aa884b11c618a4335928b102a21b43dc81b50d1e1a3417c830d098647bc45d4151824609142d68085072a0b3409485f70dea15ac4a8895312aa212c49c86290cd64a2c40988151d0e1ee44ca868f11160be41ac81af071504a616683f907d6173c19287c2824701b41ca839104be048c1ed85e300de06dc09488bf22ba39340a886f5031e07cc8ea41518722097c036812302520e54726915d117e021492683db0ad617ec0d4806f0baa178c9328151103213cc3168813019e3a1c429815d107504a60db825f00da0e4409183db072a15ac2fd806f0cb601540dc81c70fda04a48ea41c784be048c32d81b924ca0fe40108f3905a106e6042825f00da49341c8812307b60e542b585fb035206e40e381d511a9071e0a8808504be01b4926839102460f6c1ca856b0bf606a42ea85e324ca4a340e3882f1cd2198416288b6838f057446b88c7068e29820aec1c70cd605720a8c08504be01b4926839102460f6c1ca856b0bf606a49328150837306dc036839104be048c1ed806f00ae005400f801b22a20a841ca856b0bf617542f19265249a1bd40dc88a712ba214449e895f11a60b1c335815d105e1d1433b888f073621c20dcc06d249a06e44a48583115106e6036839107b601bc92686290372198494582c9107106e612f86f5036e048c9328015003e006c8a88085072a15ac2fd82a1056617542f181b910c649820dcc8131d0e0e4c3358a611d0205741a984e9119a21f423784ed073626a20dbc25f024649940368085249a02241ca856b0bf644b47c982491126160c45c41a980da0f0404483911b36367420784310f7e1ef439187a909ce32a40508ea718ad048e044839104be01b404283c1024622ec13481a91b3636742078b5108622ff43de87a909ce0eec654800101421b3c62b41a9810a097c0d4886d024622ec1348326835302140dc825f024622ec134806d249a228c47f824b119e06a42f385fe8353021447f86fb00da123c42588bb04d20f04044839110da021c0db81a9111606546988d2f223230fa0dcc25f010a01b492688a3117e0b2a091c089072235ec02a83f9072a00841c982071f26250c2d981ff1672254c130869b037102160fb8123010a158c03681fb249a171491f41fb80da3a4c92082651b8d07e61fc83eb0c86191c2e441f79f26048a0f9c3f707d6137415141d59152092c48341c79156092c4844085810a048a0dcc0890722355c1058d648247158c03682cb249a2282042c20701120fe41fb83eb072a0e4404281df1f26048c0dc85cf03aa1af4925885f0dea24f42ae86471daa099c6bb41b9810a077c45f9240824715f4042410981121aa41c88b6b16da3db2042c06d072a0e4492683db00de20e42ae86470c92226c067889480db0214091806d02121bc4377834c821302141ca81091cce077c94288bf02120214091891708e2048c48b810903be02141ca8e67250a0e4431f929311ba0afc4598919061a18a4036891b0cd609b41468661102a1ee40f9868f1186127a036c123010a042413686e10db21b7c1a0806d03dd048e04283950212399c0ef81c701120e441c98b5b079201b409186e10db21b7c36a9285093e18fc32392931cba0a1419b8dbe82470214084826d072a399c1fc83f102460b740dc86bf0bfd06e60dc8089010a048c37283f907ee01541c881c707922de43318f330d0a1bc408483eb0ba207dc18e911683ef02241c88b79072a399c0ef81f70d5e36fa0fbd27d0aee254c4718309112d06e692481238722042404281df072a399c9428b5b00da09b43194109821206e409181f70b0e15fc4a841f7a4f2229a0dcc08502460d1487285f71f25048e0428899122e15fc2c18913122249942f190e51192246c2ea85f706a2157c8ae891911ba298457e882e8213021437886d90dde0d3404480850dde1b643728657038e01541fc83f707d60e4400a801b07e22d6c1e480730cc60434084848b09023ccc7ed850b0d0a37446e981b90662048c1af9224838f02241c88d748333198c799418d82922e4a0a8c8a711a6092c482412d954a3342042c91508f607dc042891507f20fdc1c880150036007c32b86630cce124423c86db0dce3ccc5ad895b24d61a14039818d0332073c81b835d0e91021604281dd03ee04b424a86631e66054436383550df905461ca808503ba07dc24a86631e6604f42b58915031a0fe4010839302a20abc0cc4151810a07740fb84950cce0e4448a8b5b002a006c0a88111038e01ca0a8c1f7010a077424a86631e660e54096813d0ad60e4448a8b5b002a006c0e78073248e155c0a841f7922a02241c88b7707922dea0eec65d245904b648a812d1e6620b43208344825b0e547b689150722005400d860b0cea04b44ab866716b6155c935895b02a201cc0c68199039e071e12d81ec83331764468418d81120e44943415187222d6c03680d6825b0a4c48a4085922a) (ReplayFast.packedGroup 6 0x342c68b83c90d164aa420a84310f7e3a2c80e85bc82e307f46458c89081e05c2135c28904d62c746a18d2b04da34f2135c26b051307f46458c8f190e3254649904922c509b61368d40850b03a40fe80bb050a343c1e4801508123efc1448d131a2a2b2c40b4289802a10247df82891a5e34fc1e78d3d049241e2144c3c91a2620343df879f1ed23432142cd0f04ce09ae40687bd1c36380c68c426783fa320a124c7bf0f3e18120b8c3c31c8d03a60fe80bb19a205c407482491a3a32141e485a7008a41ec5418085044a059c2b18f2d1a4509261338cd103fa0a14252826b1a5609246a0426b99a20a241e4840f086209ac2d3840f08621ef470d87a91c3e139c149c2250ac63cb468a428d84161a2c718427b844a09ea144c4a5190e0924649428599a207f469e8c8f008a2a0c1e4907b010a059c112856324223532135cdc30f7903a60b88cd103fa09ac68e8c851a42346c02283c301d2348c2d39087044a021413dc5631e5909e62cd827884d705c40fe826b1a2609ec6978d2b1a82322c105868b082a0a2213dccd104f633441428d291a6e169c345880d008a103c25287bf0f7a3bf470d87a91b8613348138e1f1a6a145c0ab82250d923bd2142c40f050a40ac68b8d0b09121a2c586428b8d160a262a68b0d09110a1668b820b1a1509ee6438c8907863ae213cc5f71f0903a60b380e884b7005425084a907fa108c6a6417199a207f405d826b02e2096c68e8d271466321212dc60303fa096c58e8d431a5634f46a08c8b04db458c105804284b7334403c838f04d2129412d8a33190e33b4649425b894a34b46a98249841609220b8c1711a3a349c6908d1b1a4a0e3c806816e82e3180c03c81fd02e2350c6978d2b1a7a35041c684a519d905c603c838f04b6098c252826d19da34dc0b88c9284db325469c83c304c909ae0fe8267017509a66478abb1a9d099e019814f1f5909969188d1884c7321c69681711a51097e79a8ede84b734cc6478d4f02e3380c82c817084b300542018e29096212cc8098e3684931a2c1ec8e30848b128c28c84cc83fb02840d4c1a917c507ee2b18e1083f3168459b408f807e12bc3c885291e7e055c230808f1cee424a0fbc65b233507ce21184af0a4e42220edc4ef212506b62a3801f92f62a0c1a78b510ad200fc5a5880b0f823a443e2870b0ca60f2c00f822f03d21dac03181ad0b19072e0f4801e8353343c0d4880f187906a658c8b150352091c68781db0baa07cc641897b16a2072c00f81e90052414a0f9c0a50351076e01f81d7969634620eac5190fe1074e364922e838f0fec76341bb89d6119a0dcc4af20cd06de2fb8f668353343c4d88d088333086c1d98443081247942e8406d802a10047ad9071046e109c9018e291f66067c737901305660a8415684bd00d9063e12087190b4e209c00c859683171684102415d84f209ec381415183a639ba09ec015167904a635384050247036c1038109959231841fd8a7881eb3c5c74f40d7894a2082067c7bf1c2d02562c89004811300540eb81db004502162078095101901be31d845b219d01b60c58fd8803f2a0c90a907b01c2007a010c2eb02722e74102401f869e317a00dcf9503fd00560368085002a1b9424392490041005600d8627003e16b450b80148043006c01089490c6a249a010c01b0c6218bc48f401f8036189c042865700da02241c892571e66007c4a28a170d2e121c4ac86311245007e00d808500da18d424389228037021400d801f0dd21b94481401f80360214036808907f20fdc1f58391003e008403786f30dba121c26e831723aa06d415185cf211622f46bd406f8036241c01080850cae01b404483f707d60e541c88393090e1234331847d09ba23dc47d86fd11f210dc2638e5d0caa113c6e88b8116fe23ac3e58f330cde1c4c09e85650ad623fa010c08500da02241fb83eb07220fc424686f10db223ec483848708fa137447b92a50a16131c6f0401f810a124c036401b80360214145806d07f200840378071003d01be04286d30dca256c1b480d7010a18e41458657142e1a5c08485c705a20bf200dc01b05a6021200ac06d249a005406b401f81ea081200dc369010a01b400d924d090e01bc0678269003e4942037c08507f20fdc36c80550cae198c7678f32803f01b40428487108201bc1b48395019e007c2b1857324ce092c0d440cf81120e441428d64803f01b4042848701122104037927524a615e44a988e30612496a00dc08500da121c249884e802b021432b8395002a006c00f895b22a215ac15486c30331021603680cf02a204a40ae86f9010a0fac1fc81230b92120c32d90e50d86123c84c884e82bb021409183950bee15aa067c08502a204a438085e30df502160a88129010a01b41c8895112a623fc31482c5019e24e41ed866100ae01bc40d884b0e1e066c33b8a2911163be449740cf810a254409488ff058a05444a98629024616b4036848f1096057436f84830a66255433089210cd620543dc886d019e1a3c471830b065e22ea0aec08512a204a447f82c502a2254c31481230b5a0fe41f585c911ca1be433088150f72057484c86690cfe4a04347415d810a01b4247884b11c6033c241892082a304a409180850212054447f815d04fa09fc47182fb11e50576042815102ba24e409180890d420fdc1c883f11eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8c4138c97008a407c84384e704f6357a15fc40f01e20afc23b8491015a03a2248c51f20aa1efc198cefd066111de01b840f17d61ebc0148d6320fe03a424884c91e6e325a15fc0f1025a355a078c12d081e20343de8e1b0f5211dc24a84d9015a03a40508c7b008a408483d84e701e20afc67244d9881e129426c8f13088602b421684eb8a3e03a226cc38f081e20343df82d10b1e1ef43d48d7b035235f40508c9b203e41ec273827b1af112564d88bd7136220343de87a90f7e1d3c207838f05a24294766858f02ae0b8c5fc81a917f6209c5e5901f20f6139c13d8bf688ef20343de8e1b0f7e3bf4096840f0b5a2adc24a84d909d62bec05680e90a3e028463d8045204203c423b8ce489d720343df8efd015a03a428f833089b3336424a80ad01d23d041704495936212545eb85ad156e10244d8880d0f7a386c3df874f1dfa103c1c782d11d9a163c1718a8d09b203a428f8f4120b63f745e5844317ee0ecc21290290509136610d82010146089470f8bca89930e3c022836c892b26c45f7449382863eea248c14323e90db62d0821b1e1904b609684911c0e2fd40508ca0825b124409680e9081e337c1b68488892304b457c80e8825b381c096448d815e2fd212dc04504b5122e0578bdc825b02b40968bf4890b01140b38ac71ee5120e02291331696357c1328d62890304dc7a34473881e41543df874f08e61ef43d48e8b1dfa147c1c7847d17a62bd464087af2126453425282d120b61594266866d0c6210dc2cc447d8a3e0fda23dca31144a1bd4516447989420a1223bcfb3033111ce7a98ace849701141cb83db0ab607bc5fc8beb0a9a421c0428a6313fa092c2b18a510de227fa0e9c42303a511c65e680f917f911b634591950f19119e25c828488ab10948f343f9807e00a407e83f921f110e6201829e87fb12ec8d443f9972a3f321fbc3f71376475a1fbc68b0b6a27521f8c42705410fae213839187fe0e421e5c26515ad0e6e25a839a8787151c1dbc5a1043246e21cdc141212d0e562cd8f6a8727339c7ea8d9e872312bc1504381880e0df62d3829886f3085c7c6418d880e06321bac08b23610db682c8e5e86c71a9c50d91e286b7101c158c4af084a0a120c3c52706aa101c1ad82a3043616848a58c310d3a372400e81c51f92189415b82b1030e2f0a1afc03301422d946518fdd18f50d7629986a7080e087c2fe8ae50b9e286c83284dc86b71ab434943598d6608847878149004a2b821aac4070d6605248fe42838a8e0a0a1a9c21105d643721a6d1b70269047661a811d18a10d1e207838f18aa2d7461a434585d64324101809b0c010d0614f8d6c86632b2c82d432f881e3a94022896315f233645528d64823b0e3c207851f08661efc25187bd0f021d3c75280ff02b617cc08e432d95ae328a195caa519310c9e4b38d99008a147c89491a719c60a7c6cb432595f235ea18ece9d01750c6e8da900921810c5e5528bec8617194c32a83b68613108c2d78ee2860f03f482e42ff9c0608ac54f42fd814a2f4a00bc011002d06662d0819885d310242d082e885e71b0c34b901885e309040ff42e58886402a170c0a119350b66615804522663e442118c5085a301e482142cb88460a4a164c3cf1ee90b162518794838f071c3ad42c385da080a160c2ed04010afe11285632421031e0ab82251de9005600a80c6856b005439540f3802a03ca157c0151669073600a81cc855b005471442a7802a3efa151c0151fd90a8600a8f1c853f00547db419f802a067a14cc01521050a4e00a9006851300547114285802a0ff2011c015004509a600a859b0096109c71482410e3204ac77b85430bee17ba133c44b2005099600a8b0081d303a4131ca9d1879096e3f98f7283fb17ec76941a9a01a41f2096d0b102dd03a607480af035103a668480e903fa02ec0199103025909261159086825b03a40fe80bb1b9a343c686801501d204b413381d7080e169c84183c31a2e3454217854d1e5d075e10d8b9882e341640b7412d825a09941e18d0c825b07f42078263192a322409692a91c66324a096c40f19120f0c07ac21b0b4200c48b885471f3503a668480e903fa02ec14c81d702e203d4687812d0b4e2a946688045079241ec042901f052504b65528cd10806169c10b825b050903d60fe8c8b191e04b420783c9042e169c201803308621efc3a78ecd05c60f6410181c501e905c61348d2f1a2609240b84269954a344c0b88217051233420ebc2991a1e09a40eb81fd19163254649812d071e03fc53f426983fa09a214cc3b905310a16406907b0f7e08943a782851d950a6668781fd1906075e02281d684d309a469e42898792103c21887bf0f7a1d3c70d8e1f044a3b34142c2e3062909b62258031079e400a135c44b071a3bf43cf83e7099e10e42c7903081d3342407481fd01760a14135826d002a344c14484150806045c68b8299164234ac954868b053e0f047068dc10a8e191c2de8ea10f8a43542198d3f0a2e12ec1188fd2853f00543458415080610c43df8efd1d163edc2de878d1a7e151c1f28519230a0eca14cc3c9082a100c21887bf1d16342c954868b0b7a151c772428983fa322c6478c8719264aa467880150d16100c77e8e8b0f1a16f41f285471f6e0ecc64884430a321322136cd1302e209b46978249879e1054124843084db) (ReplayFast.packedGroup 6 0x61c0d682451b2610240e54245808a2d2c1228af91af9091620790550f7e1e7c0229133004a0c9420482a71ed235e20d6c1ad0806061c0b880e9004a364c1228d91054e36548109011091a3572122c171146e03a20e5c04522662d2c6c882a71b2906b60c38171022e03a40228025081e30cc82a913302ae1ef43e08e1b0f523a4470f85e908c201145a5840321f206b40e580af17f5072e0e580af054e2fda0e5cd970976108c3648514835b01145a58225035a36645ac83f317f506b620181ad1ac20a9c6af41ad844a100c19382a717ee2d3c1f9418782e203a420781ad030e072c7a48d768397072c2078f49045b02bc5f741cb881e3d241978d56830f100c0b880451696061c6ca8171008a03a48998025053e36420c3c0e9101a1efc7458efd08fa01145a58025030e20343df8e8b1dfa11f42018045226600940ddcaa5068106b60b8880d0f823a4487480e882e302c40b841a99e9235f20b8c1a902e202142078f49015a2fba0d4c171010a01145a580ad035a06a45fd41ad815a2fd20d4c403101a1efc77e8025154a0a7c5f68bf70d160912042c045010a15a490a8655101a1f047488b4b13622cb401481cb1c41061e5528d7082e3009409b8171035226c43d78dbd1f62009409b81a91362061c0ba8eeb1de506a60b88045035202b45a58c04835340840568bfa82e305c40d480371362358401281371f5906a602b812d004a102415389b1030f103c6ae8d572082357a0b8c171015a2fe401281371f6105c60b880ad025905c601281371f5a004c89d8a88811f25ac0744025811e00944b580b101d1009604780af004a2f5a047c18719ae0096012896b011d00960128171015e03c60528bca804b061c04780251d3605c403c80f1081e20343df87c50f7a20143d481a917d606b42c88b4b1ca640fc2b38fa30092011c25585db06a208b40dd876a835b028465941a9880e169c14c8c01014232ba0b8c8f1011f03a40588187011e03a40518c96811f03c40748187035205c4242808f241a1ebc6dd408f830e06a40b8848501e2103c0478b67035a38da0b8c0f101d205140d48513040e01140568187004a101c1c78259180a164483e90350f7e3004745817084b3030405685a7176a096c60041a98352061c01291591aad06a607480ad030e2faa0b8d20b1d3100960b880af01e200940d48259018205c403c84c3081e0e3c17e803f21f20fe47ea80291c0e1c5c38a873b0e9e1ea40ae8c0b2126453431b8655086e159422787cb1cae1c4c3f584ac84b3030472f900104b61cc461387ad224a17a412c8c28835303c455b835d02e303c40b88dcd030e06a401280f1081e300c01f90f91faa404438a8db91b7a1ea4849825988c206e20d4c17101e237340c3817101e2009455b81a9192e09645f590111ac509661328259151e3f545b441a986ea03c20b8c025030e06a46d0847302e2397a0d4c1a9030e03c4012848305c3028464b41a9804a061c0d48da11c0e300a0d4c18701e22fac7039011072609946d14025830e03c407480250162358405180b1015a46c2012c0e9016202b40c380250352381c17041a981462f32012c1870352355406080251ac106a61ac80c104b606a2012c0f12206004c10b8145015a061c01285a1230e367c5fe820305c60e9a1acc18706b211ce87d8cb086b303c40a28187004a0b860518ca883530be40c38d6101e205140c38407004a168410d8fad1b3e004c6e48e98830f03c40d482e101d225ac1ac818703520b84078840f08621efc745874f01d23f743de8e1b1cbe3734074896b006e38dc2a3847322062fb2239c20b0b6e2fdc5e5858f06b511ae0f3846a85c306a4074896b0352103c0c385ad01d20d7c7a48cd9081e3d2447882e086bf091c55e8bee830f26c40c343599b9a2f5a0c3c18717ae338c0d480e901e20d640508c7a86b30114810913319c209946724187830e06a407480f111e20d6474d835f0142101c6138e3706b614fc7f78f1522950d7e6e68bd286b306a407480f11d360d6405082a317ed0d6607882471b9a46c20c3c1a901e20d64074840f030e3a6c1af80a102590d7e05082a3181e12243df8f5717ed061e074840f1796329464d821b022e122401890030f7e110c3a7818706bd0d660d488f101d106a64d880f1015a2f5c05680a31796103c21887bd0f52386c0228249204e17a47b9815708c22fec6208bf6825b35ec7038bf8804b03c40b78e971f5a004c012821b0b422b841ac8dc881e303c466f81a9014204b407488f101e2328210ec6a90ba106a609680e901e225ac5fa412d815a02c409641338596174a096c0f117ea26c46ae40f181e2122c07480af025a41fc5eb412d81e204b424580a5081e03a482a87bf0e9e3bf428f80af08ee091c1c78f4120b6110c6e08473026641dc0d4821d20fe3b345ea82e323fd04ce074907f0265122e05880f0825b04b466c80f1025a02bc06084a5071e2fbc01f87af0052084c6be82350b4e3c2223bc0f1025a103c23b8cd9016203a482a87bd0f5241fc05880e9043e02942d68ab7015e10245e48a85008a44cc892848b17c23ecc7ad447781e2087c204840f071e01e425280b101d2147c82a87bf0e9e301c1308ecd05c6472215fc02906d903c60788cd701e2103c1c782bf1ac220340d487bf0f7a358c3a782d10f524294766858f02ae)) (q (ReplayFast.packedGroup 6 0x4312070c02514ae047c0128a57033230ac0708c5500e2313c1e4816f06a231420b7c02514ae0664615804500e2313c20283c90a6a3734624816f085e1ef470d8f73186a41b42218ade8333295c01280a7023f2eec0708c5500e2313c5598aaf1c0e06dc62440e194ae00940708a331855038652b8025014e1ebc5dd4071804a295c0cc8071035a072a038c11f004a295c0388c51079203820d6c0ab136231120ccc3c9081e295c0128bbb033203a482a87bf0a3e047c0388c5108462acc557838f15f2312420083a7054e30d20ccc11f004a295c0388c510792029c070c27918550226044915080e30f2483c87bd0f52386c28c811f0b36009452b8aad1562103c2fb807120d6424c2b1856908ca03840f481e7188a480c61582d91c3e03a42b0853907122952070c3c920f201c43e08e9100523882038c11f0bee166c52b8025177601c452b80250a320f2483c87bd0f022eec07080e905b2103c0d640e1879241e43de87a91c3614640128a57155a2ac40c980a71856409c70f85e909ce038411283a10ac615f429c8a550bda1b745374071823e17dc1e490790f7a14642cd8a57004a066416c80e90a720e4c0388a5c8333047c2fb83c920f21ef43c084a30a32103c0cc411f804a295c62a8b4b008a30ac3d78bbb06be314405380e9084a103c1e4907d0ace02a462287bd0f523e8c23087bf008e01240038001071e0dd40f2811f186a14b4825411f8a3e1d3c77e8aad15622acc55783a720b6129416890c31892047c266844522c2433429d4375814e03a428f8c5520fa11843df874f0a5a0dd482590ef186a43d4194435f804a295c62a83c920fa1ebc5dd87bf0f3e0d7c7b48c48845308a435c85e086830d0413443a788023bf4168905b0b1e110c7c490290c9d0e062d08380872717dc29c8a0c87030864864437594b601c4505435f806a0f241ec91750886205a1acd01307550d4625784230a56442a1a0c4011f890cbe2008ee48657108c28a83fb0be90c9e73983259f523d5218bc80d0f7a1ea43e288050792103c2b3859116963e8c2ed84f521790c3610a8b9885fb14cc8fb41db8a8617ba08dc11b204d043e70d87a903b6409a083c10f020e1f5a179c51f16a90b863458a6d1d890b167458efd0d1629b43c6424b814e03a2042c02d010906b602582c48333012c3ca418b8b4e1c64413801900a60bc417382230632417c19081bc82e3166c525412f894a039c06082e3212104b617181bf031503c625f859b05e5031e0228e1b0f5202440639026811f070c8b691ba810b08343ab4025810a02bc04780f11c0e0092047c08f004a021405780451696381c5fd408f82e2101c04281ad048900960b88085011e06b409680e9079200940cc84b5080e02bc12582e10e62409c0ab812f002300447fd42e19d221eb487690e91821092e20382459e3e3fea0d6c171027e0f240124199814a326a096c0b10109023e0b88085006e101c1e48ffd004902161e48085025a0b840cc812d035a023c05180e917d6381c8088da2811f05c4012808f0332092a047c12d010a023c0d6c171004a04fc25a830d025a35840b88199035a028c71b854701d2009409f8513040e04b44b5880d239e30120ccc12d010a0b840b88025027e12d42038f0b048a04b4042808f88e2023c042812d08e6103c0518f49195104b60b88025027e04b40198fad025a028417e8085062d04b60b88025027e12d42038f0b05fa066409680a306be07bc1ed8eba85fb05c4012813f096a0bf4186c4571f5d0bf60cc8171061a009405081ef027e17fc17e89b313250bf60b88025061a02840cc8e370a8e04fc2898207096a101c40687bf1d163fd42db85bd05fa163c3438ee115d20a12186c1ad1b9a05c20ccc30d010a05c4012813f096a101c0cc80a11e160c5e652840f062d06661868171004a12d4203819901460ab4074896b06bd06661868085033104b6042840f025a0c5e7a48c9a861b05c46e6824582e2009425a8407048a0fc405d424582e2091401242fd83ce2fea125c0bb027e12d410d82af1d563b64214408582e2009409f8085224e02140128171011602ec0d4c13f096a3c92042c085015a03a40d48d61008a40848998d9902e20e046cb41a9849605c40128085015a03a402291331696101c2078f4903520a7c6bc424b82e2373404241ad82e2009409f84b5035902160458171004a02ec042824b17de091609f8e54835b392c05d4187960a03a20b8c3c902e2061c65080a301d225ac0508bf4830f061c0b881ad101a1efc3cf80a11ed2326a0d6c199014603a483f8af917dd066664d8e071795061e0b8818701d2066405780a520fe2f2a0ccc171035a06640508025030e03a420790550f7e3bf40cc82450e76147c6528c97194e2d2c000800706560dcc10d8f1307b2110c23d825989a20c3406a42458142100c65282a72426328a0ccc40f004a061c07490550f7a1ea43df8efd0a3e2adc01b824520fe2fe45e58a8d17f63e8c2308fad043616840cc8f451c4e0abc212809d17ee2a248e4810b003a110c8284245881e00940c380e920aa1efc77e8ab7006e100c1228bf917962a3415382ad17ee12f425f810b20263c42122c187039741fc07441ad901a1efc745802502e2061c074851f1dfa0fdc4b5831701420caa0c3c0a3015a02c464b89b1179505c6012817101d2) (ReplayFast.packedGroup 6 0x13bc2f4401b803600146c4401b823e01ac033801b01e204b475387210186108c04140c39c36387c11285f90b36063a041c18b1d4e1f6c061872100ee44dc016841b008a3f040b484a31c36387c1a787251d220e3c0ae800517e62d141e68e211cb2043c0f481e30aca3ee485a87050c6219b4041418b800a362a096c067003601ac08f80f1016601ac022841b000a06dc033801b00d6047c1198045083600140168ea71f821c840ab8e1b1c3e08940968589164e0fca096ce1b1c3e089420082a7000a2e9c1f940f1808a01dc002838f005a3a9c39087251c36387c0968ceb01e22ffc1e6818b1fc504b61128e1901823b34096870681e300d45b1823307b20cbc8ba855301e23d5208fc06700d6001408f81ad03b602c462641db808a106c00281b708020a9c0ed80051a21076e022800517e646b46c541ad800a02bc0d680b3188506b600280af006a1004022841b23e630ec1538c7307b20b948ba418f8bde150c7cc4125808a00147e58e5f1a05019e033811f00d604945ad8005031e06b40588c64835b00140588796831f17e42cd80051aea00140d684231a22406c8118c1e824b17e42cd8005015e31941e280311ed2112c0d6879d0846386c3d48c73204e17a425184ef213d04860ac825e80d70544035811f003608cc10a806c823f006c075c0051ab501ae2d6812100cf00146ba8065878a3dd200dc0051b12006c03280371f5a01ac022841b0116091c002838f00ce02ec09b8bf3057e3372033c01b00ca01ac19780ad006e2a6c022841b000a2d1c6888fb3036e362c322851b1c2a35a2032c06b031e006c2cd800500ca35a41048f7917e6082404087211c36409c0ab80051c3e27ac112804500ee166c1c7802d025e2d1c1f98cdc80cb3a9c0028b4704322b3439087251c363a4470f87ef044a2fcc562803507b245d200dc0051b12001413b801b031e00147ba8d74803717dc002801b16b60ba42a38d75023e2fca00dc0330bee10242cd80eb04362a6c1748fad210a0b3c320855d2312006c30a853d0a822a6400a812513de008c333806500ce271a075c4090b3608848fa85cd210a0c8c903406b80d607942fb8005079a03ac0ed8bd083cb07940354277878a35d20edc401055a166c2138005048e06640f787d3048219f42f7854305e2081410c836107c6049c4c940eb8bee001401a83d9065e45d42298c9f0802166c21382ad23f61514917867d20524054260406b8bee16b40908005193e076c7bc8bf3000a327c21385f70b36012c3e98241014e06842f785430d921b0c178820504320bdc075802300d626fa0edc4270b36081c12081db225d08a6200834083cb0f140e5c0051ae906de68891f319b905be0b78bba835b3e445e2416b880239147d982cb096e2a2a090c15102d604840c7419983162fca0c7c0051899062e0f38d5a82df079c622406da40602ac32d806c82d700146c64151800a327a090c4091f8a3cda08fc02b1e0e0d2208ec3fb018d012610680810e4e38b43948ea100920b82072c4050bee0e52070d0890e2a0d22038c167005205da024c2831781011e0a88e3d23c1009685787aa803f167c2334005804a295c0028bbb007e20343e08e9121f2007a002c02514ae20343de87a90792011c0248c5101c2011c0128a5700923144211800515ae31240388391189d01c652b8025015201246288047000a20343df840f00e230d40c0818e80e32b5c624803500961d3c1c784a505a2163c0d0824102ae3cb409080888093007c0128a57000a20343de8e1b236a30ac56b8c4923a2295c012800518a620343de8e1b003e46d461580a9188a011c213851d09d21e043df8efd081e4304251811d0b4e06841208c4702ae0bac27f87fd23761adc5884047803e009452b800518a620343de87a90f8a20141e4840f18aa0c5c81f8b4b21da3144112800118560ca455a818118920d1c8e8401f804a295c40687bd0f520f2420780e9008e2eec01f87af16a2424c62a856308c2007c62881ad18562a0c8438157044a01c200fc02514ae001462980471776381c6248b510ac61ebc62a880d0f7a1ea41e4840f21260e3c231804918562a0c0b584f7148616544d8802514ae0014629803f0792421c5a885690aca1ebc5568ab1045e007c2a5876a80931e041c784270092313c89a8c3504ee163c01c908e8093109c5598aaf081e146425185a7015609042fa86b709fe14e40ab818a808f009452b880d0f7a1ea41e4804718aa012462880a701c330ac0228a83210e48542738157044a11842b180718d920caa024c02514ae0014629840f00923d246244049804a295c1e480a718562a0c90a84fb09de118408683d90a72297424e86d914bd011e0128a57101a1ef43d483c921da029c615400581c203a40128a57008e31540248c510a3a276c0024047800a038480880e8800b295c01280050092011c628404994ae00940388265189d011e0028a57004a03840748071189e10141e4851d086a1ef470d91b518560ab425a8e9b1869001652b8025177601c46278c55000a31445a58045054630aa002c02514ae31542b380e101d201c46278aad15620f24207838f0a3a28dc21a8c2b1b9a1efc3e287bd088231243cf8eb1100a1ea462280e504523e8c00080050092011c2318295073a10742d085470c6a152404183b71f361c14623820703ca))) (q (q (ReplayFast.packedGroup 6 0x188c08684c105d61ff48be8073002e013c0b9826487b739cc1ec8035051a043429c8497093e01bc2ac86210a8203ca146cd11051a0f8c1ca83db2256115c0f78199086a1114618843712de066c0cb899313f627740a4873c886f11fc50384ed09de28744ee836523890f6e1468395086e0f6a222c1ef033210d45064437833207bc21a8a0d0a36362221ac48f12de03f45f943db851a0f8c01b8e0d1b82114c0f781991e2a28042a0853d01e6285450383b51afd0a361ca83e307b2373405083db04ee351464684a3203e3344552828d1ad10f6e1ed8f12885f057c3cc43db888637340508d8907b6327a1f1c3e30179103e022900a87c70f8c6e6839508860ee46c48c4d1a220fe6251851b1f490f8e05c839500960f6401a83ad07de0fa41f18241162e17bc2a1907301110f8e73985471b9a43946c48d8f077216447fa87f50ffe1f6c0408c670ace253489b4083840e082c041851287b7057c3cc8d6920162a9400380451dfe33da1e5c20704163e346b443b9841a31321d3c41323b90e864088cfa873b079c8798e16872b0dd46c54393805a42721bfc44313a635ba1bac0051b050d8e85f8fa486c31644115842116e619c42bc85dc86bf1ca43938ea11c5a16ea01cc03905410d4639b8280868f075c809832e8683006c6c3433d80360cee0028d86865710847ff432980560f448b8431781d2351a030c7cf08d100768c1801d00c10c3e1e88fe120f90c360028bf0860700146b942f784120bda0d8c1b117510bde3b98bce85e3001462542e98036363a172d1410f2d0b662258dfa835306a463942318a5a08c2167c53306c5018630e8060859b101478541db881e076a061c5ab018501be1ec806e858700c45e342bf80ee1df2156d1a315890a9e87790e6852f08244f84295879e41d2030c61300c10a0603b82808523076c6f2841f197d0a0e6f58cf91b863302076c49d0fc203b404442799ada35a42658dc484ef03a469d427198ba37147ba8dbe84d30dfc1c3810d21a10996088825f8cce434212dc10d093907a66d28c5903d2369a126d1451b7d03ce079846e848703ac8de8c8c8453295451d824d141906a661d8985185d06461e98fa082ff05fc121418b84e2064428381d882a30c144d383031339033636485310dfd006e00d815080e30cf419d82cd1cc101b601e841f15721cb404840479faa33ca00dc01b00da03341328d830822011c5f883d5045235640f3818b193a00f489980e9035201c466d42298162029488080e9193a400466d421f9faa31f20c5c06d0316033603683b9019905c666d8fdd1b05033600d804717e201b41ea8f37193a03340ea8d58819b36042d68ab70812087c0b890711b061a1c2518519019a41e20eac02915c5072e07e803d1fa105c6204859b084617e410f8545039505b64fa8087132503962898137017501b600d8d7f0036312c0238bf1167e01b420285ad156e05b46b9830d1ab2437c64e82ad096612c480980e482db006c0238bf107aa01b41cb83db061a35640f781e70bee2802036c04700362fc4036801b1b0101b600d8c4b003601b41148d8280db006c85c8d7308022cfc2d68ab70b363ecc144801b080201b46ac80470b3607bc0f385f702d901b600d806d193a0f5420a817103aa360a0b8cea30e42386c58f822502e101b6013801b04b635cc12f84110a3201b212fc01b052e360a12dc3d1052e360c2089063015603a2125c013075901b62d68ab707aa20a40364229882248120b6c5c90b9a396c4c94047808e054600d8d7e808f011c050801b008e312c1148d73079e05b40a88d8082db05b41254233810e27920fbc15902be3382023c01b1afe07dc02380e9003600cc10d82331ae60f3c5828d8104ca2d946c18e9b19b508ce59f80330b5a2adc7898dcd07b229c42218d810996360a0fbc1f7008e02e20fbc5ad156e17e411a821523fe07dc7c08543038a38e42f6830f1eba19fc350855d03ae404a0f8c0330c89011e056804683cb055c3d241e384122e820b5cd590412359a023c01b1afe05ac00d80b3008e312c6b9802f0a6a356464e9141082a4634801820908862bcc6b3416b8036011c6258d731b0245047ba40479b9a006c6bf801b1b0216b455b81e3021a0f64197852f0aaa154c0238a2b02d5078e00d803503ca0f648ba844303c507a60f88da883cb006c62541e383e2360a0edc411082a330a0ebc03507b2114c8ba41cb8b36108c75f8284836f2bbc63241ad88020a4432585550c9d030e10c82c28037030c186801a824b409c0758005024a351a0c7cd451f9637da090c41b008a0482001c25b1b86000c7b240c38186006a0c5c59b04822dc479b4151880a3f14134412d87b6262a087c08b0171030e00280c303ae3132078c0ad189903ae0af9276818703c4096810f01d6030c00d80051b9a35d40a88045000a062c1048d69073642dc397816883172f3c0c584b502763c920c5c0450e42386c002816999ba3dcc6c5412d8186029c087c0c30036043c0028dcd1ae9043e061810f0035047e0228588821f1014002859b1a22047c64f80450532043a08fc005080a0ab41e584a1096a362c7f88cdc821f16246c540f184ca006a061c0051ab600145f9807b017a030c3fb87388187009c00d80050a6a072c22b8af31ad21fbc3fc8b968107050c6b4406b844a2a240098fac80cf) (ReplayFast.packedGroup 6 0x102c15084b70526169c144815301ba08ec11f8105021314bc18486c902660e1c8c982b8820b35a4261861117562dec22f86b503a103762d381051de1000e0568002810700146374003802e000c01a83d922ea110c0538dcd021a006c2d68539145610a404180dd156e00147f281e9185a31ac6378c390456261206ec01b185e2b0462d8c7704563f940d44083803610a419785550aa610040eb8dcd0b5a020c55b80051fca18947ce86970b9e081c04087210e460a0c3df90d51b05020e64f8d8b0b5a45a400d8429080200b419785550aa6075c7f286251f3a1a5c2e7820700fe1c846e18cdc8007000c00b801b0f36020c084810d01ba096c00281ed1ba5042600b800301061aa429c83850e02199c331801b0dfa3d7c08680dd0f36197c09c84d315de00146348c6b19a630e2041c30301060bc429c83cf0251020e04182bf00361e6c0028da9186e369a041c08315de0014635836f18d1020e00d879b000a020c86b851903c635b2041c1e31b89000e00b810d0036000c04180dd880a14e48828385028e12cc30c91c68107000c6ba8539080a1a9c0418c5b1b4a0f1409140839ad2313429c84050d4e459c00d82090106029c1e280dc81071a9c20281088007020c00186a905b2376c6e78dd919ea029c80f8cbc85b3006c1b282d907250d9605383c885b3029c00d80db01bb32fc1b28de481b70b641e2820701b5000e6b483cb1bb6029c00140838a72043400d83e3070a04e4354808301b90f8e6b4801b079636746ef8c651b9e0824016807f0e42386c05383db9b3a380c65e43cb80360dfa1e4caef18ee319c6178c711ed23d2c876437f9ad2029c1bf8aef18b631dc6339021185d0dfe1bf83939b4a01946d7437f84120b6465f8de31bd23dd47d5858521b50b6639c87211c360f14568837f1c060b621bfc44b1991059e656816719d5000e6ce8c651b9e33d465e820900050d9639c87211c36370c6758cf71c06341a1a8cb830101056e0ad84f11fb9005e00b83399ab60b6e0028d58857f0f241e78d9a852b051c29b83851ce2055c81d9176851b0f348494265996e39ca0dec397044615342ad89a481db3fe45e7404f94a6128c28c804e802f06f400b80ed0605090e40283608107020c37e42339b861c848bf41bd81da06f20b7c005079e31b45d0802f04120dfc80140ed81da05bc081408385a6020a102c22b052905be10280ec824b0b4c0b740ed9b1a049455e8395002e03b409280f90ab6153487b83cb139a04fc0c4824304650496092801704ca03b2033cc67036e1534018839f0f3a386c3d48067204d09962a6855b015a0ee451f822313a6110c7a88c4c81db005c076826505190ace77d905921950a366ee80051ba909960768d93072a0994208826c84cb03b46c6425f9d4a359a076c0ed04be005c181425f81da08161ca81cf88223d22076c01701da35d20c7c49f039e1272076c0ed024b005c0cc81ef0ab6153450840ed802e35d407c80ed024a33246f18045015a063c397879f0a9a0f14797412581f203b41ca8125197e02b413b851b02be10bc1028d6881271cbc0494205954a1d5467b4125872a03e40768017040a327c1c6825f00ee105c2518217154a0624121812513ce1cbc77e83e71a2216c4527425f9ad2082c2ad854d147e021c4e64205815a03b20e7c43b01e503b60768017072a073c102825b800a318a102c411000a07b65538dd0839f03b454082f0839b0d4470141bd802e35d20b7c2eb067103b662680171aea36241dc854d1cf1032e07682be802f032c00b8103800a361206ec6ff1ec60d940de40cb81ba373406e80cb002e0e547898443000a132c6c040dd8196005c1ca80dd1c6e040c074800517e214740f781e70a662832081c547080610440a28513040e07bc0028103086626bc3df8e8b0b7a1a1c0b78c1b0a6e42520b7c1e70a6e2832081c4110a2e44ac0a28513040e0f041d284311c92040a06ec395002e001406e8bf101d20c7c3e08e9102dd037600b8005072a032c24981730a3243543df8efd1d1603746b34173800a36020b7c1e707aa43c20b6ce0d0766110c1e0842c82070ecc66584e081db2c9427c902481bb2f044dd846c81970e5400b80cb05e210441c98dcd000a14646c040cb817a005c1ca81ef0a720014065845713a6088c4468f4313e9032e002841101960f0421887bf0e4603741068eed17e103760f78c6902de2a52065c411000a032c00284110a3229741ea90d71779032e60a8c69041a0cd200bc0171b19020e7af8338802f005c14680cb010607bc0cc816c8197313400b8bf3227235fa047c04d0765013e71789d4809b183c8514017851a02b414683db0a72114c08683d9006a0ee400b804f147e28c402685850aee27d40658a40809f0f6400b85a9051a04341ed85391456114c01a8223009a096c0478623038a3ea40658073009e15c4173826481970b6c886408f87b228ac01a808f00e638f44c0408f85b607b415481c3039e29647aa404d88ea11bc02680ec802f0ee41ec85a907b60a3478a877b0a7a150429c8453021a0f6401a805703260e5c079825b05a6005c51a8a3112e6288452080dd057a0ed408183d70f6a1d1a00bcdcd014e14e41ec80350a82114c079825b0c460ea40868a2b0446005c80b842905ce097c1118f7122fa0e1415981cd011e08140658e70802f)) (q (ReplayFast.packedGroup 6 0x21400d800501ba318c00180a7136e2bbc569844308963dbc63440dd81b60014042801b0006029c07f80dd19763dd44128cc081ff036c00283cf1ae5037658187bf0e460374124800100f9037600287391bad021606d808502ea021406d8003000a31640028057021a00b40828dcd1b4e3a9c3908e1901ba36b475e8d5502460e1407f8ce881bb2cbc06e4105800a029c65584151e92366a042c0db0206036c04282f081bb3b5c364842307b214bc05385a703a62c3c0ec8e9f047e0fb40828a72810b036c0428003000a029c02b810d1b9a04745738cc100923a9c65a80dd0e42048c1c28cc71c3231f407fc0ff214a2134404890082fb05bc0bc411d8a5e0f646e68005023a455c3948721100a386c1b08def0d92169c0e98b0f1d3e08940f28a72823b1054106800500ae01240168ea721ae1ca439087250e4e3a8475888051c321d94716816f02f2047476b8b0701b90476002811d02460d8467f4179894a03048528ecd099e034c06a834b057a1e1c3a2867682df110c2638264823b08340028dcb16de2cac85040dd9d4e14bc08683d91456373410680a708461b2476b80dd070a3b2434386a506be062c1f68a7303b2443c082c1791e7d037676b86c91d4e1c8470c80dd19de441c539408581b6021408280051baa0014053811d1bd9041606d80a7000a05bc06d80050006021405381a71ba22ddc65d91570e5220141b08dd708461b2476b817d0f2206e42d38104834f2a0406d410583b205e2042c0db010a00146ea82c918d90216001852f01b6029c0028105070a02140b7cc630267485c6164085800a083404280810e521c8c40287bf02de001458183cf06c2375a042c20d000a3b2434380810e521c9c7508eb11c5a16f42dc83e107ca163c04284cf161e0e641128cbb04a200b416f4105800a01640828f4918c50416261840b041a041406ec4231dae0204099872901ba0da43a6410580b200142618105049a09c2082c20d020905d60028daa82df2a0465d411d998a10540b74105800a04146ea8ba118d90416002868b05162dd465d922b1bad036e0568d5b189a041400180db1b9a029c8c384050d4e3dbc2218d69041200b45cb801b0e42386c08e8f510a8e2b7206dc175020a000c29886a9070a286c37e86c501b62b341a340db82ea041405386a90036069c6f180db1bb1069e0d38cbf00ca32f20d3c01b036e069c3908e1b1c0635fa0dbcdfb1bd201946ef41a78e7235d20bac1051ad2006c05381319b1e00b4104807f0e42386c6bf8e03193d048e2988175021a45ca08ecddf07b6373a084c6c90a62106c1a8808102ae1c8408e8800820b029c0828109024636cc62d8db51b5e36946568dcd1b3a0a546e68d9d14a638ca091c109020a029c0918c75185e319c6388c77045637340db8eae8247042408280030a5e029c0988123034e33346f38df91b9a37748e69020834f0e1410681a71afe08ac2c880451c06177c39786b71d1642a437e41239c02083409141319ad208240538123026233346f38df906f637346ee4131814e35a410481230262069e6648cbf1b9a38cc65e413184120204097c2430e51048e7008de91bf637343848dde8213041400180a7021236cc62d8db51b4a32b41c78123231633ac25291430501048e6da8db3138635a2084c105000614bc053812f23160e140848c75185e319c63b8131187504260848ea70e42386c0918729100a3a84390807521421a1c37e86b7164a32fc79e8c7e821300b403a8e011bd2333c683820d00fe0e3c20d84a502122b543904131894a0e3c0e6412f820a029c6b481a71ad204c42618105000614bc05382090102054c3948721025e2aac0ba8ea10f5238045d98de9199e1a2c022841b03a2377c1ec835f07d229cc85586c508c20efc2b18cb7064d0746261837e8263041405381e31ad204c42c781d1034e08240408729025e3a843c68e0083c70414001852f014e462c1c28e7102ae078c6d98db51b4a32b46758591071e10640f4902683c7000c29783851ce2055c8c58105014e078c63a8c2f18ce31dc61d841b204a0e3c2c881e985a21cba0f1c0030a5e0e1473881572316029c75387211c3638648528d07204a31fa098c13103a304146da8d6918b6270c6d941319ad20414001852f014e069c10480810e5204bc3c78e0102121a2c0ba81311ce20b8c18841a798ea30bc6338c771d1a458a097c7211c361ca47509163024733347018de6821302043908e1b005a01d46f48ccf1a0e0e3c022812e820b0414001852f014e169c3648109024637e46388daf1bc6332420d80c70e42455a091c7910532069c26d8ec88213169c21180a70d923b5c587812303b208fc08487910372055c0bc8b8d17560e0c5758ac1041a0d42084c6c90a5e37e46388daf173e378c6648109041a29cc0ab83508353106c063418b87f604a6118873e820b000c21185a702520412097d069025d04162618003020a3b5c0a94105898604141ec80350006029c76b842301ba08fc11d8d690b4e14bc36481a907da29cc79f815702f209f413f86110c3e2e345758ac10d6a0c141a8417982f214bc184842303163b0433380cc8353169c0e983ae820b000c21185a7020a04a63648385024617ac76485432475048e2d3852f0612108c3648b0f070a17ac0ec8e71019a15bc0bc86670c4627ba082c4230986) (q (ReplayFast.packedGroup 6 0x4fc0a280e9000a011c6e9410d821a04c405880e9000a00dc05282130b4e2d945da821f198504c600280a51981021608280a5020a033c1818085016204c2099c25d19b504c60748005193a001489583c108ae00f489981311be6149c618825d19fd0216042810d816204ca008c13f0022393a082c0051ae6033c0be82f1021a02ac08283eb01d23a8c39187bf063e0dd2082c0ab01d200140828ff71bd504168d58005015603a411b8cf91d463fdc39087231bd638643df83d5086204145ec419f87fe0fc2086c2f1021a047209cc6a70bfa04e20bec00505e241146c3416f8aa6155422b840103ba420480940cf819e0b6a0b4c4010b4208648ef902904390546200859f1f1e0d62067c0cf0619034670d80d0821313ac86b40d182be0344084413b85c625b209cc5a1237d03462eb87a4819f034406740ff8d0203fa068c0d1027202ac2204139814a4182068d04501a20474099c0e907aa2922098d23913a1034600280b11895033e06880cf000a029462540cf81a202ac06780e8825f100c0cf9227024b1e4c1d940d18606047408680d105e104363ae8ea681a302c408680e901fa147c0608029094a385c3df87c71dfa1cec3a78767099a034476681a305761ddc3ef410d821a00a407484eb20fe03f44f98cc700363312091cc9300363252086c123021a3342091c0e91d3a100c83f812301fa32d46e5803d1fa206ea091c51f1c2e1efc77e8e8b07ed0436002851f005203f44f98c7c8213128c8ad410582ae071a067cea30e46033a07fc683050903c625d834481db15342ad80ed010e260a076c55b0a9a279206dd16304561ffc0f080de80cf146c0af8763240101262de85b90a8e0f9479583b08007000c06380da8007000c02480ed0bfe1aa40338401070a01540788147220a08641db90c7067e0a9473040f1800603b42ff8067009203c429886a9070a00d402a810d07b20cbc515834722ea171436286fb08ea0b4c28781a5067d03c606d80ed0f3600140b990d70a32360a076c0ed1ab2001406d40ed814e019c06d80f101da036c002801b1b0a036c002801b208e020439187bf0e523a84033803501fe10cc1ef83e106c503fe06d80050036411c04087271c5a1c943b287211c321ca4750806700923b5c17c805702de336c016817881e3076c1ba8aa701d9036e6bf80f1014e356c64f800301b617fc08282e881b7029c06d8d8b003601ec0998109193d036e02480ff09d23a9c3908e1b01b503fe29c8139070a39c40ab8ea70e42386c8138c9e8093029c0248338818b082404087290e4e3a847168bc1182e0b82027c12f22ad01260278049018d013e0568c4d0093019c1ec810d000614e4515803500aa01ec062800500920cbc8ba834702d606b42e285bf0b86013c36280ff1acd013e1ec803522ea110c00d8dcd0852013c13c40ff8a7243fc3948eb101fe1bec23a850f034a266a07fc10d0a7228ac1b48eb504d1013e0d683471b9a3f940a981510d063e22024c00300ce031452285ff00f6001429c8dcd00ae088c02780ff1dae054c04089a30e521c8439287271d4238643b28e2d009237140168d6f02fa33ba024c0051b0a012407640ff800a37346b68df1009237aa027c0c500ce001408180ed009e359a076c00523a503166b480c5003604c2062c0671b9a000c2ff83d90a720e5c02b80c500f635a410481930446362c76b81531346268464f852302121f9c3d983d6818b35a410480671b9a36242518d8d01021c9c71687291d420b840b789d480cf019c16d80c481ab2b6458140c59ab6019e05380c50606031403380c7815a0bc2033c0670b4203140918005005e031c103816b1f36461c8a0854703b645c2063c005005e1f6464e406780ce05a2062cd7501fe019e033830300ce35d2034c1031b19019e033801b0206048c03481250a6a051c17c8067000a02b400d819300ae312c002802f208e413c07687210e4a1c8c2a88e1b1c321d943df8c9d19b62c0c060839901aa034c15e80c50ef20a1a034c0ad00ce00146258067015a006c034801b00b22e82033c067024602b400d8133024a169c29a810d028e006c0568003027631d46668d051bce00bc5e7841b008a3e9c3908fc1018e37f209dc535015a04ea063c157018e1b84890413b828e15340768c4c824b14d40a38edb035e12d42d382eb13921aac0928eb280cf02b400d822300d204ec033838d0b4e006c63a8ccd1a0a379c03a802f179e03041bb80450e4a27643834067824614d408680ad003601a41118d6900ae019c00d8791034a06f2033c01b0986064c2ad80670a9a06940da8a2712e228e44f283710a4a19e433b413b8246006c056822300d23b5c6c685350276006c05680678ab6153451c80ed185e019c639418b800a3742091c0ad014e062c18181228317048c0b9818b0246069c00d89b704d9069e0c58123000a30b490b8c6c83170b2409141759c3a40920b4c5ff0005048e056812282670ee46c6412385ca35d207fcc9f01fe363a06dc0db193d04760028c9c820b3d3c70140ff9afe450481040dd800a04ca06dc169008a35fa042c0051981000e05680db010a16b455b800301fe036c00280dd010a006c62c8dad1cfa366a06ec00301b602142d68ab701ba03fe1ec8401006a0ebc2a991750a6204345158f550d8a1a5c37b86fd08ea06bc28740dd81b6) (ReplayFast.packedGroup 6 0x1464e804701a204240028001003637346f6811718da10540dc41178212000400d804701a2000c07480051736045c20183d91b9a3c4c7068ded0886191c22984cb0e7e37c4144923519f904260e88109000a10540e381d3020a36020e9c00501a206e46d341d183a20bc40e98109246a00145528cda83a7011c0028035220636020e8c109000a10540e6825f023b00140688d588213011c068800301d10346068804701520472068c151082a07340688108839b00148e98046838f37340234001808e373400041959ab2082c6b34001800a360400280011b0d04161068104800300142098047000202a400184eb21ae06520dcc047000604220cac001008e0284625416b884a05a2000c173067606e400040d18166011a000c195038e047406880e908260014000816b227900060748413000a43f43de8e1b0f8a3ac43df873b1dfa0344275804705e235646b3822b1c4a0dcc7898001000e094c221825881a313ac074841301a200148ee8047185a432c0f887bf066231f2068c0e9082603440748005246a011c0f88cda838f05441d380e882a3001402380af1895034600280d121fa48d417987bd0002386c58982250702336a068c0050b5a2adc0238397157e25a491a87bd1872034463584bb2342075c1a38fe502a21a7c17786850a1248ca0cac195037b03a40dcc047036f02cc0014195836e00140ca8dad198e37d420a92351d4a33fc6e58aa5227e31ba0cac005036e147c02381b91b563314865822b0f7e1f143de87230e763ac470d90251c4a00ec000800700fa31b41ec8f130886034c07b81951da2077c12a41b9800a06f464e81c7154a06e20e3c51f2196104c5f2800519b506f60c980b9036f06dc0238005198e26d40578c6e836f06dc0ddc0af008d06e6209851f08661efc7458efd000a0fdc6b341b78826147c86b82f0836b030c17682ad0386459419b410581021c8c3df851f08660f7c1f0810483170ea432382b4820b011c01a90bb0101011e023830c8197386c06540d5892602ea067c2eb1ded011e0678047000a03540c590df1939035608280cf008e001406a824703ce0f540c5820d066a38fc7c183df081a1044112803b013e055c05e817b1efe0e820c5c2f1020b062c08280cf008e07540da4105800a09dc1ea8105006e033c023800501aa16b4881805908621f14758846b1acd0416067804703aa04140dac00501463272082c00504ee00140828d80835f169c1208f2d0a860f720b6c4b70461054e0148c1900c5041606783d5073a011a06ac00517e2040c08280d5019e011c123818b006e00142d0821b23620d6c5b280a301d2360c7ea8cda820b006c0028d8707aa03540c58413080a001455b815302da15542a98105073643ac55f8c6b187226e48828fd501d104160678047000a04120b6c0cf008e00141db8105820a312a0a9c0cf008e091c15180b6820b104c002824702d6487a06ac0050036361c0a9800501aa36040678047000a05b464e81051b0505b60f380a301d20f5420990f321f903560a9818b000a36040678047000a2adc0b680d5193905b62098005167e109415780a3094240a4275816c82a7054c00281731896006c3cd8005004e360c28c8b5482a7006c0028d87019e011c06a8005193a033c023824703de062c05e842523be12dc25d8401003e006c55b817b0a5e2f0c0b49029054e3ea40a986250cc6263a0c5c0cf0605041628c82b281ab0f540f3802914c9033e06a84151e92033c08240d581aa062c12380f91796033e01580cf15c606ba0d8c407054106be06a80cf048e03e408e41a7840e457a0d2c37305ed05d639c815902e904165fc80d5861a0cf408280d508260ca42a384050d4e06c2082c0cf034a035408280e9000a0f4400d8c6f082641f458d83290f8e30b42a38767034e0edc62e41a7800a0dcc15180fd18d614740d1410585e2006c0028d8700560f44209907d0652400c3df854708861e7c78c810481ab069c00280d51b01069e0d380a3036a00141e8801b198e06bc6f741b5819e069c051800500560f442098b1b2006112c66041a7834a001401583d1003631bc0d38c68836316843c54105828a10142d0821b1f5a041457041af95fe3da20d3c41304cd069606780050056006c0d2830f15c6331a0d2c0cf000a00ac1e8801b034a069c10481af1b960edc15185470f3645c20d7c20708260ca42a389de834f006c0d3879b0eb1069e15181a5800a0f4400d830f1eea37ba0c5c0cf061905f67c0826103f104e62ff8016820b3aac0098dc9036241b2067c005019e356206ac3d1030d033e06a80a5020a04340028047019e361206ac0d5023904a62d0828481ab011c06a80b101d203f41374123880e051474c86730c8614ac257842305323b8c094410d880a04e206ac04707a20bc48cc80050036035473e8cc681ab0f4406a4105821a029408285d5021a011c0be818b034a1d040588122834b062c0be810d008e00ac0d380b1150e06920d3c1fd020906963a08c908317062c0bec105008e328400d90d31b2504160b9810d008e05f41e8810501622c1464a418ba41e011a0bec047241e05ca086c04707a20bc47ba8172820b104c85940cfa3d60bc2023c2db008e0c32042c45d13ad011e0678105010a0434023818a8263101c14c82cb0a4e168c7208c30808f101c2d382450532))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c086844300360574134826d081e09120aec443154a0aec081815d07290a9e00a83d90536006c0d18045054e0a04124823b20161f8c1628fd10886118407b849b0dde005a153c1a3008a08ec14d8249050200541ec80350fc6402c7e88461088603dc1d6849709360fa437786db1e450a6e00a8dcd01ea44ac0f983c1052203ac0e08e850e623a4414d82a7061727a418b42a784ba005214dd0e919a10a460d881cd090a08da0f9c4570a6630c2076c7811c362ebc2c780ec8383022c20d829082cb0c3c15d41638f3e1b4415a415d885e402c0228186805700ac194401580360052098c479023503861e680e0802b005408e412389de275200ac069002a47a400a831f0246015c5ad81310a5e05740d18fd70162061a0aed01b08460572098cf690f3a1ea480d802b071a00f403b8277215a3f5c23081e107fa33440608eb90e06467c15d412380ae2d6c09881630246068a0b1c1030a5e108c25790891d8504c602b8b5b084600f47618e1b1c320594257852702c63b8c13b81a31f9e04c40e34165861a07720b1c05716b607ca0aec3c71ed21e743d490ad08c2106c18587a70e3e00ac01e8077071a057470d844b09d2409c70f8975157203ec286816502c6072408080c10b260a6c0e0870c82470a9c091819481f7409c70f8fbd01f62ae218fc31f23d2005218fc0151fae005418f833886530f4c183431f872a03d4058802b07a60c1c086430d9e4243a20bcc1790f41046e06081590235005608b801502390b163f18fd1175a402a076c41f02be146c2518b5720790056076801484f73f1c13b40ed811646648ce91cc802b0c3413d801500d2000c08681a50836011418f82bb0206112c19c91f3201607541ca84bb01da0b14397431f808a106c01885a7042e2a9418f8327a3e6075218fc0450836073c060815920ae3cc439781bf0e9e3f9c1014311847e3f740e740ef81821b5a076d02702ae3b1a00ac06904f6000c086840706fa0de4299801700060aec187808b06720dcc07680150dda020a076c1f7031203b200ac033011604fc25a8b651d060054077839502be25f213dc003056a0a0401881a3008a2bbc2a6839f0f3a169c70d87a91f96387c273827b047503ae0fb80ea861f082c19c430d815e03d214cc40705310b864f481bc819b153408e408d905617ec1c480cd0c72009c15d86b505c2169425c87210eb6200470d808c82a3000c0a84309800608da17bc20f05ed0c16175834c86071d947e642f7a1360aea179d0392221032e3db80ca85db08940ab82ec8463000c118421584162a4a065c421019505f610a817c826347c409841098a660422178ca7707e50b0e22582c285df3af415d42eda3b20fec1a942e99c3e09da172cefb022d03ae075831685c3083c03f42df80560f4c8e1416783aa097408b4129897604a2000c00102cd0666000819884eb000413a42db8002488216cc00114f90b4e0008e008593000454b42bf80022c2a15ec00117450aee0008d688573000463b42b5800231d2159c00117490abe0008b8e854f00045c642958002352a145c00117610a260008b8a850f00045a2428380022efa140c001188509fe0008c3a84fb00045d9427980022e9a138c001164d09be0008c2084db00046f34269800237f2133c0011a9109960008db284c300046ce425f800236d212dc0011b5d09660008b6084a300045af424d80022d8a124c00118e109160008df8848700045cf423f800237da11dc00118e508de0008c1e84630004606421f8002373a109c0011bb508160008d3083f300045bd41f18002377a0f6c0011bfd07a60008c2283cb00046fd41e3800236c20f0c0011a3d07760008d4483b7000467a41d9800234120ebc0011a0d07560008cdc83a7000458441d18002340a0e7c0011a0107360008bda838f000467b41bd800233aa0ddc0011bd106e60008de48363000460941a5800235fa0d1c00118cd06560008de2830f00046d2417580022e420b9c001183905860008be682a300045ff411d800235d208bc00117e504360008d10820700046c440f580023132074c0011b1d03760008b4281a300045a340c780023192023c00118b5010e0008ac2800b327c000c10d01a2011c00080a105e100060028c9d021a010c06e81bd000a105400081031ae5010e08b82f101d208ac023803301ba06f400284150086360428f923521fa336c3e287bd0f8e19147588e1b0ece359c7128373007609540d181df01ee031c03940e981d20b6a06ec0f5022e03a40de800500860b6c1158175034a037207ac11705e20f3c20a80f5008504360028341008503a60748117037a001420a8151020700bc1798d8081d3043402140dd9ace0e6c66d40d19cfa045a021c103008647b408b4083880e12d408e40438086045c0e79217065a011a021c0830086045c0b983cf008e000c0c340c787822c12041c1bb0105010e2578043084606c4178408381a2011c05480dc8087031c0a880830676011c0199103022e03e400284af01d2065429382db193a08ac0028413080e359c59d8373008644248af81590d0e336c08ec13f09c5045e0008302810705440008083000a316463180f9040a30b2084c45902c10346000825a818f031c02340018002006c00280d11b0904160018d0881a3011c08480d1000603a408e81050399042602382f10142) (ReplayFast.packedGroup 6 0x25408680e7154a00f4087c421064d03ee0be80ba81270564168809281e70a540f4825d03ad0186030827681872bbc7b487a31c5a39443ce8e190062112c75c8178812b023407380b1018602cc19c80950ace0692061c02101d2030c073c00b01e9030e210803d032613a406180e70162061c1288259071e1e241e680290f621c7c39b80f3022a03ea079c36d0379039e058826481873bec39887ad0185036609b8eab0901002e01080e900163a9c39087a923660692005c00b023902d66e681168017002c02281a4801702cc21080b500160364016810d022e034407381d500fa3f0439081571c36024411282f081cf00b47e140b581b201ec04580570169002e0058068809f0084169822b1c3e3612005c02101d2039c02780d9021a03cc2c88ea700161c840ea81a51c36387c176902681e700b4177404f809e0ce2073c0d90206043401080e91b9a045c070d0110349036601080d581d202340d280cf9fe61e22061c7890349005600a81f08173006c074401d8c16186c17a801c816f2b3410c85a108a602dc05c8f5520263ea40e282f2817308642d0845b0d3e030c0da81c315220a3a05bc2190b42100489782ad049502ce01080e8804b45bc1e28024811b06dc08b408585a61104136406d85020ad425382b8808f0a54220827680830a548b182668043006c0348047004201ec0368041016606dc00d808b022e023405b4021808206dc0368047004200b40818085040e083408b833903aa06942d38235007a0304252838f1e110216020804700da040c0db802103aa129403d808b016e021417180e6816702cc05c839513d2045a05cc1b7008102ce01081d4810b08448ff406d802a28f4023802100da0aec0ea8233072901b60108047002a373403d8041011644540a386b11c9602dc04282c9057e27a413c4047802a01040368047241a043c20182cb0846000c00d80b3033207bc05c82bb02ca1a2c06780ed1cf5033e289812f13ed02e606780468167010429784230006096c0b98029032a03841a483fb01661c52023c04100da14bc0878003008e0a0c0d181e7079a169c059871500522ae2059c6c9035101b608780b30082000c0108015017201b40ea8003072a030480f8aed0361033e0208493002902e6201853508ae051471d803881670104087802104fe08ec00189e9050501b60e7823f13d205ca010c021011601ec020806d000602da036c0210082006c03684230a5e12ec05980b904de09b401683cd1e9902e600a806d0846010429790ab08c2008489a80b902060bdc77687210f52462c15d8ec507c20a340d240b9808202cc08b406d803601a400a806d03820f641e082470042010489a85d50a72045c01e810305ee3bb426289870e521c8439280f70f1e386c7488e851dba055c06c834f03920b1c8b982bb22a608bc3b582870ed101b600d806900420bdc02085390bf602cc08b802d034a01fc391811b0729008600a80210872010408780030042108c29784bb008e068c05c82828043069400d8069002a010489a801b0116033c08780030a72005c01080d5057607bc0cc868b00da0f041ca868b026e106c08b802902ee265c4c681570daa25da036c0371b8238342298f150f2614f42a08a05143203cc1da8a088043000c20d823b008e0a0c251802903ce0f341a4817700da1c5c38a85a702ae089477e87a900420a3409182ba82371cbc5c487ab08360f3414684ef14b9043e02080b101e9033e00a8041226a040a020c04100f6033c087404180820432030c1330361010604580cf0176069408d801507b2018408f80450836048402091f303a504868f982be8083006c20d8045002a04946e0845b08a6110c0208403059638342118f550e7e14f42a082851e5a12841128120824b47cc0ec4121808a106c048872f1dfa048410b90a70575048610182e30242075208fc0450836046c03091f304fd046e07a804108720052030c0cf0082108c00a806103ba07846e68527095e09dc0b080b980520382030c11f023602e41218060823f010400a85a7053e2ed420182488237010421180151b9a065412482bd0486100c789843908a6116c0e7873f026103b63068124819f07f402040b98082108c1c8801480c300540308249039e09740b940618082108c00a83ff0a4e12bc22b914b1dc6018414c83b30596168c320816d0c490186141827f03460f348004041821a0e5408d804102be107c2c48f3b008a06c2020c10d002a37341ec803502360104075806103a2035c11f406180f6022c0c4814d01d602e442b801500c21f7422183ad0bf60fa4076880280c33f7c0e74041839a046c00a80411d4e1c9c71687291d42006c13483d9006a018415d820f0d160122030cea70e42386c0dc8e1f044a409c0ab82b304f200541ec806108b60c141f68b291d3e1504067406187b200d41d683ed0609010600d8041023e09b2020c11f0fba146c251815f083e0abc144802d1d4e162422684471f721c8400480410d121e045d78f1b0b2601820e6c01502bb3734081411b8536046c086810303960e5208dc29b00360054045811b05060584137823702e606c418d82bb063a407c0e6411b853600541538f130886057408d8277062e334480f81dc82370b1413a811b2016001c0228eff038d046e0dc811b03a10b160ca823f090a073a0aec0af002a)) (q (ReplayFast.packedGroup 6 0xce002811d008a040c019800115ae013c1c0809b176d013e03281c6808b000417e8ad680670004054800300562b5c0198103080a1acc27284a10e721c8470c86b31d960b8c10c8071076d010600080a900062a72019ca9d0e721c8439287271c321d9471682c28057001408e4021800202a419c401581420002002cf13000200d405480151ce60f642a3917501ea0ce4034820d0009005607a83d9000202a419c801b00d208340ae80350762151c001810d01021ca475085b707ca0f843908781018a0aec0d081570b4e3e1c12091fb002a00840ea818105d60e543fe91bb0a3613f42ac811108c201bc24d402182ae035a00ac001009605fc06b81d4800b01a440f80e8800300040024013834a006c0c9844101d1004625381ba8017042c3ea8e1900133f740ea40018002039c0048013002212bc29382bb0292390c08e4009802600440058247002a002490682308013005400980b3001600240108dcd03e6018417f81608043002c004820505fe087a00ac00b016608540044013834a002c00480451f2e02cc00982bb0012002c1058e328027002c00480b30022149c203814923fa380c343872f022e3a2c0d38f8c802300541ca400b801600ac00a81e28017000400584570056039c00a821301620c5c01080128017039c057802b0002039c203800b084200540198535062e08dc0208e8502ae00440fb40418056002c00a87310f5a1e240dc40338056039c0058001002a30c401984a1046e0744058831701d63c14195403381ce0004618802b080e005426f8a69029235b4015800b002a0c5c11b803303a100ae015804501ce00040058041009e04749068dcd03e6059c086404f80620f14228404181ce000400485471c6e0332019c0c101fa0cac019872f0e761d3c60582fb01dd00ce0ac83bd065500ae0c3802b01ce000413b8033043e37340f980608067039c010811e805701dc0c3402180121b4473f8eac8017008400582b90042097c00a802103da000401081bb005607c49068dcd03e603ca015c00900420f14018854d073e1e9c38f80af03d243a40588294802b0054000c00102050056004801501ce01ac010802b0066010414a8591009e2d940578207020a019c343853301050106073802b0066440c01080e90576039c01580fb00120dcc020402b822e00ac035810c809f0e3420f84e901d62bdc668402b80560056035808b0122005402b80ba802b024403580e709d200240498015040a09841159201130a1cd40ed8eb1096a037c027409181ce13a4048822d012737340f98290812300a4073806b09d2024418383c122560472048c20503e60c2c66840778162039a035c4e901ce002401085ad016204e2033c00922be032c3fa404f831a0aea020c20b00123ca4065876c807b0fec2ce859f0b824602012d0110329007615b82a5022631e2004c01d0016008407a80e900d20694004810d004a02bc8088116804b00240868021001603d40008103034a01141c7852706aa0aec07480770672389439787310e9e009409f81d5033a0304077811705c6373410d85a1040604740df80310e0d009625782cc8013008400580f50002040c07480b1015a483419c8009022d0076000800b004203d40748069072a040c00e80b1015a0ce408b89e903aa44d4004401d8002040c1ca802101d2002c07a810d003a0ce4900872f0e9e04347ee81d5027e12d4166401d8002040c06e800b06ba03d2004c02905be45246b9400181ce00040588008802702bc11b4009800202bc08b80250165000619c801d0b5a000400482bb0166043403380130729007600482bb00020ce400e87f51c36013c70d80b30456036c174401d816600848b1804100ce004c1344001800201a4001801d007a045a00ec0b3003a08ac035809303a901ae00e84090006022c10d80e501b20e540598e250e5e108403b84a304d6047200ec001000602cc2108077011605441328095007a10240f184a305c204dc03580910e5e086c072826b04c100060018009057602cc210808b0b5a164434580b702a2025401e81e3000204dc0768e1b24120072076c1e30d161fd43ea917904c22d24072401d849a1eec0598421098601dc70d8feb01220e344398225003a03b413040b7800602cc8b187f51c360b92000c1bd00022bdc1c78186801300240598339045602dc552811b19a2004c4c2831682372a9400480b3067208ac08d81d9012a2614134411b82862a9419c84090442144c04a811b04ea02cc21080770612084c77d826b0e5d046e059822b130a075205bcaa50012004c0c980b3067203ac812872f1dfa1d3c0048013032603ac13a802101163c040ec81d1057e072c599916b03b60f6405b8f1280130ce40048aa503aa02cc1158093812a26141ca400980122a940ea40098166164419c822b08420434049800923e5045680882c8821f450408e40fb815e0ce2009c0690166004c04a802581c20432009c09501ce02cc08784c3011600940a7821b08123aa453d801301f5009604a810d01ce1684059810f0576086c54d80210116045c057833901a206941158373008a380c39a8eb1004a04741978347035a439417a8567040608040e19165149a291c1808252821f039c55281150236043c02281c7094a056478087530e6640940c3811f815e06c2087caa5021d046e04a810c822b) (ReplayFast.packedGroup 6 0x24e7b080008123004405e408b9c1e0002044c09f0001021604c800080a7014c000405180a20002041c4270001020600885fe80ff0904000407d8022088a03bc01103d501d600881ee80e7004419c407181460002037c0970001011e7be8000803f1d7c000401d8002081c1ee401387ba0002008c00101560434008801d03a9004600980b90002007c0548117004e01f43908e1900223f740fe83948023007c03d80110002007c05489ab022d004e000801f0baa01ec253801280230004008804680db3e1c000401f803e03d2008c001002201ba00ec001003e02ac000807300e214cc25a82470f7602a408b807f0d4601d408e8457003a01dc140806d01fa109c8d58029211e08ec39f80c90346118401f83cd082e30241464077800201cc054811700ee000403884b500ea067c08e407f80e212d403f811d00eb01cc03a828104f6099a03fc45707fe3f6a03ac00100e602a408b807523b647a41364075800202a408b81a301fa000403980a9022e25d40b1871680e701c425a813c8027004c03740718002007c03f807100e646ac0408075000202a408b83cd034902060388073003601a203ac0f505ee0004054811700ea3bb439087a9072a040c0d29137007e105c1dd858f03f501ce00f80730002004c0234077808e01bc253807680ff00042fe85fb003e02ac039c073000201b403f84a7008d01fe00080a9022e0a5403bc9ab037501ce00080ab00dd01c6055800080df0214000406b8766121c706406785460002032c3f10001018603a838d1dda06441e987751c7e1c84392854f0a922b441a18227083a3a4422487fb0c0e04043c1404f8d360c8c1998f58808b00040518045014e045c05581a500970ce407a902d01d101261d28324808b028c00d80ab02f614bc5e18719104e2a8c00c805307ba0b9c11183190642417c88f4041945e0a8201ac45702de0eaa018c00501e900ae184802b046d00862128000803f02940004005803603a400080a1003e028c010800502c1008600080a30002029401480e10061007e00084090042029401b82bb0442028c05081b30c8a006c08b801f076608742cf859d005200cc5508f54806705d4126914904f9007e08b810d003e006c13e81d703ca0a2c004816b03d9007e0cc81d51542007c1fa8425013a0b040198453075a00a407e83c100c61c5c3a78fdd201e06e200fc199008200cc309801f088600d2020c61708a600d61d680fd0782018c38b874f1fba40440b481b8803f007c07e836b018206e41e681528067404c08a8174803f109400f402180420aec00080a1014a052408e81ef03322bc4096403183c2452413b402188120004051810300420432015c0a90001000e08b8001014200d408b8005057600c40158001084a12ec0c08ee70096115405487d100060bac919823d04722d0409a8ad70fae044421f811d23c2062c1ec81f505ba17fc3f0402b81ea001415d8117006200cc0818003088600aa019c0011b9a00ca018c041020603d408b80011b9a00c2020c0f5005a01f439287270eca38b40ea81170006110c0224035822e000401a80a101e900d608b80030002006c56b811d1b9a110c054803504b600b475387250e4e1d94716810b03c646ac02281bc806b045c000801b15ae04740018dcd088600b475387250e4e1d947168041006a091402281d8806b045c000801b15ae04746e68035020501167e6905b032e035a01ac20d022e006c0008ad7023a37341ec82db006a109c0018ea70e523ac43908e190e4a1d943938e2d00820114750802d08a6116c221804b00921a1c0278fcd01a60afc05f873f0d9202243b0404f822e000400d8ad7023a0f6401a80030886012c07b8eb723c23e940ef84a104ae46a429686c906d23c9a022c02d00022b5c08e80350006110c025831104ea042c85a81d104d23f341068eb68083010408b80030002006c56b811d0886373475387271c5a040c08583948083045c8a78000806704741cd8ad68063000c22180050576047456b802f87860e8a00ac3a30239001608b8005000202a419c80030886005407a820908ae04740878ad0800b000c221800101520be40c980d101ba0ce408183730142055407a820901020fe439483951d621094018803507b2114c002899f04463dec1974005884a012c054802f00e60d5c00282d6805f10940ef82d5049e00bc1c54031800202a419c80f50412040c08e9141135900be11280048043000401080a10065008608e844b004203d4015d1470729008608e8021005600bc0184033822e1a5408e403181f2129c034402f884a04a2015c0e9023a006c0008ad70055002e00581d0804300840ea402b8d2a045a010c11d0042045c00080a10186045c00184430062129439c8821216a1c940cb8302804304741e9877e8013146c0ad4005830a027a001c0150042002400080a9000605540108009002a00040548003029612d4002811d1daa2b5a004c021000a0004015802f023a2b5c39c87211c3201040a08001054600241ca402f800a04740818001015200ac010801500062b5c08687390e4e38b459980010152000c0a685a1043203c41ca402b802a03d2010c01501ea008401982bb041200ac01780010152000c03f87211c322b5c0278103008a0432027c10d052e3eac2c28f74808b101415183951fba075425a86a709c9))) (q (q (ReplayFast.packedGroup 5 0x38d4025800f007601440298e6f0ade0ec431083c108de2aa402e404b9d4e1c8470c801b0106022c04d8157214a076405d81c68073006c055402f81aa0432012c07b0096069200ac04d0981001e0008003004a0792000c01500020114054806107fe00e4000c001000e00bc00a8267050202ec13b4001800e0184299845707fe00bc00a8071006e44ac1d98c3122060f042a3800119a200a4060805904ee005c18b80a901860e3c01f84a900fe169c2b18f09008e021c36a91f880c300540554007805e01840398193002a047402b803722060aec0f380a701fa001a000c001095e0424774406781fa082c058800680c3005404a4035841a1dd2017c015012a02d408e40158a66005401a802f011900d600a827100060054017c00501ea006c0ba80cf04f900ae1b3809c802b0054017800501ea00cc0158035057500be22b82fc8057005435984e1088647e408e8005005e03d200ac00501ea00cc00a84b500ce135c26a802b023a1ce43908e1900c2465c08691db02e1018600280f5057600cc0158035823a0464033801b00e60824074828700c20e52015c01509ae01cc00280f5006612c40158055006a431c0f383c1040e3e0c01ec03f034900ce04680030219005600a8005011a00b60018262802b00ac02a803d1daa115c2218073000a03d4016820704120aec8dc8547002900b600280f51daa115c221811d07a62b42015d0e10056064c00280c48057032c2a3803300e6001415d80c9008a00ac11d82090322084c29a802c81930324019c0330a6a0432065c6a7080a2b72019c00501ea00cc016c00500361a9c20291f908ae137418989c1005a12cc258814b011a004406e9012806701cc15d8209000a032c2a380cd006604740c8808c819b01cc15d820908863d4408e40cb80360b3c13981f905b20a2c59180610119018e05880628193019c18b40c580ae000a003c02906e6095c3b787710e763a44031805b0782001c6e0844313c501de155829d055201548c8807712dd024602b80030501015e02b809080ef015c03b407580ae01d2030c06100e5030e058858a806b100401a403d87de00f201cc083007102fe058900e817b02c471040418106010205dd13900e5016602c80728173020c2fa40478106011a015c045005502de03f83148167008414940b183ce01ca057c0130632028a056c6650df5029e05380688157025408e40339d2a1a9c8e04011802200ca025c0110095000615880008153004409c40a780220592052c1af0001028e7c58000802f004400b40a1a4c6000204fc107000102767ec800081373dfc00040999546000204bc18300010256000801101f1) (ReplayFast.packedGroup 4 0x19407f80148013003c001801100120e52008c00f000600a40c9805700e60dcc15d8217014a004407e80b1003e003c001819300ed007e007807306e60aec00f86a50042000c0c98057000a02ac201802307f63ba480b83b28047008400780030326015c00280ab080601cc1b982bb042e144c14284b7009d007e00780030326015c002807306e60aec10b80ab014a0204296836900ea08a4010803708061bf4380866300d6199c2ac8ee90c46150421581ff0a0a021400f802b01c6008a013c0fd1d461c94748802700e6079c01e805a8057003c0cd906e801f04340078031003b011404a8017015201540418071008608ec063808d005201fc0d183cd082e02f438a85390f5241ac14685a70ac6118405c86cb0d861b6400e849d0092126200ec1ab013d003e000810d005e006c0078245032a02ec046400f821a00bc04680450036003c13480bb0371003e04680450036005c29c836900aa020c03d800f0cae199c36c80470a8638d4025805100a601bc2b7802b003a188423789e112fe0c8403e400f86d2011400d801700720154046804d1d4e1c9474880270a723acc37d804b0cb21b2c00780190076014c82f818f078202c402f404d9d4e1c9c71680450036005c34386e50daa44c42218047011a3a9c3928e91004e011400d80170a72)) (q (ReplayFast.packedGroup 3 0x1cc0058027006a099a000c0330002001407a80010017006c01240018156000400480a900fe00cc041807300ea079c00580130032024c05089888017002403981e7040e095c3b78f770039000601980a9002e01cc02b840300ea079c0328001072a002c00740018002100c0328083016e144c07f8127087a023c260400f8012021c4c4400b8dea1b840238543014602bc0958a2f14e90026000800f032601cc00183730576015c0028aa501560044004823f0622073c07e875106d63a442218dc10782018a004c001001e000c0c98057000a004400b80ab080601cc1b982bb154a085c004800b08860ecc0408083016e) (q (ReplayFast.packedGroup 2 0x2c40608079005201cc1c7803f017a1c5c38e874f001a3ac476681bf02760952009c011154a003c00181d7017e071a008c001000a02ac10b8513080602cc010809900fe004c05b806500da00640e181c500820c8c25b8089012e189428085050159003e00080450219002e000804500f600b40048001008a) (ReplayFast.packedGroup 1 0x804500160244007800300e6001405580070576019c0028068800f00440078007001e000c0148013042e0694004800f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30955 : (runProg 6 (evenMask 217) (s30955,get4 s30955 0) p30955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h14 h18 h38 h52 h56 h72 h74 h82 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5378 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1937 101),Z6824,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2915 57),(R Z7815 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z4212,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5958,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2259 108),Z7065,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z579 10),(R Z4539 u56 56),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1505,Z6250,Z1505,Z1505⟩,⟨Z2412,(R Z7371 u104 104),Z2412,Z2412⟩,(R u128 Z3316 128)⟩,⟨⟨Z765,(R Z5066 u14 14),Z765,Z765⟩,⟨(R u128 Z1645 128),Z6546,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u52 Z2661 52),(R (R (R Z7533 u18 18) u82 82) u99 99),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1141,(R Z5439 u56 56),Z1141,Z1141⟩,⟨(R u37 Z1974 37),(R Z6860 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u72 Z380 72),Z4292,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1380 91),Z6022,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R (R Z7089 u18 18) u82 82),Z2276,Z2276⟩,(R u128 Z3195 128)⟩,⟨⟨Z644,Z4604,Z644,Z644⟩,⟨Z1534,(R Z6316 u99 99),Z1534,Z1534⟩,⟨(R (R Z2458 u44 44) u64 64),Z7428,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3372⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z5092 u14 14),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1736,(R Z6607 u104 104),Z1736,Z1736⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7649,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4084,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1190 85),(R Z5499 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2112,(R Z6937 u99 99),Z2112,Z2112⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4364,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u27 Z1399 27),(R Z6070 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,(R Z7139 u99 99),Z2325,Z2325⟩,(R Z3236 u64 64)⟩,⟨⟨Z707,Z4672,Z707,Z707⟩,⟨(R u27 Z1554 27),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2523 121),(R Z7458 u99 99),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3420⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z5154 u14 14),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1818,Z6725,Z1818,Z1818⟩,⟨Z2781,Z7692,Z2781,Z2781⟩,Z3691⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4148 u14 14),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u72 Z1237 72),Z5774,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2170,Z6989,Z2170,Z2170⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u27 Z531 27),Z4448,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1446,Z6125,Z1446,Z1446⟩,⟨Z2378,(R (R Z7315 u18 18) u82 82),Z2378,Z2378⟩,(R u128 Z3299 128)⟩,⟨⟨Z734,Z4732,Z734,Z734⟩,⟨(R u91 Z1592 91),(R Z6463 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7509 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3471⟩,⟨⟨Z995,Z5214,Z995,Z995⟩,⟨(R u37 Z1880 37),Z6777,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2831 u56 56),Z7754,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3833,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1109,Z5395,Z1109,Z1109⟩,⟨(R u101 Z1941 101),(R Z6831 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z298 u69 69),Z4232,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R Z5974 u18 18) u82 82),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u108 Z2264 108),Z7072,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3166⟩,⟨⟨(R u108 Z600 108),Z4552,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1513,(R Z6262 u104 104),Z1513,Z1513⟩,⟨Z2428,(R (R Z7399 u18 18) u82 82),Z2428,Z2428⟩,Z3322⟩,⟨⟨Z772,(R Z5077 u14 14),Z772,Z772⟩,⟨(R u128 Z1652 128),Z6562,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R (R Z7540 u18 18) u82 82) u104 104),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3596⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3880,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1157,Z5459,Z1157,Z1157⟩,⟨(R (R Z2009 u99 99) u104 104),Z6881,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 Z385 72),Z4308,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z1384 91),Z6040,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z7108,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u128 Z3199 128)⟩,⟨⟨Z656,Z4620,Z656,Z656⟩,⟨Z1539,Z6325,Z1539,Z1539⟩,⟨(R u128 Z2464 128),Z7434,(R u128 Z2464 128),(R u128 Z2464 128)⟩,Z3378⟩,⟨⟨Z807,(R Z5107 u14 14),Z807,Z807⟩,⟨Z1755,(R Z6617 u104 104),Z1755,Z1755⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7655 u99 99),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1202,(R Z5613 u56 56),Z1202,Z1202⟩,⟨(R u10 Z2126 10),(R (R Z6949 u18 18) u82 82),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z450 65),Z4384,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),Z6084,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2350 u38 38),(R Z7146 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u128 Z3245 128)⟩,⟨⟨Z717,Z4688,Z717,Z717⟩,⟨(R u27 Z1564 27),(R (R Z6377 u18 18) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2544 52),(R Z7465 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3437⟩,⟨⟨(R u27 Z941 27),(R Z5177 u14 14),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u52 Z1824 52),Z6732,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2800,(R Z7702 u99 99),Z2800,Z2800⟩,Z3706⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4164 u14 14),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u72 Z1243 72),Z5780,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2194 u44 44),(R Z7003 u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3105⟩,⟨⟨(R u91 Z548 91),Z4464,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1476,(R Z6137 u104 104),Z1476,Z1476⟩,⟨Z2382,(R Z7334 u99 99),Z2382,Z2382⟩,(R u128 Z3303 128)⟩,⟨⟨Z742,Z4924,Z742,Z742⟩,⟨Z1606,Z6476,Z1606,Z1606⟩,⟨(R u52 Z2604 52),(R (R (R Z7514 u18 18) u82 82) u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3483⟩,⟨⟨(R u52 Z1009 52),Z5221,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1889 101),Z6790,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2850,(R (R Z7774 u99 99) u104 104),Z2850,Z2850⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1123 85),(R Z5404 u56 56),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1960 37),Z6846,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z323 u8 8),Z4252,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1358 u74 74) u82 82),Z5986,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u108 Z2268 108),Z7077,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u108 Z611 108),Z4568,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1524 u14 14),Z6282,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2432,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2432,Z2432⟩,Z3339⟩,⟨⟨Z776,(R Z5083 u14 14),Z776,Z776⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6572 u99 99) u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z7552 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3885,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1174 u21 21),(R Z5469 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6898,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u72 Z393 72),Z4328,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u91 Z1389 91),(R (R Z6047 u18 18) u82 82),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),Z7115,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3203⟩,⟨⟨(R Z668 u69 69),(R Z4636 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1545,(R (R Z6356 u18 18) u82 82),Z1545,Z1545⟩,⟨(R u128 Z2471 128),(R Z7445 u104 104),(R u128 Z2471 128),(R u128 Z2471 128)⟩,Z3385⟩,⟨⟨(R u72 Z812 72),(R Z5127 u14 14),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1762,(R Z6622 u104 104),Z1762,Z1762⟩,⟨Z2762,(R Z7662 u104 104),Z2762,Z2762⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4112,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5711,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2144 108),(R (R Z6954 u18 18) u82 82),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R u10 Z480 10) u14 14),(R Z4408 u56 56),(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,⟨(R u91 Z1423 91),Z6106,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z7293 u18 18) u82 82),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3263⟩,⟨⟨Z721,Z4700,Z721,Z721⟩,⟨(R u27 Z1571 27),(R (R Z6390 u18 18) u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2558,Z7481,Z2558,Z2558⟩,Z3445⟩,⟨⟨(R u91 Z970 91),(R Z5184 u14 14),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1831,(R Z6740 u104 104),Z1831,Z1831⟩,⟨Z2804,(R Z7735 u99 99),Z2804,Z2804⟩,Z3719⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4180 u14 14),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1249,(R Z5853 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2250 108),(R Z7010 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z557 91),Z4488,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1487 85),Z6149,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2390,(R Z7345 u104 104),Z2390,Z2390⟩,(R u128 Z3308 128)⟩,⟨⟨Z752,Z4960,Z752,Z752⟩,⟨Z1617,Z6509,Z1617,Z1617⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z7520 u18 18) u82 82),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3547⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5300,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u101 Z1894 101),(R (R (R Z6797 u18 18) u82 82) u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2856,(R Z7788 u99 99),Z2856,Z2856⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1130 85),Z5410,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1970 37),(R Z6853 u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u72 Z332 72),Z4276,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1372 27),Z6005,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2272 108),(R (R Z7084 u18 18) u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u128 Z3187 128)⟩,⟨⟨(R Z639 u14 14),Z4584,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1528,(R (R Z6295 u18 18) u82 82),Z1528,Z1528⟩,⟨Z2437,(R (R Z7409 u18 18) u82 82),Z2437,Z2437⟩,Z3353⟩,⟨⟨Z787,(R Z5087 u14 14),Z787,Z787⟩,⟨Z1726,(R Z6590 u99 99),Z1726,Z1726⟩,⟨(R Z2722 u21 21),(R (R Z7564 u18 18) u82 82),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4060,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u85 Z1186 85),Z5488,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2086,(R Z6923 u99 99),Z2086,Z2086⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z4348,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨(R u91 Z1393 91),Z6060,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2316 101),Z7126,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3231⟩,⟨⟨Z700,Z4656,Z700,Z700⟩,⟨Z1549,(R (R Z6364 u18 18) u82 82),Z1549,Z1549⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7451,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3412⟩,⟨⟨(R u72 Z820 72),(R (R Z5144 u14 14) u56 56),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1787,Z6678,Z1787,Z1787⟩,⟨(R (R Z2777 u38 38) u56 56),Z7679,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3663⟩⟩,⟨⟨⟨Z161,(R Z4124 u14 14),Z161,Z161⟩,⟨(R u72 Z1230 72),Z5768,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2155 108),(R Z6973 u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z518 27),Z4424,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),(R (R Z6113 u18 18) u82 82),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,(R (R Z7310 u18 18) u82 82),Z2374,Z2374⟩,(R u128 Z3295 128)⟩,⟨⟨Z726,(R Z4716 u56 56),Z726,Z726⟩,⟨(R u91 Z1585 91),(R (R Z6396 u18 18) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2589 u82 82) u116 116),(R (R (R Z7503 u18 18) u82 82) u99 99),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3462⟩,⟨⟨(R u91 Z980 91),(R Z5192 u14 14),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1859 108),(R Z6770 u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2824,(R Z7742 u104 104),Z2824,Z2824⟩,Z3746⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4192,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5859 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2255 108),Z7028,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z566 10),Z4524,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1500,(R (R Z6238 u18 18) u82 82),Z1500,Z1500⟩,⟨Z2398,(R Z7364 u99 99),Z2398,Z2398⟩,(R u128 Z3312 128)⟩,⟨⟨Z757,(R Z5060 u14 14),Z757,Z757⟩,⟨(R Z1630 u64 64),(R Z6536 u99 99),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u52 Z2651 52),(R (R Z7526 u18 18) u82 82),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3569⟩,⟨⟨(R u85 Z1070 85),Z5341,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1899 101),(R (R Z6803 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2889,(R Z7805 u104 104),Z2889,Z2889⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5379,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1938 101),Z6826,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4216,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5966,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2260 108),(R (R Z7068 u18 18) u82 82),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z590 u44 44),(R Z4540 u56 56),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1507,Z6252,Z1507,Z1507⟩,⟨Z2418,(R Z7372 u104 104),Z2418,Z2418⟩,Z3317⟩,⟨⟨Z768,(R Z5067 u14 14),Z768,Z768⟩,⟨Z1646,Z6550,Z1646,Z1646⟩,⟨(R u52 Z2662 52),(R (R (R Z7534 u18 18) u82 82) u99 99),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3579⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1147 u82 82),Z5449,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1998 101),(R Z6861 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u72 Z381 72),Z4296,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u91 Z1381 91),Z6030,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),(R (R Z7090 u18 18) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u128 Z3196 128)⟩,⟨⟨Z647,(R Z4608 u56 56),Z647,Z647⟩,⟨Z1536,(R Z6318 u104 104),Z1536,Z1536⟩,⟨(R (R Z2460 u44 44) u64 64),Z7429,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3373⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z5095 u14 14),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R Z1737 u38 38),(R Z6608 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2738 101),Z7650,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,Z5500,Z1194,Z1194⟩,⟨Z2117,(R Z6938 u104 104),Z2117,Z2117⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4368,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u27 Z1400 27),(R Z6072 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R Z7140 u99 99),Z2329,Z2329⟩,(R u128 Z3239 128)⟩,⟨⟨Z711,Z4676,Z711,Z711⟩,⟨(R u27 Z1558 27),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),(R Z7459 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3432⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5163 u14 14),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1819,Z6726,Z1819,Z1819⟩,⟨Z2790,(R (R Z7697 u99 99) u104 104),Z2790,Z2790⟩,Z3692⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4152 u14 14),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1238,(R Z5775 u56 56),Z1238,Z1238⟩,⟨Z2181,(R Z6992 u99 99),Z2181,Z2181⟩,(R u128 (R u108 Z3090 108) 128)⟩,⟨⟨(R u91 Z541 91),Z4452,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1447,Z6130,Z1447,Z1447⟩,⟨Z2379,(R (R Z7317 u18 18) u82 82),Z2379,Z2379⟩,(R u128 Z3300 128)⟩,⟨⟨Z735,(R Z4904 u14 14),Z735,Z735⟩,⟨(R u91 Z1596 91),(R Z6464 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,(R (R Z7510 u18 18) u82 82),Z2594,Z2594⟩,Z3472⟩,⟨⟨(R u52 Z999 52),Z5215,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1881 37),(R (R Z6779 u18 18) u82 82),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2837,(R (R Z7770 u99 99) u104 104),Z2837,Z2837⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1110,Z5398,Z1110,Z1110⟩,⟨(R Z1957 u104 104),(R Z6839 u99 99),(R Z1957 u104 104),(R Z1957 u104 104)⟩,(R u121 Z2931 121)⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨(R Z1355 u82 82),(R (R Z5975 u18 18) u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2265 108),(R Z7073 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3178⟩,⟨⟨Z608,Z4556,Z608,Z608⟩,⟨Z1515,(R Z6264 u104 104),Z1515,Z1515⟩,⟨Z2429,(R (R Z7400 u18 18) u82 82),Z2429,Z2429⟩,Z3326⟩,⟨⟨Z773,(R Z5078 u14 14),Z773,Z773⟩,⟨Z1653,(R (R Z6569 u99 99) u104 104),Z1653,Z1653⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R (R Z7541 u18 18) u82 82) u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R Z5460 u56 56),Z1158,Z1158⟩,⟨Z2016,(R (R Z6887 u18 18) u82 82),Z2016,Z2016⟩,(R u57 Z2949 57)⟩,⟨⟨(R u72 Z387 72),Z4312,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u91 Z1385 91),Z6042,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2294 37),(R Z7109 u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 Z3200 128)⟩,⟨⟨Z660,Z4624,Z660,Z660⟩,⟨Z1540,Z6338,Z1540,Z1540⟩,⟨Z2465,(R Z7435 u99 99),Z2465,Z2465⟩,Z3380⟩,⟨⟨(R u72 Z808 72),(R Z5115 u14 14),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1759,(R Z6618 u104 104),Z1759,Z1759⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7657 u99 99),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1206,(R Z5639 u56 56),Z1206,Z1206⟩,⟨(R u10 Z2135 10),(R (R (R Z6950 u18 18) u82 82) u99 99),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z455 u74 74),Z4388,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1404 27),Z6090,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z7147 u104 104),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z718 u74 74),Z4692,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1565 27),(R (R Z6378 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2552 52),(R Z7466 u104 104),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3439⟩,⟨⟨(R u27 Z954 27),(R Z5178 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1825,(R (R Z6734 u18 18) u82 82),Z1825,Z1825⟩,⟨Z2801,(R Z7703 u99 99),Z2801,Z2801⟩,Z3707⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4168 u14 14),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u72 Z1244 72),(R Z5783 u56 56),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2197 108),(R Z7004 u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),Z4472,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1481 85),(R Z6138 u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2387,(R Z7335 u104 104),Z2387,Z2387⟩,(R u128 Z3304 128)⟩,⟨⟨Z744,Z4925,Z744,Z744⟩,⟨Z1608,Z6494,Z1608,Z1608⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z7516 u18 18) u82 82),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3539⟩,⟨⟨(R Z1036 u82 82),(R Z5243 u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1890 101),(R (R Z6794 u18 18) u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2853,(R Z7782 u99 99),Z2853,Z2853⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1124 85),Z5405,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1961 37),(R (R Z6848 u99 99) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z324 u8 8),Z4256,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1363 27),Z5990,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2269 108),Z7079,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z612 u74 74),Z4572,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1525 u14 14),Z6284,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2433,(R (R Z7405 u18 18) u82 82),Z2433,Z2433⟩,Z3341⟩,⟨⟨Z777,(R (R Z5084 u14 14) u56 56),Z777,Z777⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6578 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2706 37),(R (R Z7554 u18 18) u82 82),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1177 85),Z5481,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6899,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u72 Z396 72),Z4332,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u91 Z1390 91),(R (R Z6048 u18 18) u82 82),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),Z7116,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3204⟩,⟨⟨(R Z669 u69 69),Z4640,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1546,(R (R Z6357 u18 18) u82 82),Z1546,Z1546⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7447,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3386⟩,⟨⟨(R u72 Z814 72),(R (R Z5134 u14 14) u56 56),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1763,(R Z6624 u104 104),Z1763,Z1763⟩,⟨Z2771,(R Z7664 u104 104),Z2771,Z2771⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5713 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2145 108),(R (R Z6956 u18 18) u82 82),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z4412,(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,⟨(R u91 Z1424 91),Z6108,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,(R Z7298 u99 99),Z2361,Z2361⟩,(R u128 Z3291 128)⟩,⟨⟨(R Z722 u74 74),Z4704,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1572 27),(R (R Z6392 u18 18) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2573,Z7486,Z2573,Z2573⟩,Z3446⟩,⟨⟨(R u91 Z971 91),(R (R Z5188 u14 14) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u52 Z1834 52),Z6745,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2805,(R Z7736 u99 99),Z2805,Z2805⟩,Z3722⟩⟩,⟨⟨⟨Z191,(R Z4183 u14 14),Z191,Z191⟩,⟨Z1254,Z5854,Z1254,Z1254⟩,⟨(R u108 Z2251 108),(R Z7011 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z558 91),Z4496,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1489,Z6158,Z1489,Z1489⟩,⟨Z2392,(R Z7353 u99 99),Z2392,Z2392⟩,(R u128 Z3309 128)⟩,⟨⟨Z753,(R Z4962 u56 56),Z753,Z753⟩,⟨Z1620,Z6522,Z1620,Z1620⟩,⟨(R Z2646 u99 99),(R (R (R Z7522 u18 18) u82 82) u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3550⟩,⟨⟨(R Z1040 u116 116),(R Z5308 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1895 101),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2857,(R Z7789 u99 99),Z2857,Z2857⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1131 85),(R Z5412 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1971 37),(R Z6854 u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u72 Z334 72),Z4280,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1377 27),Z6006,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2273 108),(R (R Z7085 u18 18) u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z640 u14 14),Z4588,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1529,Z6310,Z1529,Z1529⟩,⟨Z2439,Z7424,Z2439,Z2439⟩,Z3355⟩,⟨⟨Z796,(R Z5089 u14 14),Z796,Z796⟩,⟨(R Z1733 u38 38),(R Z6592 u99 99),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u101 Z2729 101),(R Z7643 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z4068,Z88,Z88⟩,⟨(R u85 Z1187 85),(R Z5490 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2093 121),(R Z6924 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z4352,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R u27 Z1395 27),Z6062,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),(R Z7128 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3232 u64 64)⟩,⟨⟨Z701,(R Z4660 u56 56),Z701,Z701⟩,⟨Z1550,(R (R (R Z6365 u18 18) u82 82) u99 99),Z1550,Z1550⟩,⟨(R u57 Z2493 57),(R (R Z7453 u99 99) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3413⟩,⟨⟨(R u72 Z823 72),(R Z5146 u14 14),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1788,(R (R Z6717 u18 18) u82 82),Z1788,Z1788⟩,⟨(R Z2778 u38 38),Z7680,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4128 u14 14),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u72 Z1233 72),Z5769,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2157 108),(R Z6974 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z520 27),Z4428,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1428 91),(R (R Z6114 u18 18) u82 82),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2375,(R (R (R Z7311 u18 18) u82 82) u99 99),Z2375,Z2375⟩,(R u128 Z3296 128)⟩,⟨⟨Z728,(R Z4720 u56 56),Z728,Z728⟩,⟨(R u91 Z1586 91),Z6452,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2590 u82 82) u116 116),(R (R (R Z7504 u18 18) u82 82) u104 104),(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,Z3463⟩,⟨⟨(R u91 Z982 91),Z5202,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z6771 u104 104),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z2827 u56 56),(R Z7743 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3747⟩⟩,⟨⟨⟨Z247,Z4196,Z247,Z247⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5863 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2256 108),(R (R Z7054 u18 18) u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z567 10),Z4528,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1501,(R (R Z6240 u18 18) u82 82),Z1501,Z1501⟩,⟨Z2401,(R Z7365 u99 99),Z2401,Z2401⟩,(R u128 Z3313 128)⟩,⟨⟨Z759,(R Z5061 u14 14),Z759,Z759⟩,⟨(R Z1631 u64 64),(R Z6538 u104 104),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u52 Z2655 52),(R (R Z7528 u18 18) u82 82),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3572⟩,⟨⟨(R u85 Z1073 85),(R Z5369 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1901 101),(R (R Z6804 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u128 Z2894 128),(R Z7806 u104 104),(R u128 Z2894 128),(R u128 Z2894 128)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3824,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5380,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1939 101),Z6827,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u72 Z285 72),Z4224,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1307,Z5968,Z1307,Z1307⟩,⟨(R u108 Z2261 108),Z7070,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3155⟩,⟨⟨Z596,Z4544,Z596,Z596⟩,⟨Z1509,Z6254,Z1509,Z1509⟩,⟨Z2424,(R Z7374 u104 104),Z2424,Z2424⟩,Z3319⟩,⟨⟨Z770,(R Z5071 u14 14),Z770,Z770⟩,⟨(R u128 Z1648 128),Z6552,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u52 Z2663 52),(R (R (R Z7536 u18 18) u82 82) u99 99),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1148,Z5454,Z1148,Z1148⟩,⟨(R u101 Z1999 101),Z6871,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u72 Z382 72),(R Z4300 u56 56),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u91 Z1382 91),Z6032,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R (R Z7092 u18 18) u82 82),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3197 128)⟩,⟨⟨Z650,Z4612,Z650,Z650⟩,⟨Z1537,(R Z6319 u104 104),Z1537,Z1537⟩,⟨(R (R Z2461 u44 44) u64 64),Z7431,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3375⟩,⟨⟨(R u72 Z805 72),(R Z5096 u14 14),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1752,(R Z6610 u104 104),Z1752,Z1752⟩,⟨(R u101 Z2740 101),(R (R Z7652 u99 99) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4092,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1199,(R Z5547 u56 56),Z1199,Z1199⟩,⟨Z2122,(R (R Z6947 u18 18) u82 82),Z2122,Z2122⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z417 1),Z4372,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1401 27),Z6078,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,(R Z7142 u99 99),Z2332,Z2332⟩,(R u128 Z3240 128)⟩,⟨⟨Z712,(R Z4680 u56 56),Z712,Z712⟩,⟨(R u27 Z1559 27),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,(R Z7462 u104 104),Z2537,Z2537⟩,Z3434⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5165 u14 14),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u52 Z1821 52),Z6728,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2792,(R Z7699 u99 99),Z2792,Z2792⟩,Z3694⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4156 u14 14),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u72 Z1239 72),Z5776,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2188,(R Z6993 u104 104),Z2188,Z2188⟩,(R u128 Z3091 128)⟩,⟨⟨(R u91 Z544 91),(R Z4456 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1469 u21 21),(R Z6133 u99 99),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2380,(R (R Z7318 u18 18) u82 82),Z2380,Z2380⟩,(R u128 Z3301 128)⟩,⟨⟨Z738,(R Z4910 u14 14),Z738,Z738⟩,⟨(R u91 Z1598 91),Z6469,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2597 52),(R (R Z7512 u18 18) u82 82),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3473⟩,⟨⟨(R u52 Z1007 52),Z5216,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1885 37),(R Z6784 u99 99),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,(R (R Z7771 u99 99) u104 104),Z2839,Z2839⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1111,(R Z5399 u56 56),Z1111,Z1111⟩,⟨Z1958,(R Z6840 u104 104),Z1958,Z1958⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z321 u8 8),(R Z4239 u56 56),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1356 u74 74),(R (R Z5976 u18 18) u82 82),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2266 108),(R Z7074 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u108 Z609 108),Z4560,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1518,Z6269,Z1518,Z1518⟩,⟨Z2430,(R (R Z7401 u18 18) u82 82),Z2430,Z2430⟩,Z3327⟩,⟨⟨Z774,(R Z5081 u14 14),Z774,Z774⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6570 u99 99) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u52 Z2673 52) u56 56),(R (R (R Z7543 u18 18) u82 82) u104 104),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3602⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3882,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1169 u21 21),Z5466,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6892 u99 99),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u72 Z390 72),Z4320,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 Z1387 91),(R (R Z6045 u18 18) u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),(R Z7110 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3201⟩,⟨⟨(R Z665 u69 69),Z4628,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1542,(R (R Z6353 u18 18) u82 82),Z1542,Z1542⟩,⟨(R u128 (R u108 Z2467 108) 128),Z7442,(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3382⟩,⟨⟨Z809,(R (R Z5123 u14 14) u56 56),Z809,Z809⟩,⟨Z1760,(R Z6619 u104 104),Z1760,Z1760⟩,⟨Z2753,(R Z7658 u99 99),Z2753,Z2753⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4107 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1212,Z5658,Z1212,Z1212⟩,⟨(R u10 Z2136 10),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,Z2998⟩,⟨⟨(R u10 Z473 10),Z4396,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨(R u91 Z1421 91),Z6094,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2353 u14 14) u38 38),(R Z7149 u104 104),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z719 u74 74),(R Z4693 u56 56),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1566 27),(R (R Z6380 u18 18) u82 82),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2553 52),Z7474,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3441⟩,⟨⟨(R u91 Z964 91),(R (R Z5179 u14 14) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u52 Z1828 52),Z6736,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2802,(R Z7709 u104 104),Z2802,Z2802⟩,Z3716⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4172 u14 14),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u72 Z1246 72),(R Z5839 u56 56),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2203 108),(R Z7006 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u91 Z554 91),Z4476,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1482 85),(R Z6140 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2388,Z7343,Z2388,Z2388⟩,(R u128 Z3305 128)⟩,⟨⟨Z747,(R Z4933 u56 56),Z747,Z747⟩,⟨Z1609,Z6496,Z1609,Z1609⟩,⟨(R Z2642 u116 116),(R (R Z7517 u18 18) u82 82),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3545⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z5254 u56 56),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u101 Z1891 101),(R (R Z6795 u18 18) u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2854,(R Z7784 u99 99),Z2854,Z2854⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1125 85),(R Z5408 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1962 37),(R Z6850 u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2936 121)⟩,⟨⟨Z326,Z4264,Z326,Z326⟩,⟨(R u27 Z1367 27),(R Z5994 u99 99),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2270 108),Z7080,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R Z3184 u64 64)⟩,⟨⟨Z618,(R Z4576 u56 56),Z618,Z618⟩,⟨(R Z1526 u14 14),(R (R Z6293 u18 18) u82 82),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2434,(R (R Z7406 u18 18) u82 82),Z2434,Z2434⟩,Z3351⟩,⟨⟨Z783,(R Z5085 u14 14),Z783,Z783⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6580 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2708 37),(R (R Z7555 u18 18) u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1178 85),(R Z5484 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6918 u18 18) u82 82),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4336,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u91 Z1391 91),Z6056,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),(R Z7119 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3209⟩,⟨⟨(R Z670 u69 69),Z4648,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1547,(R (R Z6358 u18 18) u82 82),Z1547,Z1547⟩,⟨(R u108 Z2474 108),Z7448,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3388⟩,⟨⟨(R u72 Z817 72),(R Z5136 u14 14),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1773,Z6654,Z1773,Z1773⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7665 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3656⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4120,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5734 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2148,(R (R Z6957 u18 18) u82 82),Z2148,Z2148⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z4416,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,⟨(R u91 Z1425 91),Z6109,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2362,(R Z7299 u104 104),Z2362,Z2362⟩,(R u128 Z3292 128)⟩,⟨⟨(R Z723 u74 74),Z4708,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1580 91),(R (R Z6393 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,(R (R Z7501 u18 18) u82 82),Z2584,Z2584⟩,Z3449⟩,⟨⟨(R u91 Z973 91),(R (R Z5189 u14 14) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u52 Z1837 52),Z6746,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2806,(R Z7738 u99 99),Z2806,Z2806⟩,Z3742⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4184 u14 14),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5857 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2252 108),(R Z7013 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z560,Z4516,Z560,Z560⟩,⟨(R u85 Z1493 85),Z6159,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2394,(R Z7354 u104 104),Z2394,Z2394⟩,(R u128 Z3310 128)⟩,⟨⟨Z754,(R Z5017 u56 56),Z754,Z754⟩,⟨(R Z1628 u64 64),(R Z6533 u99 99),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u52 Z2649 52),(R (R (R Z7523 u18 18) u82 82) u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3551⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z5323 u56 56),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u101 Z1896 101),(R (R Z6800 u18 18) u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2858,(R Z7794 u99 99),Z2858,Z2858⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,(R Z5414 u56 56),Z1135,Z1135⟩,⟨(R u37 Z1972 37),(R Z6857 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u72 Z336 72),Z4284,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u91 Z1378 91),Z6010,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2274 108),(R (R (R Z7086 u18 18) u82 82) u99 99),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3192⟩,⟨⟨(R Z642 u14 14),Z4592,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1531,(R Z6313 u99 99),Z1531,Z1531⟩,⟨Z2444,(R Z7425 u99 99),Z2444,Z2444⟩,Z3357⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z5090 u14 14),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1734 u38 38),(R Z6605 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2732 101),(R Z7644 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4076,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1188 85),Z5493,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2096 121),(R (R Z6932 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R (R u72 Z405 72) u104 104),(R Z4356 u56 56),(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R u27 Z1397 27),(R Z6066 u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),(R Z7129 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3233 u64 64)⟩,⟨⟨Z705,Z4664,Z705,Z705⟩,⟨Z1551,(R (R (R Z6366 u18 18) u82 82) u99 99),Z1551,Z1551⟩,⟨(R u121 Z2516 121),(R Z7455 u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3415⟩,⟨⟨Z826,(R Z5151 u14 14),Z826,Z826⟩,⟨Z1789,(R Z6722 u99 99),Z1789,Z1789⟩,⟨(R (R Z2779 u38 38) u56 56),Z7685,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4140 u14 14),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1234,(R Z5770 u56 56),Z1234,Z1234⟩,⟨Z2160,(R Z6983 u99 99),Z2160,Z2160⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z522 27),Z4432,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z6121,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,(R (R (R Z7312 u18 18) u82 82) u104 104),Z2376,Z2376⟩,(R u128 Z3297 128)⟩,⟨⟨Z731,Z4724,Z731,Z731⟩,⟨(R u91 Z1590 91),(R Z6457 u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2591 u82 82) u116 116),(R (R Z7506 u18 18) u82 82),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,Z3469⟩,⟨⟨Z985,(R Z5204 u56 56),Z985,Z985⟩,⟨(R u37 Z1878 37),Z6774,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2829 u56 56),(R Z7745 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3749⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4200,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5923 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2257 108),(R Z7059 u99 99),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z576 10),Z4532,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1502,Z6245,Z1502,Z1502⟩,⟨Z2404,(R Z7367 u99 99),Z2404,Z2404⟩,(R u128 Z3314 128)⟩,⟨⟨Z760,(R Z5062 u14 14),Z760,Z760⟩,⟨(R Z1632 u64 64),(R Z6540 u104 104),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u52 Z2656 52),(R (R Z7529 u18 18) u82 82),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3574⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5376,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6819,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u128 Z2900 128),(R Z7809 u104 104),(R u128 Z2900 128),(R u128 Z2900 128)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R Z5393 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1940 101),(R Z6830 u99 99),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u72 Z287 72),Z4228,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1329 u18 18),(R (R Z5973 u18 18) u82 82),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2263 108),Z7071,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3158⟩,⟨⟨(R u108 Z598 108),Z4548,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1511,(R Z6258 u99 99),Z1511,Z1511⟩,⟨Z2427,(R Z7375 u104 104),Z2427,Z2427⟩,Z3321⟩,⟨⟨Z771,(R Z5072 u14 14),Z771,Z771⟩,⟨(R u128 Z1651 128),Z6558,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u52 Z2667 52),(R (R (R Z7537 u18 18) u82 82) u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,Z5458,Z1155,Z1155⟩,⟨(R u101 Z2000 101),Z6875,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2946⟩,⟨⟨(R u72 Z384 72),Z4304,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u91 Z1383 91),Z6038,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),(R (R Z7093 u18 18) u82 82),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u128 Z3198 128)⟩,⟨⟨Z654,Z4616,Z654,Z654⟩,⟨Z1538,(R Z6320 u104 104),Z1538,Z1538⟩,⟨(R u108 Z2462 108),Z7432,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3376⟩,⟨⟨Z806,(R Z5100 u14 14),Z806,Z806⟩,⟨Z1754,(R Z6612 u104 104),Z1754,Z1754⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7654 u99 99),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4096,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1201,Z5603,Z1201,Z1201⟩,⟨(R u10 Z2124 10),(R (R Z6948 u18 18) u82 82),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z443 65),Z4380,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1402 27),Z6082,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,(R Z7143 u99 99),Z2341,Z2341⟩,(R u128 Z3241 128)⟩,⟨⟨Z713,Z4684,Z713,Z713⟩,⟨(R u27 Z1560 27),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,(R Z7463 u104 104),Z2541,Z2541⟩,Z3436⟩,⟨⟨Z936,(R Z5171 u14 14),Z936,Z936⟩,⟨Z1822,Z6729,Z1822,Z1822⟩,⟨Z2797,(R Z7700 u99 99),Z2797,Z2797⟩,Z3696⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4160 u14 14),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1241 72),(R Z5779 u56 56),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2193 u44 44),(R (R Z7001 u99 99) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 (R u108 Z3097 108) 128)⟩,⟨⟨(R u91 Z546 91),Z4460,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1475 85),(R Z6134 u99 99),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2381,Z7333,Z2381,Z2381⟩,(R u128 Z3302 128)⟩,⟨⟨Z739,Z4922,Z739,Z739⟩,⟨Z1603,Z6473,Z1603,Z1603⟩,⟨(R u52 Z2600 52),(R (R (R Z7513 u18 18) u82 82) u99 99),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3475⟩,⟨⟨(R u52 Z1008 52),(R Z5218 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6785 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2841,(R (R Z7773 u99 99) u104 104),Z2841,Z2841⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1115,Z5403,Z1115,Z1115⟩,⟨(R u37 Z1959 37),Z6843,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z322 u8 8),Z4244,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5984,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u108 Z2267 108),Z7076,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u108 Z610 108),Z4564,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1521 u14 14),Z6270,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2431,(R (R (R Z7402 u18 18) u82 82) u99 99),Z2431,Z2431⟩,Z3337⟩,⟨⟨Z775,(R Z5082 u14 14),Z775,Z775⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6571 u99 99) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,(R (R (R Z7544 u18 18) u82 82) u104 104),Z2700,Z2700⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1170 u21 21),Z5468,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6893 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u72 Z391 72),Z4324,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z1388 91),(R (R Z6046 u18 18) u82 82),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),Z7113,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3202⟩,⟨⟨(R Z666 u69 69),Z4632,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1543,(R (R Z6354 u18 18) u82 82),Z1543,Z1543⟩,⟨(R u108 Z2468 108),(R Z7444 u99 99),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3384⟩,⟨⟨(R u72 Z811 72),(R Z5125 u14 14),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1761,(R Z6620 u104 104),Z1761,Z1761⟩,⟨Z2758,(R Z7661 u104 104),Z2758,Z2758⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4108 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1222 u8 8),(R Z5694 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2138 u44 44),(R (R Z6953 u18 18) u82 82),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z475 10),Z4404,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1422 91),Z6105,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2354 u14 14) u38 38),(R Z7150 u104 104),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3257⟩,⟨⟨(R Z720 u74 74),(R Z4696 u56 56),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1570 27),(R (R Z6384 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2555 52),Z7477,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3443⟩,⟨⟨(R u91 Z967 91),(R Z5180 u14 14),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u52 Z1830 52),(R Z6739 u99 99),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2803,(R (R Z7733 u99 99) u104 104),Z2803,Z2803⟩,Z3718⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4176 u14 14) u56 56),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u72 Z1247 72),(R Z5847 u56 56),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2222 u99 99),(R Z7007 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z555 91),Z4484,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1483,Z6145,Z1483,Z1483⟩,⟨Z2389,(R Z7344 u99 99),Z2389,Z2389⟩,(R u128 Z3307 128)⟩,⟨⟨Z749,(R Z4948 u56 56),Z749,Z749⟩,⟨Z1614,(R Z6497 u99 99),Z1614,Z1614⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z7519 u18 18) u82 82),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3546⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R Z5299 u56 56),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u101 Z1892 101),(R (R Z6796 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2855,(R Z7785 u99 99),Z2855,Z2855⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1129 85),Z5409,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1969 37),(R Z6851 u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u72 Z331 72),Z4272,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1369 27),(R Z6000 u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2271 108),(R (R Z7083 u18 18) u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 Z3186 128)⟩,⟨⟨Z634,Z4580,Z634,Z634⟩,⟨Z1527,(R (R Z6294 u18 18) u82 82),Z1527,Z1527⟩,⟨Z2435,(R (R Z7408 u18 18) u82 82),Z2435,Z2435⟩,Z3352⟩,⟨⟨Z784,(R Z5086 u14 14),Z784,Z784⟩,⟨Z1712,(R Z6582 u99 99),Z1712,Z1712⟩,⟨(R u37 Z2714 37),(R (R Z7558 u18 18) u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,Z5487,Z1184,Z1184⟩,⟨(R u57 Z2067 57),Z6922,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4340,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u91 Z1392 91),Z6058,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2313 101),(R Z7120 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3211⟩,⟨⟨Z699,Z4652,Z699,Z699⟩,⟨Z1548,(R (R Z6362 u18 18) u82 82),Z1548,Z1548⟩,⟨(R u128 Z2477 128),Z7450,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3390⟩,⟨⟨(R u72 Z818 72),(R Z5141 u14 14),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1786,Z6665,Z1786,Z1786⟩,⟨(R (R Z2776 u38 38) u56 56),Z7673,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3661⟩⟩,⟨⟨⟨Z141,(R Z4123 u14 14),Z141,Z141⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5764 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2154 108),Z6972,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z512,Z4420,Z512,Z512⟩,⟨(R u91 Z1426 91),Z6110,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2365,(R (R Z7308 u18 18) u82 82),Z2365,Z2365⟩,(R u128 Z3294 128)⟩,⟨⟨Z724,(R Z4712 u56 56),Z724,Z724⟩,⟨(R u91 Z1584 91),(R (R Z6394 u18 18) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2588 u116 116),(R (R Z7502 u18 18) u82 82),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3460⟩,⟨⟨(R u91 Z977 91),(R Z5191 u14 14),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1840 u44 44),(R (R Z6765 u18 18) u82 82),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2821,(R Z7739 u99 99),Z2821,Z2821⟩,Z3743⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4188 u14 14),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5858 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2254 108),(R Z7014 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,Z4520,Z565,Z565⟩,⟨Z1496,(R (R Z6237 u18 18) u82 82),Z1496,Z1496⟩,⟨Z2395,(R (R Z7362 u99 99) u104 104),Z2395,Z2395⟩,(R u128 Z3311 128)⟩,⟨⟨Z755,(R Z5057 u14 14),Z755,Z755⟩,⟨(R Z1629 u64 64),(R Z6534 u99 99),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u52 Z2650 52),(R (R Z7525 u18 18) u82 82),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3564⟩,⟨⟨(R u85 Z1069 85),Z5325,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1898 101),(R (R Z6801 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u128 Z2887 128),(R Z7803 u104 104),(R u128 Z2887 128),(R u128 Z2887 128)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,Z5438,Z1137,Z1137⟩,⟨(R u37 Z1973 37),(R Z6858 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z352 u69 69),Z4288,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1379 91),Z6018,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2275 108),(R (R (R Z7087 u18 18) u82 82) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3193⟩,⟨⟨(R Z643 u14 14),Z4600,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1533,(R Z6314 u99 99),Z1533,Z1533⟩,⟨Z2450,(R Z7426 u104 104),Z2450,Z2450⟩,Z3359⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5091 u14 14),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1735 u38 38),(R Z6606 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2734 101),Z7647,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1189 85),(R Z5495 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2100 121),Z6936,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2976 121)⟩,⟨⟨Z406,Z4360,Z406,Z406⟩,⟨(R u27 Z1398 27),(R Z6068 u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),(R (R Z7137 u99 99) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3234 u64 64)⟩,⟨⟨Z706,Z4668,Z706,Z706⟩,⟨Z1552,(R (R (R Z6368 u18 18) u82 82) u99 99),Z1552,Z1552⟩,⟨(R u121 Z2519 121),(R Z7456 u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3417⟩,⟨⟨Z830,(R (R Z5153 u14 14) u56 56),Z830,Z830⟩,⟨Z1791,(R Z6723 u104 104),Z1791,Z1791⟩,⟨Z2780,(R Z7688 u99 99),Z2780,Z2780⟩,Z3690⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4144 u14 14),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u72 Z1235 72),Z5773,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2168 u74 74),(R Z6984 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3052⟩,⟨⟨(R u27 Z524 27),Z4436,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1430 91),Z6124,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2377,(R (R Z7314 u18 18) u82 82),Z2377,Z2377⟩,(R u128 Z3298 128)⟩,⟨⟨Z733,Z4728,Z733,Z733⟩,⟨(R u91 Z1591 91),(R Z6461 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2592 u82 82),(R (R Z7507 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3470⟩,⟨⟨Z989,Z5211,Z989,Z989⟩,⟨(R u37 Z1879 37),Z6776,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2830 u56 56),(R Z7746 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4208,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5954,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2258 108),(R Z7060 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z577 10),Z4536,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1504,Z6248,Z1504,Z1504⟩,⟨Z2406,(R Z7368 u99 99),Z2406,Z2406⟩,(R u128 Z3315 128)⟩,⟨⟨Z764,(R Z5065 u14 14),Z764,Z764⟩,⟨(R u128 Z1642 128),Z6545,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u52 Z2657 52),(R (R (R (R Z7531 u18 18) u82 82) u99 99) u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3575⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5377,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1936 101),(R Z6821 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7810 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30955 ok30955)
