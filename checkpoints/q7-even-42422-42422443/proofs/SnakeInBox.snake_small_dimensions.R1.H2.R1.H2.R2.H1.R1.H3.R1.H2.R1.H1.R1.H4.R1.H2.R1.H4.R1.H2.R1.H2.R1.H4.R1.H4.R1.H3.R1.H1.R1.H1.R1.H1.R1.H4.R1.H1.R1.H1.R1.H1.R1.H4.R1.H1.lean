import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s27276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 14899634270) (lf 31338833158153) (lf 31338833158153)) (node (lf 15034097868) (lf 8707863089876363362336) (lf 15034097868) (lf 15034097868)) (lf 16175145169)) (node (node (lf 7527046286980775231620) (lf 86871619387416) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369129474381430824) (lf 127550328487944) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12839366271999406669852) (lf 7674737350748855124028) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9372081034554964132026)) (node (node (lf 101165808427158) (lf 7822176175558769311768) (lf 101165808427158) (lf 101165808427158)) (node (lf 12416524441) (lf 7674737324360576057356) (lf 12416524441) (lf 12416524441)) (lf 1876069) (lf 3178761)) (node (node (lf 1318945) (lf 114357195898888) (lf 1318945) (lf 1318945)) (node (lf 12953559217) (lf 7305649324896429572116) (lf 12953559217) (lf 12953559217)) (lf 16040943843) (lf 3473719))) (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (node (lf 32438747488291) (lf 999913472794427443) (lf 32438747488291) (lf 32438747488291)) (node (lf 134705007206549) (lf 8117459195324550135844) (lf 134705007206549) (lf 134705007206549)) (lf 1859763)) (node (node (lf 5570224147) (lf 116558702215196) (lf 5570224147) (lf 5570224147)) (node (lf 1482931) (lf 999907975236206600) (lf 1482931) (lf 1482931)) (node (lf 69825498701911) (lf 127557308317776) (lf 69825498701911) (lf 69825498701911)) (lf 16980484285)) (node (node (lf 6241361933) (lf 8264852999531353325596) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311925) (lf 81373390077966) (lf 68723839311925) (lf 68723839311925)) (lf 1099008067021611172) (lf 3326223)) (node (node (lf 123708011454621) (lf 78068748468238) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457193447558) (lf 7674737328758622568468) (lf 126457193447558) (lf 126457193447558)) (lf 9298240007368015970476) (lf 3260747))) (node (node (node (lf 11074183301) (lf 15436636262) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877965025444) (lf 1071984266676387944) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6510272597) (lf 15972810794) (lf 6510272597) (lf 6510272597)) (lf 16980549861)) (node (node (lf 117110136348821) (lf 123156577386536) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 8117206980551277395980) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008928926708973726) (lf 8707800060372300988486) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 140204578824415)) (node (node (lf 121506840682637) (lf 837764099965665320) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592315) (lf 96766553096206) (lf 4362592315) (lf 4362592315)) (lf 62129454243941) (lf 3244321)) (node (node (lf 10773132748219717271556) (lf 10737836064) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 876635) (lf 10737762336) (lf 876635) (lf 876635)) (lf 140203773452463) (lf 3293535))) (node (node (node (lf 2751537159) (lf 954858784151855150) (lf 2751537159) (lf 2751537159)) (node (lf 105015240155279) (lf 81366679191560) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241869907) (lf 114361021104176) (lf 6241869907) (lf 6241869907)) (lf 16712016057)) (node (node (lf 14429708439) (lf 123157785346106) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 891789696731267084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101321437) (lf 8707908152260916215888) (lf 15101321437) (lf 15101321437)) (lf 16712081633)) (node (node (lf 34636831121423) (lf 1135012670757371968) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325151) (lf 8117459183229922230286) (lf 17114325151) (lf 17114325151)) (lf 132506789404841) (lf 3260715)) (node (node (lf 3154452519) (lf 127555362160682) (lf 3154452519) (lf 3154452519)) (node (lf 15906480269) (lf 129753110380576) (lf 15906480269) (lf 15906480269)) (lf 132507192107241) (lf 3162479)))) (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 16577790056) (lf 97318121824421) (lf 97318121824421)) (node (lf 5704933395) (lf 936838887815594020) (lf 5704933395) (lf 5704933395)) (lf 974965)) (node (node (lf 1216014782356905990) (lf 102264782405656) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11216124835161333678120) (lf 12616957960) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 139103322218709) (lf 8707755018878469062716) (lf 139103322218709) (lf 139103322218709)) (lf 68726792364093)) (node (node (lf 1270064576834289692) (lf 1008900884732313624) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 4228341803) (lf 8781541968785162420236) (lf 4228341803) (lf 4228341803)) (lf 13134604255219359170596) (lf 3293449)) (node (node (lf 53330676293663) (lf 135805256138760) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526433) (lf 891794094777778196) (lf 12953526433) (lf 12953526433)) (lf 68727060930667) (lf 3195197))) (node (node (node (lf 1597587) (lf 11677491246) (lf 1597587) (lf 1597587)) (node (lf 1342130966965346338) (lf 1062963868517138483) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1098999269653364884) (lf 8707800041680603316260) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389599349)) (node (node (lf 46732801155093) (lf 95668115193886) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 999913472794427400) (lf 1482805) (lf 1482805)) (node (lf 69825364451359) (lf 127558113624156) (lf 69825364451359) (lf 69825364451359)) (lf 139104664395965)) (node (node (lf 51129505521685) (lf 783720903631814684) (lf 51129505521685) (lf 51129505521685)) (node (lf 11658900736126696718364) (lf 720654008523685902) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 131407277777123) (lf 3277077)) (node (node (lf 1008911880453079192) (lf 9529876494) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5436399625) (lf 8781541973183208931348) (lf 5436399625) (lf 5436399625)) (lf 69826572574827) (lf 3211601))) (node (node (node (lf 1543577607) (lf 16913031292) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 1071986461673111660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 991319) (lf 1062958370958917674) (lf 991319) (lf 991319)) (lf 16443547829)) (node (node (lf 7822230218758660702340) (lf 12886310976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 7674512144379207122956) (lf 1515687) (lf 1515687)) (node (lf 1843297) (lf 8707854103567829532742) (lf 1843297) (lf 1843297)) (lf 17114833121)) (node (node (lf 121508719730837) (lf 8855301938875533361192) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341791) (lf 8117414147233648443406) (lf 4228341791) (lf 4228341791)) (lf 66528037642343) (lf 3391779)) (node (node (lf 10773348927599102173188) (lf 936847139521822752) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1925325) (lf 96767761055776) (lf 1925325) (lf 1925325)) (lf 1144046262788341934) (lf 3391845))) (node (node (node (lf 1171595) (lf 963886881576763476) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 1071938082556772360) (lf 131404458745999) (lf 131404458745999)) (node (lf 778331) (lf 129754184122416) (lf 778331) (lf 778331)) (lf 8389615675)) (node (node (lf 18143619768329) (lf 131955623329876) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362543145) (lf 103363488743436) (lf 4362543145) (lf 4362543145)) (node (lf 15101321377) (lf 8781713150650979549278) (lf 15101321377) (lf 15101321377)) (lf 1144052860462170304)) (node (node (lf 88521357582479) (lf 8265096203806836424750) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222010417) (lf 8117504219226196017166) (lf 35738222010417) (lf 35738222010417)) (lf 1117024664621465828) (lf 3178801)) (node (node (lf 11745435815) (lf 1112519961656279088) (lf 11745435815) (lf 11745435815)) (node (lf 5436465167) (lf 8191246169420499304480) (lf 5436465167) (lf 5436465167)) (lf 16175194345) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 936857586157355078) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430134419) (lf 103365099356196) (lf 14430134419) (lf 14430134419)) (lf 2056437)) (node (node (lf 86871016292486) (lf 123155503644696) (lf 86871016292486) (lf 86871016292486)) (node (lf 8855301943827497320616) (lf 13959299080) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103053717661) (lf 114362497499206) (lf 139103053717661) (lf 139103053717661)) (lf 16980599005)) (node (node (lf 2214830101) (lf 8855301930079440338968) (lf 2214830101) (lf 2214830101)) (node (lf 1126004373065261234) (lf 8707800028486463782924) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 134706081112293) (lf 3260685)) (node (node (lf 10625756950164884652056) (lf 12013633548) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 581699) (lf 7305757411287486660628) (lf 581699) (lf 581699)) (lf 1639378441399517284) (lf 3375425))) (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 1071971067906097203) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609976631495) (lf 12616957994) (lf 122609976631495) (lf 122609976631495)) (lf 8389566565)) (node (node (lf 83418980840616371454885892) (lf 123155906297886) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568007182266614972436) (lf 1071977664975962120) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 105785658228184424664121374) (lf 129757271130206) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 14093884496544902529118)) (node (node (lf 33537050976269) (lf 1008900885000749084) (lf 33537050976269) (lf 33537050976269)) (node (lf 103915996946589) (lf 7674566188674247294990) (lf 103915996946589) (lf 103915996946589)) (lf 128108608413863) (lf 3195163)) (node (node (lf 2886000675) (lf 1112503466699915278) (lf 2886000675) (lf 2886000675)) (node (lf 860241) (lf 8781587009179482718228) (lf 860241) (lf 860241)) (lf 69826438291503) (lf 3178845))) (node (node (node (lf 2617368583) (lf 94568469520412) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 9395339272) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510256153) (lf 1044949469739221034) (lf 6510256153) (lf 6510256153)) (lf 974951)) (node (node (lf 2080563219) (lf 16912842876) (lf 2080563219) (lf 2080563219)) (node (lf 1466535) (lf 87970325725196) (lf 1466535) (lf 1466535)) (node (lf 6510338129) (lf 8707908146763358076998) (lf 6510338129) (lf 6510338129)) (lf 17114734817)) (node (node (lf 990895282853224596) (lf 9150611973642008690728) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12953575599) (lf 108861181181966) (lf 12953575599) (lf 12953575599)) (lf 7047274537) (lf 3260709)) (node (node (lf 125906229469349) (lf 16577232932) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794187) (lf 8117414157129253093408) (lf 1794187) (lf 1794187)) (lf 62129856946225) (lf 3457383))) (node (node (node (lf 17985404941) (lf 1080987063388209219) (lf 17985404941) (lf 17985404941)) (node (lf 1071961176731410574) (lf 90162772344840) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070931) (lf 8781587024572645507120) (lf 14967070931) (lf 14967070931)) (lf 16980599019)) (node (node (lf 1677893641) (lf 139653010145376) (lf 1677893641) (lf 1677893641)) (node (lf 8120639529) (lf 8781496932788888633356) (lf 8120639529) (lf 8120639529)) (lf 15101206689) (lf 3162371)) (node (node (lf 122608365609119) (lf 98417296834568) (lf 122608365609119) (lf 122608365609119)) (node (lf 11806208975238779568160) (lf 8781641049076476379150) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1117024664621449384) (lf 3326257)) (node (node (lf 15503515811) (lf 13289021510) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 8117504229121800667168) (lf 7449862223) (lf 7449862223)) (lf 16175194289) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1204357) (lf 1204357)) (node (lf 1044931881915957412) (lf 1071965574978715718) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 51132995624981) (lf 127554355527716) (lf 51132995624981) (lf 51132995624981)) (lf 2056419)) (node (node (lf 1204243) (lf 11544002588) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863656) (lf 15838576648) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9298167940976811278492) (lf 129755660517446) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16980549869)) (node (node (lf 1946329101) (lf 9298113859841822457880) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 8707863078881247084556) (lf 1548349) (lf 1548349)) (lf 9003074085041039229092) (lf 3211535)) (node (node (lf 88521357631641) (lf 1044933529236733964) (lf 88521357631641) (lf 88521357631641)) (node (lf 1859779) (lf 122055723565076) (lf 1859779) (lf 1859779)) (lf 130307900350637) (lf 3547567))) (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 1071977664975962163) (lf 130304812884133) (lf 130304812884133)) (node (lf 1108007568553951382) (lf 14764703786) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980582645)) (node (node (lf 99516339626131) (lf 139648580960286) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 6936615359831718608908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140202699612375) (lf 130857722298476) (lf 140202699612375) (lf 140202699612375)) (lf 17114816735)) (node (node (lf 88521223348365) (lf 8855392004271011168284) (lf 88521223348365) (lf 88521223348365)) (node (lf 9298023808194401697948) (lf 9529802766) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9076870068535266394278) (lf 3326235)) (node (node (lf 15235063971) (lf 1062947927880466446) (lf 15235063971) (lf 15235063971)) (node (lf 745551) (lf 7674584212968361459744) (lf 745551) (lf 745551)) (lf 110621361578709332567638062) (lf 3293533))) (node (node (node (lf 13355835527) (lf 1080956277062393896) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 1071933684510195720) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120967193) (lf 1062971565098647594) (lf 8120967193) (lf 8120967193)) (lf 2023639)) (node (node (lf 14429659287) (lf 123156980039726) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 8191075021639542636556) (lf 2023615) (lf 2023615)) (node (lf 6510321697) (lf 8781641085360360095824) (lf 6510321697) (lf 6510321697)) (lf 16980582593)) (node (node (lf 2214846487) (lf 1135006073687605300) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 127552879132686) (lf 12819325087) (lf 12819325087)) (lf 7047258153) (lf 3457321)) (node (node (lf 8412490009117514285188) (lf 974890) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906513101) (lf 114359947362336) (lf 15906513101) (lf 15906513101)) (lf 62129722695761) (lf 3244397))) (node (node (node (lf 774704907278172292) (lf 1080990367493259366) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 96760244813832) (lf 35737416622121) (lf 35737416622121)) (node (lf 68725987057749) (lf 122058407919676) (lf 68725987057749) (lf 68725987057749)) (lf 17114816731)) (node (node (lf 828750302635278484) (lf 6420169582758764707864) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 122055186694156) (lf 16711622837) (lf 16711622837)) (lf 15504023779) (lf 3318163)) (node (node (lf 999887088878010510) (lf 2023432) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12953575585) (lf 7674566191972782178324) (lf 12953575585) (lf 12953575585)) (lf 7449960491) (lf 3522869)) (node (node (lf 1384489) (lf 13959618640) (lf 1384489) (lf 1384489)) (node (lf 6510223439) (lf 8781587015776552484896) (lf 6510223439) (lf 6510223439)) (lf 132507057856689) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 15570108467) (lf 57727112224777) (lf 57727112224777)) (node (lf 16107839692) (lf 8781650066171335786528) (lf 16107839692) (lf 16107839692)) (lf 16175145137)) (node (node (lf 1171471) (lf 92369177608216) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678120) (lf 129749620178952) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12839492374438441861148) (lf 8117459208518689669180) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2072701)) (node (node (lf 101165808427156) (lf 8412471985918548705304) (lf 101165808427156) (lf 101165808427156)) (node (lf 16711622809) (lf 8117459182130410602508) (lf 16711622809) (lf 16711622809)) (lf 59930430972003) (lf 3211529)) (node (node (lf 35736342749213) (lf 135803645329416) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953559201) (lf 7674584206371291693076) (lf 12953559201) (lf 12953559201)) (lf 16846282987) (lf 3522871))) (node (node (node (lf 1597575) (lf 1409163) (lf 1597575) (lf 1597575)) (node (lf 1342104577880973346) (lf 999913478498795600) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 134155184283858) (lf 8707755005684329529380) (lf 134155184283858) (lf 134155184283858)) (lf 1728691)) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 1062958370958917640) (lf 1532083) (lf 1532083)) (node (lf 53332690001951) (lf 129756331606096) (lf 53332690001951) (lf 53332690001951)) (lf 16980353213)) (node (node (lf 6241624093) (lf 774711505353768988) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311901) (lf 7305577264003856629774) (lf 68723839311901) (lf 68723839311901)) (lf 1892455) (lf 3178773)) (node (node (lf 1008894837821505688) (lf 98415820488718) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1035945575395639430) (lf 8117459186528457113620) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298226494919463764140) (lf 3293515))) (node (node (node (lf 90169886736517) (lf 16107044931) (lf 90169886736517) (lf 90169886736517)) (node (lf 1062946280693858444) (lf 1112519965414375528) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 712789) (lf 936857579513495594) (lf 712789) (lf 712789)) (lf 16980549845)) (node (node (lf 6641530511650192507012) (lf 11678351406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 8781289767206029213708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144037465621479582) (lf 8781587036667273412678) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 9408965512754617893054)) (node (node (lf 121508719763613) (lf 6862972514117985091624) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592287) (lf 8560081961807954444302) (lf 4362592287) (lf 4362592287)) (lf 66527500755045) (lf 3277089)) (node (node (lf 10773348927599102173218) (lf 12013797408) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1486246157188972610) (lf 891800691847544864) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1144046262788374758) (lf 3318163))) (node (node (node (lf 2751668233) (lf 963877534721294388) (lf 2751668233) (lf 2751668233)) (node (lf 131404458762415) (lf 792714901499052040) (lf 131404458762415) (lf 131404458762415)) (node (lf 8255152219) (lf 120958090969136) (lf 8255152219) (lf 8255152219)) (lf 1121531563521933496)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 936825693676060684) (lf 4362543157) (lf 4362543157)) (node (lf 123710025212065) (lf 8781695128555888640080) (lf 123710025212065) (lf 123710025212065)) (lf 16712081601)) (node (node (lf 52229017165839) (lf 1080987067414872160) (lf 52229017165839) (lf 52229017165839)) (node (lf 1581121) (lf 8191246159524894654478) (lf 1581121) (lf 1581121)) (lf 136905372803301) (lf 3309867)) (node (node (lf 6912548903) (lf 130853897093162) (lf 6912548903) (lf 6912548903)) (node (lf 5436465223) (lf 130852622024736) (lf 5436465223) (lf 5436465223)) (lf 16175194349) (lf 3211631)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 128104447402149) (lf 15839158380) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430150867) (lf 1062939679261016100) (lf 14430150867) (lf 14430150867)) (lf 1007733)) (node (node (lf 1216014783430647814) (lf 105563317338136) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1369155863667154984) (lf 891816085010481160) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709890863261) (lf 8781541995173441486908) (lf 123709890863261) (lf 123709890863261)) (lf 14020088513050675347516)) (node (node (lf 1270064576834273298) (lf 1116987275789402136) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 8254873643) (lf 8117504218126684389388) (lf 8254873643) (lf 8254873643)) (lf 130307766132963) (lf 3178765)) (node (node (lf 53330676293661) (lf 129754385448968) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953460897) (lf 936830091722571796) (lf 12953460897) (lf 12953460897)) (lf 68727060930661) (lf 3277117))) (node (node (node (lf 1597603) (lf 13087653934) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 1062963873282097232) (lf 103915728511141) (lf 103915728511141)) (node (lf 134155184283796) (lf 8781587017975575740452) (lf 134155184283796) (lf 134155184283796)) (lf 8121131109)) (node (node (lf 83417800140907063963435012) (lf 105563719991326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 1044949469739221000) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825364418591) (lf 129757136912476) (lf 69825364418591) (lf 69825364418591)) (lf 139104127525053)) (node (node (lf 33537319477261) (lf 837764099160358940) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399599773) (lf 6936696425724523053070) (lf 103916399599773) (lf 103916399599773)) (lf 128108608643271) (lf 3293461)) (node (node (lf 1008911880453062808) (lf 12013649934) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 860231) (lf 8117504222524730900500) (lf 860231) (lf 860231)) (lf 69826572574823) (lf 3260753))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1112519965682810988) (lf 1433647) (lf 1433647)) (node (lf 712729) (lf 1071965570347876394) (lf 712729) (lf 712729)) (lf 16443416757)) (node (node (lf 7822230220957683957892) (lf 14228488276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 8117234002149041668108) (lf 1515671) (lf 1515671)) (node (lf 6510338141) (lf 8781641079862801956934) (lf 6510338141) (lf 6510338141)) (lf 17114833089)) (node (node (lf 121508719730829) (lf 8412670153098246389800) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341871) (lf 8191201123528620867598) (lf 8523341871) (lf 8523341871)) (lf 62129454243881) (lf 3178789)) (node (node (lf 95119098552483) (lf 936836691409895456) (lf 95119098552483) (lf 95119098552483)) (node (lf 1679499) (lf 7674638256163890004000) (lf 1679499) (lf 1679499)) (lf 1974385) (lf 3359079))) (node (node (node (lf 1155085) (lf 1080980471888609364) (lf 1155085) (lf 1155085)) (node (lf 855780697969049742) (lf 10737680392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967087323) (lf 130853695766576) (lf 14967087323) (lf 14967087323)) (lf 8523833435)) (node (node (lf 1677910025) (lf 123159664394326) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 7305757406889440149516) (lf 4362543129) (lf 4362543129)) (lf 15101305041) (lf 1144052859925168320)) (node (node (lf 122606352326807) (lf 9372026976508780085344) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221944865) (lf 8191291195521168441358) (lf 35738221944865) (lf 35738221944865)) (lf 9150666052579048063144) (lf 3211569)) (node (node (lf 11342766215) (lf 12617932860) (lf 11342766215) (lf 11342766215)) (node (lf 6375989319) (lf 8560181050895361425440) (lf 6375989319) (lf 6375989319)) (lf 132507192074449) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 128105521160357) (lf 1112503470458011718) (lf 128105521160357) (lf 128105521160357)) (node (lf 8043744303020015894674) (lf 108862657576996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007267)) (node (node (lf 95667109314694) (lf 138548666662936) (lf 95667109314694) (lf 95667109314694)) (node (lf 1080961229026328744) (lf 14764703752) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9298167940976811344076) (lf 120959567364166) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16980598973)) (node (node (lf 2214830093) (lf 8265096191712208519192) (lf 2214830093) (lf 2214830093)) (node (lf 1126004373065261234) (lf 8781587004781436207116) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 130307766132901) (lf 3293453)) (node (node (lf 10625756967207516225564) (lf 16577036300) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 680003) (lf 108861583835156) (lf 680003) (lf 680003)) (lf 1639378441600868452) (lf 3408193))) (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (node (lf 130304812916909) (lf 1071971072536854608) (lf 130304812916909) (lf 130304812916909)) (node (lf 118211661586583) (lf 891816085010481194) (lf 118211661586583) (lf 118211661586583)) (lf 8389566549)) (node (node (lf 83418980840616371656237060) (lf 131951999451166) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447589) (lf 1062977062656868360) (lf 103916265447589) (lf 103916265447589)) (node (lf 123710025195679) (lf 130856782774366) (lf 123710025195679) (lf 123710025195679)) (lf 14093884496544902529086)) (node (node (lf 51129237020685) (lf 1080958479038808092) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905971885) (lf 8117288046444081840142) (lf 139100905971885) (lf 139100905971885)) (lf 131407143526599) (lf 3244315)) (node (node (lf 6644129827) (lf 990890333842407438) (lf 6644129827) (lf 6644129827)) (node (lf 663561) (lf 738678302637850656) (lf 663561) (lf 663561)) (lf 110621361578709332567834702) (lf 3195229))) (node (node (node (lf 4764852231) (lf 954848888547205148) (lf 4764852231) (lf 4764852231)) (node (lf 61027123601455) (lf 891789696731021320) (lf 61027123601455) (lf 61027123601455)) (node (lf 991317) (lf 1062963868517138474) (lf 991317) (lf 991317)) (lf 2040055)) (node (node (lf 10268893331) (lf 17047060606) (lf 10268893331) (lf 10268893331)) (node (lf 1466519) (lf 7305631306099873546252) (lf 1466519) (lf 1466519)) (node (lf 6510338081) (lf 8781713137456840015942) (lf 6510338081) (lf 6510338081)) (lf 17114734785)) (node (node (lf 990895282853224588) (lf 9150620980841263448104) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953575583) (lf 114358739402766) (lf 12953575583) (lf 12953575583)) (lf 66528037642341) (lf 3309861)) (node (node (lf 125906229502117) (lf 1071955128611618852) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925259) (lf 8191201133424225517600) (lf 1925259) (lf 1925259)) (lf 62129856913489) (lf 3539303))) (node (node (node (lf 147336437276676) (lf 1035953271707844708) (lf 147336437276676) (lf 147336437276676)) (node (lf 8781505959783715618958) (lf 792723697592205320) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16846151899) (lf 108864268189756) (lf 16846151899) (lf 16846151899)) (lf 16980599003)) (node (node (lf 2214797321) (lf 138554572243056) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 108861046964236) (lf 12953526453) (lf 12953526453)) (lf 1013431976714698912) (lf 3227907)) (node (node (lf 122606218043535) (lf 12012830728) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691421873) (lf 8781713106670514438158) (lf 106115691421873) (lf 106115691421873)) (lf 1925227) (lf 3375413)) (node (node (lf 11745419399) (lf 16577511494) (lf 11745419399) (lf 11745419399)) (node (lf 6375989263) (lf 8191291205416773091360) (lf 6375989263) (lf 6375989263)) (lf 132507191877809) (lf 3473779)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468516) (lf 1112519963132674118) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7852499029) (lf 129753378816036) (lf 7852499029) (lf 7852499029)) (lf 2056403)) (node (node (lf 172051) (lf 95667980976156) (lf 172051) (lf 172051)) (node (lf 434227) (lf 15972810760) (lf 434227) (lf 434227)) (node (lf 9298154428528259072156) (lf 130855172161606) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16980549853)) (node (node (lf 4093878293) (lf 9371900836136794882072) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026805) (lf 8781650055176219508748) (lf 35738222026805) (lf 35738222026805)) (lf 1062977070778040484) (lf 3244303)) (node (node (lf 106113677910173) (lf 1071955127001006092) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 127553281785876) (lf 1630279) (lf 1630279)) (lf 9298240007368016167116) (lf 3162443))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 1071977669606621276) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108003719927611542) (lf 14898937898) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114405)) (node (node (lf 86321931657349) (lf 11544100904) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 78074720927756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245099679) (lf 8117504250012521594950) (lf 122610245099679) (lf 122610245099679)) (lf 17114718431)) (node (node (lf 103914654638229) (lf 8855446047466539712540) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808194401632412) (lf 891790796242894862) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9076843046387410583718) (lf 3440927)) (node (node (lf 1017911383462019235) (lf 1071955127135223822) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876623) (lf 8117306070738196004896) (lf 876623) (lf 876623)) (lf 132507192058031) (lf 3342685))) (node (node (node (lf 13355901063) (lf 1080971124227833896) (lf 13355901063) (lf 13355901063)) (node (lf 61027123585039) (lf 9529573384) (lf 61027123585039) (lf 61027123585039)) (node (lf 991257) (lf 1071978764487606314) (lf 991257) (lf 991257)) (lf 13872496543863466164280)) (node (node (lf 10671546515) (lf 131953073193006) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 8781370831999322030092) (lf 1368215) (lf 1368215)) (node (lf 53332555735073) (lf 8560289163674697580624) (lf 53332555735073) (lf 53332555735073)) (lf 16980517089)) (node (node (lf 2214846479) (lf 864793394579767354) (lf 2214846479) (lf 2214846479)) (node (lf 17114325179) (lf 129751902421006) (lf 17114325179) (lf 17114325179)) (lf 66528037642281) (lf 3162411)) (node (node (lf 8412526037914533249156) (lf 2023466) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027432077) (lf 120957017227296) (lf 14027432077) (lf 14027432077)) (lf 62129722695729) (lf 3260781))) (node (node (node (lf 918820095354028164) (lf 1117019164512288870) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62125695688745) (lf 103358119886856) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057693) (lf 127555966140476) (lf 68725987057693) (lf 68725987057693)) (lf 17114816699)) (node (node (lf 87971199107220) (lf 7822122132363240767512) (lf 87971199107220) (lf 87971199107220)) (node (lf 12953526441) (lf 127552744914956) (lf 12953526441) (lf 12953526441)) (lf 15772475619) (lf 3326211)) (node (node (lf 999903581619609750) (lf 108863664209928) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557171377) (lf 8117288049742616723476) (lf 106115557171377) (lf 106115557171377)) (lf 16040960235) (lf 3359031)) (node (node (lf 26940786663433) (lf 16577593424) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 8191345248612301635616) (lf 62128917192783) (lf 62128917192783)) (lf 16175177937) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 15570722920) (lf 57727649128457) (lf 57727649128457)) (node (lf 131956429430988) (lf 8781713116566119088160) (lf 131956429430988) (lf 131956429430988)) (lf 132506789224625)) (node (node (lf 43433863667727) (lf 11543969816) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369155862660497448) (lf 11811553288) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 12839492372788973043740) (lf 8191246184813662093372) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68727732019293)) (node (node (lf 1270046982769180690) (lf 837764098891923480) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 1531963) (lf 8191246158425383026700) (lf 1531963) (lf 1531963)) (lf 59930162520101) (lf 3227913)) (node (node (lf 35736342749209) (lf 120958292295688) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288670369) (lf 792714901499232276) (lf 106115288670369) (lf 106115288670369)) (lf 1126030764565946594) (lf 3391803))) (node (node (node (lf 1597579) (lf 1409091) (lf 1597579) (lf 1597579)) (node (lf 1342130966160039970) (lf 999913474472263760) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 120960574963860) (lf 8117504231320823922724) (lf 120960574963860) (lf 120960574963860)) (lf 9224480056518695862450)) (node (node (lf 945853788350218387) (lf 131951865233436) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1466531) (lf 1071965570347876360) (lf 1466531) (lf 1466531)) (node (lf 53332689936415) (lf 130855843250256) (lf 53332689936415) (lf 53332689936415)) (lf 139104664527069)) (node (node (lf 18143888187405) (lf 6862945485923151052828) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658630518499585720348) (lf 7674512145478718750734) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 108203214782563847118798886) (lf 3195157)) (node (node (lf 8265006124671624773784) (lf 78073311870990) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1035945575395639430) (lf 8191246162823429537812) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298240007367613317292) (lf 3342667))) (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 1071986461069115443) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5839167513) (lf 990900775847247914) (lf 5839167513) (lf 5839167513)) (lf 16980549813)) (node (node (lf 7822122132367603810436) (lf 12081004596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 5903624713299868942348) (lf 1515699) (lf 1515699)) (node (lf 1144037465621446814) (lf 8191345269503022563398) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 17114833145)) (node (node (lf 103914386137229) (lf 7822203205952626606120) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 103363622961166) (lf 8523358271) (lf 8523358271)) (lf 7047274597) (lf 3293473)) (node (node (lf 10773348921001831055364) (lf 10738393120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679555) (lf 936836688792338464) (lf 1679555) (lf 1679555)) (lf 1080995317913796782) (lf 3342687))) (node (node (node (lf 9740061028098481635332) (lf 1144021520219095098) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221903) (lf 9932275720) (lf 131403519221903) (lf 131403519221903)) (node (lf 761947) (lf 122057602613296) (lf 761947) (lf 761947)) (lf 2056315)) (node (node (lf 13745439023113) (lf 138550948364346) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639465) (lf 1071933684510441484) (lf 3825639465) (lf 3825639465)) (node (lf 15101321425) (lf 8781713142954398154832) (lf 15101321425) (lf 15101321425)) (lf 16175079617)) (node (node (lf 6375596047) (lf 1135039059036438640) (lf 6375596047) (lf 6375596047)) (node (lf 35738356260913) (lf 8707754993589701623822) (lf 35738356260913) (lf 35738356260913)) (lf 132506789388457) (lf 3326251)) (node (node (lf 6912598055) (lf 12013928496) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 7674737335355692335136) (lf 6376005711) (lf 6376005711)) (lf 132507192107217) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3539325) (lf 548871) (lf 548871)) (node (lf 128104984289447) (lf 16577822828) (lf 128104984289447) (lf 128104984289447)) (node (lf 14698586323) (lf 96768029491236) (lf 14698586323) (lf 14698586323)) (lf 1007715)) (node (node (lf 1216014783430770703) (lf 116558433779736) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 97318524526761) (lf 936852081955274760) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103322218653) (lf 8191345264005464424508) (lf 139103322218653) (lf 139103322218653)) (lf 14020088513050675216444)) (node (node (lf 1270064576834289682) (lf 7822203197156533583896) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 94905178124558541550665770) (lf 8191291194421656813580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 128108474425509) (lf 3195149)) (node (node (lf 53330676293657) (lf 130853897093128) (lf 53330676293657) (lf 53330676293657)) (node (lf 7121298999747529801888) (lf 96766955749396) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1639371844329750628) (lf 3309885))) (node (node (node (lf 7158066364012550996100) (lf 13087703092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1062963869255565392) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 8781641061171104284708) (lf 1761367) (lf 1761367)) (lf 8121131093)) (node (node (lf 83418980732527781374738436) (lf 116558836432926) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 1062963868517138440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364353055) (lf 130856648556636) (lf 69825364353055) (lf 69825364353055)) (lf 9335178535360133824700)) (node (node (lf 51129505521677) (lf 864785696924631068) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021037) (lf 87970459942926) (lf 139100906021037) (lf 139100906021037)) (lf 131407277777095) (lf 3326229)) (node (node (lf 1335331) (lf 9530433550) (lf 1335331) (lf 1335331)) (node (lf 581641) (lf 8191291198819703324692) (lf 581641) (lf 581641)) (lf 69826572574767) (lf 3293521))) (node (node (node (lf 4764803079) (lf 1035935126880305176) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349391) (lf 76968632614920) (lf 26941189349391) (lf 26941189349391)) (node (lf 8120885273) (lf 990906273405468714) (lf 8120885273) (lf 8120885273)) (lf 991351)) (node (node (lf 7822230220957885309060) (lf 15033794656) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023609) (lf 8781316788803793485836) (lf 2023609) (lf 2023609)) (node (lf 53332690051153) (lf 8707863110767084290118) (lf 53332690051153) (lf 53332690051153)) (lf 17114800369)) (node (node (lf 846764701413179532) (lf 8486529186987256873000) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8523341855) (lf 8707709957593427836942) (lf 8523341855) (lf 8523341855)) (lf 8121032807) (lf 3195173)) (node (node (lf 99517413531813) (lf 1112503467907874848) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925315) (lf 103364830920736) (lf 1925315) (lf 1925315)) (lf 62129856946281) (lf 3408231))) (node (node (node (lf 147336437276676) (lf 1035945575126450262) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176731410598) (lf 891800691847462920) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832853203) (lf 8191291214212866113584) (lf 14832853203) (lf 14832853203)) (lf 8523833403)) (node (node (lf 18143619751945) (lf 139652339056726) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120705081) (lf 8117414146134136815628) (lf 8120705081) (lf 8120705081)) (lf 123709890896033) (lf 1144050660901912768)) (node (node (lf 105014166282383) (lf 9150621013826612281444) (lf 105014166282383) (lf 105014166282383)) (node (lf 35737953509409) (lf 8707800029585975410702) (lf 35737953509409) (lf 35737953509409)) (lf 1080992019110461608) (lf 3260721)) (node (node (lf 15503532199) (lf 1112497972228702268) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 8707755003485306273824) (lf 7449731143) (lf 7449731143)) (lf 132507192074417) (lf 3359091)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521225897) (lf 1062958375723958342) (lf 128105521225897) (lf 128105521225897)) (node (lf 1744981) (lf 114360215797796) (lf 1744981) (lf 1744981)) (lf 2007251)) (node (node (lf 95668115988618) (lf 86871887822876) (lf 95668115988618) (lf 95668115988618)) (node (lf 1080969475564880044) (lf 14898937864) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8265136760400524181660) (lf 122059079008326) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139105067180253)) (node (node (lf 4093911069) (lf 8855392002071987912728) (lf 4093911069) (lf 4093911069)) (node (lf 137451571470514) (lf 8191345237617185357836) (lf 137451571470514) (lf 137451571470514)) (lf 134706081079461) (lf 3326221)) (node (node (lf 10625756967207516225560) (lf 891811141905858572) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630403) (lf 114359142055956) (lf 1630403) (lf 1630403)) (lf 132507057873125) (lf 3440961))) (node (node (node (lf 2483101701) (lf 14362894422) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 1071971068510322768) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 13288128554) (lf 122609976533143) (lf 122609976533143)) (lf 8389566517)) (node (node (lf 86321931657363) (lf 136350046027806) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447573) (lf 1071986461069115400) (lf 103916265447573) (lf 103916265447573)) (node (lf 140202833862871) (lf 129757942218856) (lf 140202833862871) (lf 140202833862871)) (lf 14093884496544902398014)) (node (node (lf 51131384569877) (lf 7822203199355556839452) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905906333) (lf 8781370833098833657870) (lf 139100905906333) (lf 139100905906333)) (lf 131407143297191) (lf 3277083)) (node (node (lf 87650737709102135901454371) (lf 999877190588547086) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047094281) (lf 90170691190816) (lf 7047094281) (lf 7047094281)) (lf 110621361578709332567834670) (lf 3244381))) (node (node (node (lf 10134610055) (lf 1008892084880957468) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 936825693675814920) (lf 61026184060943) (lf 61026184060943)) (node (lf 696345) (lf 1071971067906097194) (lf 696345) (lf 696345)) (lf 2089207)) (node (node (lf 10671562903) (lf 105564793733166) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 7674566187574735667212) (lf 1564839) (lf 1564839)) (node (lf 53332689952801) (lf 8191345275000580702288) (lf 53332689952801) (lf 53332689952801)) (lf 16980582641)) (node (node (lf 990895282651824268) (lf 837768498280611892) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114341567) (lf 120955809267726) (lf 17114341567) (lf 17114341567)) (lf 8121032805) (lf 3326245)) (node (node (lf 6641602578041397330052) (lf 417834) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173263921290) (lf 8781496943784004911136) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 62129856913457) (lf 3178861))) (node (node (node (lf 95118293049477) (lf 1080989267981631588) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 11006148616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1126021967399051474) (lf 114361826410556) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 16980598971)) (node (node (lf 88520954929301) (lf 5829873772398985314328) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622761) (lf 114358605185036) (lf 12416622761) (lf 12416622761)) (lf 6913040483) (lf 3260675)) (node (node (lf 122608365592719) (lf 417800) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691421857) (lf 87970862596116) (lf 106115691421857) (lf 106115691421857)) (lf 7449976939) (lf 3391797)) (node (node (lf 15503581351) (lf 13959299123) (lf 15503581351) (lf 15503581351)) (node (lf 7449731087) (lf 8560226086891635212320) (lf 7449731087) (lf 7449731087)) (lf 16175177961) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (node (lf 1044936280432255142) (lf 990906273405468723) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6241820693) (lf 130852890460196) (lf 6241820693) (lf 6241820693)) (lf 2056371)) (node (node (lf 5570207763) (lf 102265050841116) (lf 5570207763) (lf 5570207763)) (node (lf 483379) (lf 936857579513495560) (lf 483379) (lf 483379)) (node (lf 9298167940976408625308) (lf 120960238452816) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16980549821)) (node (node (lf 6241361941) (lf 774706007795548188) (lf 6241361941) (lf 6241361941)) (node (lf 68723839311931) (lf 8781713105571002810380) (lf 68723839311931) (lf 68723839311931)) (lf 1099005867797004452) (lf 3260687)) (node (node (lf 123705863954589) (lf 720654013691068430) (lf 123705863954589) (lf 123705863954589)) (node (lf 126458200121538) (lf 129752305074196) (lf 126458200121538) (lf 126458200121538)) (lf 9298240007368016167084) (lf 3195211))) (node (node (node (lf 10000375941) (lf 15301959780) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 1071977665580089436) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553853078) (lf 15570108458) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114389)) (node (node (lf 117108525703317) (lf 95668786282536) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759956) (lf 7305550241306580729868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202699579551) (lf 8191291226307494019142) (lf 140202699579551) (lf 140202699579551)) (lf 17114718399)) (node (node (lf 121506840682645) (lf 6862945487022662680606) (lf 121506840682645) (lf 121506840682645)) (node (lf 9298010295745849426076) (lf 936826793187688462) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9076870067985174806694) (lf 3178785)) (node (node (lf 1351717) (lf 12013699092) (lf 1351717) (lf 1351717)) (node (lf 745539) (lf 8707601881097975398432) (lf 745539) (lf 745539)) (lf 140203907735727) (lf 3162463))) (node (node (node (lf 13356032135) (lf 1116999921246863400) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 936826793187459080) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1794139) (lf 103365904662576) (lf 1794139) (lf 1794139)) (lf 16712114409)) (node (node (lf 14429642899) (lf 102266661453876) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 7674584201973245181964) (lf 2023591) (lf 2023591)) (node (lf 6510223393) (lf 8707863116264642429008) (lf 6510223393) (lf 6510223393)) (lf 16980517057)) (node (node (lf 6375612447) (lf 1008908582655885370) (lf 6375612447) (lf 6375612447)) (node (lf 12819226783) (lf 130851414065166) (lf 12819226783) (lf 12819226783)) (lf 8121032745) (lf 3195179)) (node (node (lf 8412526040113556504708) (lf 108863664209962) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906611405) (lf 122056528871456) (lf 15906611405) (lf 15906611405)) (lf 62129722499121) (lf 3309933))) (node (node (node (lf 918828891447050372) (lf 1117024662070427760) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446959) (lf 344072) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725718556701) (lf 129754989428796) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171)) (node (node (lf 828750302635278484) (lf 8855139800492854706200) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 129751768203276) (lf 12953526425) (lf 12953526425)) (lf 15504007331) (lf 3547567)) (node (node (lf 999903581619609742) (lf 135802974158856) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 106115557171361) (lf 8781370836397368541204) (lf 106115557171361) (lf 106115557171361)) (lf 15906726115) (lf 3408183)) (node (node (lf 26940786647049) (lf 14765416540) (lf 26940786647049) (lf 26940786647049)) (node (lf 1513271053890756686) (lf 8707854082677108604960) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16175177905) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 89464347826477860678582308) (lf 15570231400) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16107962577) (lf 11006197796) (lf 16107962577) (lf 16107962577)) (lf 16174948529)) (node (node (lf 1215997190170861574) (lf 98966247473176) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1369155863667154990) (lf 936845484885409800) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12839492374438441811996) (lf 8560181066288524214332) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68727329366109)) (node (node (lf 1270064574955225106) (lf 954857689203769368) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 4094124075) (lf 8707754992490189996044) (lf 4094124075) (lf 4094124075)) (lf 59930430971941) (lf 3260681)) (node (node (lf 53328528793625) (lf 127555362160648) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526449) (lf 9932455956) (lf 12953526449) (lf 12953526449)) (lf 1941613) (lf 3178813))) (node (node (node (lf 1335443) (lf 1597612) (lf 1335443) (lf 1335443)) (node (lf 1342130966965370923) (lf 1112511167710609488) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 134154714497172) (lf 8191291207615796346916) (lf 134154714497172) (lf 134154714497172)) (lf 2007157)) (node (node (lf 1220629) (lf 11544018974) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 990906273405468680) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 122060555403356) (lf 69825498701855) (lf 69825498701855)) (lf 139104664527037)) (node (node (lf 33537319477269) (lf 7822176177757792567324) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900736126696767516) (lf 8117234003248553295886) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 108203214755541699262988326) (lf 3227925)) (node (node (lf 1008911880453079196) (lf 846775145766289422) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 663623) (lf 8707754996888236507156) (lf 663623) (lf 663623)) (lf 1957999) (lf 3178833))) (node (node (node (lf 1006706695) (lf 16644595832) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763625100) (lf 1071986465699643500) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120967255) (lf 999907975236206634) (lf 8120967255) (lf 8120967255)) (lf 16443547861)) (node (node (lf 7822230220957885309074) (lf 12483657786) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 81373255860236) (lf 1564857) (lf 1564857)) (node (lf 1144036915530088606) (lf 8560280150977884684358) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 17114833137)) (node (node (lf 121506572181645) (lf 8412499016312405999656) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341807) (lf 7305757407988951777294) (lf 4228341807) (lf 4228341807)) (lf 57731273498665) (lf 3326241)) (node (node (lf 10773348927598900822020) (lf 16577200160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1794253) (lf 1062937480237760544) (lf 1794253) (lf 1794253)) (lf 1144046262788374702) (lf 3375461))) (node (node (node (lf 1155211) (lf 963877535526600768) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 936830091722391560) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087635) (lf 127555160834096) (lf 6376087635) (lf 6376087635)) (lf 8523849851)) (node (node (lf 1677910037) (lf 123158187999296) (lf 1677910037) (lf 1677910037)) (node (lf 8120639541) (lf 96766418878476) (lf 8120639541) (lf 8120639541)) (node (lf 123710025113761) (lf 8781650099156684619868) (lf 123710025113761) (lf 123710025113761)) (lf 1144052860462170336)) (node (node (lf 86441664369572614550765582) (lf 8264979110216524578862) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738356162593) (lf 8781541969884674048014) (lf 35738356162593) (lf 35738356162593)) (lf 136905372803241) (lf 3440943)) (node (node (lf 11342766243) (lf 16577331248) (lf 11342766243) (lf 11342766243)) (node (lf 7449747535) (lf 8117459193125526880288) (lf 7449747535) (lf 7449747535)) (lf 132507192107185) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 15973376110) (lf 101716705222821) (lf 101716705222821)) (node (lf 14698602707) (lf 7674638258362913259556) (lf 14698602707) (lf 14698602707)) (lf 111830139851395718072385586)) (node (node (lf 9961593105864873598982) (lf 117657945423896) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 864788446912544936) (lf 13288128520) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103053717709) (lf 8781650081564498575420) (lf 139103053717709) (lf 139103053717709)) (lf 16980599021)) (node (node (lf 1286173) (lf 7822284261949826400280) (lf 1286173) (lf 1286173)) (node (lf 104466222637234) (lf 8560226075896518934540) (lf 104466222637234) (lf 104466222637234)) (lf 130307497681061) (lf 3244301)) (node (node (lf 10625612834976808796184) (lf 806222408020246540) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1597507) (lf 103364025614356) (lf 1597507) (lf 1597507)) (lf 1639378441600868458) (lf 3350935))) (node (node (node (lf 1089541) (lf 13087752250) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 1112518864292118608) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376054855) (lf 11811553322) (lf 6376054855) (lf 6376054855)) (lf 8121131061)) (node (node (lf 83418980840616371656237074) (lf 117658348077086) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337364) (lf 1071971067906097160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 105784551419033653416149022) (lf 127558247841886) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2089087)) (node (node (lf 51131384602653) (lf 954857689472204828) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557073053) (lf 7305631307199385174030) (lf 106115557073053) (lf 106115557073053)) (lf 131407277777063) (lf 3162395)) (node (node (lf 2885984291) (lf 1112497969141694478) (lf 2885984291) (lf 2885984291)) (node (lf 7047012361) (lf 8707800032884510294036) (lf 7047012361) (lf 7047012361)) (lf 69826438324327) (lf 3342673))) (node (node (node (lf 1543626759) (lf 1116999920173121560) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060971) (lf 846753699786227720) (lf 61026184060971) (lf 61026184060971)) (node (lf 794709) (lf 999913472794427434) (lf 794709) (lf 794709)) (lf 1040503)) (node (node (lf 2080579607) (lf 16107536496) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 6936696424625011425292) (lf 1564851) (lf 1564851)) (node (lf 53332690051105) (lf 8781650087062056714310) (lf 53332690051105) (lf 53332690051105)) (lf 17114800353)) (node (node (lf 990879889489035404) (lf 8855464068462118993960) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953575611) (lf 8781496933888400261134) (lf 12953575611) (lf 12953575611)) (lf 66527500754985) (lf 3227941)) (node (node (lf 95119098552453) (lf 12013830180) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925339) (lf 7305757417884556427296) (lf 1925339) (lf 1925339)) (lf 62129856946257) (lf 3424615))) (node (node (node (lf 17985282052) (lf 1117010368419266646) (lf 17985282052) (lf 17985282052)) (node (lf 1071953480082833550) (lf 936836688792256520) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16846135515) (lf 8560226095687728234544) (lf 16846135515) (lf 16846135515)) (lf 17114833147)) (node (node (lf 2214797333) (lf 131956428636256) (lf 2214797333) (lf 2214797333)) (node (lf 3825541145) (lf 8191201122429109239820) (lf 3825541145) (lf 3825541145)) (lf 15101304993) (lf 1135043461647171776)) (node (node (lf 122606352326799) (lf 98415686025224) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806208975238779568176) (lf 8781587005880947834894) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1117024664621465768) (lf 3309873)) (node (node (lf 11745419427) (lf 1044938479656304700) (lf 11745419427) (lf 11745419427)) (node (lf 5302181903) (lf 8781541979780278698016) (lf 5302181903) (lf 5302181903)) (lf 16175194321) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (node (lf 828759099802173604) (lf 1112518863621029958) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6241820755) (lf 120957285662756) (lf 6241820755) (lf 6241820755)) (lf 2007219)) (node (node (lf 783713206178758790) (lf 92369446043676) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564880040) (lf 15570108424) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9298167940976811344028) (lf 127556637229126) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139105067049149)) (node (node (lf 6241394717) (lf 9150539907251877609496) (lf 6241394717) (lf 6241394717)) (node (lf 137451705688242) (lf 8781641047976964751372) (lf 137451705688242) (lf 137451705688242)) (lf 1099008067021611234) (lf 3162383)) (node (node (lf 10625756967207516209176) (lf 1112497969007476748) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1728707) (lf 120956211920916) (lf 1728707) (lf 1728707)) (lf 139104396091627) (lf 3522881))) (node (node (node (lf 1409392645) (lf 15033524320) (lf 1409392645) (lf 1409392645)) (node (lf 103915460010125) (lf 1112519963803762768) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951430) (lf 13959299114) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7852564533)) (node (node (lf 117108257235091) (lf 138549069316126) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 5903597691702104670220) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025162911) (lf 130857453863016) (lf 123710025162911) (lf 123710025162911)) (lf 17114816751)) (node (node (lf 51131384569869) (lf 7084387479601361141788) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 90169483231246) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9076870068535266394310) (lf 3293467)) (node (node (lf 11208532131) (lf 1044933529370951694) (lf 11208532131) (lf 11208532131)) (node (lf 860169) (lf 7305649331493499338784) (lf 860169) (lf 860169)) (lf 110620845065368920025317422) (lf 3277149))) (node (node (node (lf 11208351879) (lf 94568603738142) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 1062926485121237000) (lf 61026049810447) (lf 61026049810447)) (node (lf 794649) (lf 1071977664975962154) (lf 794649) (lf 794649)) (lf 2023655)) (node (node (lf 10268893319) (lf 116559910174766) (lf 10268893319) (lf 10268893319)) (node (lf 1564823) (lf 8117288045344570212364) (lf 1564823) (lf 1564823)) (node (lf 6510321745) (lf 8560280156475442823248) (lf 6510321745) (lf 6510321745)) (lf 16980582625)) (node (node (lf 1302559) (lf 864790096044884020) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 122055320911886) (lf 12819325103) (lf 12819325103)) (lf 66527500738601) (lf 3375401)) (node (node (lf 8412526040113757855906) (lf 1466410) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832771277) (lf 108862389141536) (lf 14832771277) (lf 14832771277)) (lf 62129856716849) (lf 3195245))) (node (node (node (lf 112711552966797) (lf 1117018065000661092) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 936838887815544840) (lf 1450033) (lf 1450033)) (node (lf 1810525) (lf 120958896275516) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 101715631349909) (lf 774704908015468568) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 120955675049996) (lf 12416622745) (lf 12416622745)) (lf 6778806307) (lf 3293443)) (node (node (lf 855771900802154638) (lf 1466376) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12953575601) (lf 7305631310497920057364) (lf 12953575601) (lf 12953575601)) (lf 7315742763) (lf 3424565)) (node (node (lf 8486285992611741450374) (lf 13960110160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 8707800039481580060704) (lf 1712209) (lf 1712209)) (lf 132507057856721) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (node (lf 1044936280432255140) (lf 990906275217506384) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 121510330785941) (lf 7674737337554715590692) (lf 121510330785941) (lf 121510330785941)) (lf 1859795)) (node (node (lf 188435) (lf 105563585773596) (lf 188435) (lf 188435)) (node (lf 417827) (lf 990900775847247880) (lf 417827) (lf 417827)) (node (lf 1826911) (lf 122059750096976) (lf 1826911) (lf 1826911)) (lf 16980484317)) (node (node (lf 4093878285) (lf 6862900449926877265948) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860085) (lf 5903624714399380570126) (lf 68723570860085) (lf 68723570860085)) (lf 1099008066820260004) (lf 3293455)) (node (node (lf 123705863954585) (lf 806234502782550030) (lf 123705863954585) (lf 123705863954585)) (node (lf 117661100425350) (lf 130851816718356) (lf 117661100425350) (lf 117661100425350)) (lf 8855504637150434525356) (lf 3244363))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 1062977067421630568) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9076798001593970114710) (lf 15838576682) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114357)) (node (node (lf 117110136316053) (lf 102265856147496) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 7674485122781442850828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1144037465621479638) (lf 8560226107782356140102) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17114587327)) (node (node (lf 103914654638221) (lf 837764099294576670) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808193998979228) (lf 999877188910399502) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1908841) (lf 3211553)) (node (node (lf 55528894308389) (lf 16577101844) (lf 55528894308389) (lf 55528894308389)) (node (lf 876611) (lf 8781388857392947822624) (lf 876611) (lf 876611)) (lf 131407411994799) (lf 3211615))) (node (node (node (lf 22541666164743) (lf 102266124656698) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318524477583) (lf 738671705165299720) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376104027) (lf 108863462883376) (lf 6376104027) (lf 6376104027)) (lf 16712114361)) (node (node (lf 10671546503) (lf 105565599039546) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 9395585036) (lf 2023575) (lf 2023575)) (node (lf 123710025212113) (lf 8781650092559614853200) (lf 123710025212113) (lf 123710025212113)) (lf 16980385985)) (node (node (lf 18144022421519) (lf 1135009372222488634) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325167) (lf 7674737325460087685134) (lf 17114325167) (lf 17114325167)) (lf 136904835916005) (lf 3244331)) (node (node (lf 8412526040113757855876) (lf 120958292295722) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832738445) (lf 127554087092256) (lf 14832738445) (lf 14832738445)) (lf 62129454063665) (lf 3342701))) (node (node (node (lf 918828892453707914) (lf 85772107743256) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62126769446953) (lf 114354578341896) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441861204) (lf 130854501072956) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846119099)) (node (node (lf 101165338640532) (lf 7822131139562495524888) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711688377) (lf 130851279847436) (lf 16711688377) (lf 16711688377)) (lf 8634112179769926238370) (lf 3383707)) (node (node (lf 999903581552427150) (lf 114361222430728) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557105825) (lf 90169885884436) (lf 106115557105825) (lf 106115557105825)) (lf 16846266603) (lf 3424567)) (node (node (lf 57727649128485) (lf 16577691740) (lf 57727649128485) (lf 57727649128485)) (node (lf 131956429430988) (lf 8781641058972081029152) (lf 131956429430988) (lf 131956429430988)) (lf 132507057660081) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p27276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x320c7038b909c1327b41f38c8b07ca32141dc810701362e447048c831c0f1aec7034e098772136c2414e0788d60f7c0a384e1092a37d425f4e0581e6063a3a1c7e50e85372e1d9897d02ae29b408a8dca9c071dac1434dcb8776372c2c78aa29c031d6c40187689b970dac6e54dff860e2b826fec11f1ae137ee40287b29bf30c1c6224ded90061cbc3bbcded0211182618388e285631dfc3bb82c30c120ac26fbc72f0cb211ac0b98157077237b408681090136043c5bb84951beb107c21d4ded860e2f0a6f3c017004237426e5c7d7100a1cfc50dc4dd032525f61f483e707ca0eec1dc897d16ce2d945b18b471bae163c5b087db0fca1edc09184d7090525f61f383e5077601a44be8c851912322c4f68dcb0b1e375c3ed8c830fca1edc50d8bcf09d237b250dc3b909b6045c241497d80d20f9c1f28de714362a84552897d09d21aec6f6c4c3098a11c40488d2b80aa10ea50dc06907ca0eec50d8dc90faa200c3ad80950496377c6234a1b87ce0f946f38ded00d213a46958091012a015c02a824b14361aec2618df3898a37c62388de38cb210ea50dc3bb0772286c6698a1906f2163c0d481a70faa1f5c3ec80e3021e04e440188050fea2ea4397876b0e4e026c01980ab050e0c6c0854d2b9bc62c1c66483f91a5537be1dd824b1bbe31226f1c3bb0772163c6de87db16061f9409187b71bc537b66f48deb1bae33346de8b049bd7334c6de8b089bd301a46e380170121379e1f383e507760ee41d98a6d154637742c78a9f09b604bc6f2c7db1a4e120a6f1c3f9090537861dd824b1786377e18382269bab20143b58dd49bbb2a845528dd788d61aec6eb4ddb87ca0f9c1dd8be917de36d435d8be71bb311ac6ebc4e109853756143824b0129374e09784829b7b00c46de4c2380d2322413b8b071b8220143b582870516092c0fc8097002e0084551803103fa01bc61187130f861e3408f8dd186520aa412281d49b9f04ac0384d2b877204dc6954dcd87662a8a6e5c6bb191537261dd858f1999371e1ef80691b8b050403d4dc38776163c5f64dc18e1a1f5c1dd858f15462c1c6dfc03100dd36f61dd8dac898f196432a84c69b770f1c6dcc6590caa12fa6dbc3c90a5a17b42e24db597da36ac5694db3822601b404d8d6e8e6b1f9439a47798be2171a068c109021603443bc81668d3b1aec26146938d261a743124db183fe34d26d7c3c90bd214b42e14d718faa1f7440187c30e5e1c4c6b84dad9b4601ba6d5c689026e36a62c78da799f201c21c4c58f1b1a1ee21bcc37907120b826d2c2a7054a00b26d1ccf90b1d36860fe81c09b3f135c26e8bfa9b3b00c41028d329b3714b41d04d99860e231a6cbc7c30edd36560b784c080db00dc092806c9b2705a40b682e09b23078c0e74d8f806e01cc67c858c9b1b1f0c3ee4d8b8602040206ec0dd08710c3e151830e9b1317bc2024cf5835e33d238bc71710061c026c3c6010809361627184988f4b1e941e14d838e2a1e3c3d74d8189de1262187c359061d203e01b806e8e0b1fd438247eb8fd6203a6bfc8050fad1f2e3e582ae9afb0b2c16381769af70c641b74d798f222046408880e9aef1f2c1b74d7588d205940834d738136041a6b8c06d0006041a6b7c1071adb33fc3854d6b81c235a6205843a9acf0b6c0bb47978f2e1e644064d658ffa1dda6b1c35d04d535862b081ed0a75357e0be82ae9a8707a413a4d0f86be17123abc2c31a1e1d5a3bcc2c31a861cea37ec6fd0ef10abe14d82ae8fd720443fb47598fd61d626aec7950ff71ff43fd42c185420b020bec7750ff105e60bc82d702f9356e0c88d598e1a2dee402873e8fdb1bf43cb47d18fd61f4237fc6ff0fda183a3e5c7930eeb202c3ba477b8dfe1dec161467b90221f2a15fc649057d19a6090811316f50d6e151835a85770a8415d42bf85420afa186c669053a0c321adc67b06b509c62bb858e84df09bc16a82709aaf036407f41f7836e07da394c7e50e513556205842685730a8415c4d538cb2036420584389aa30a8c1874d3d8c861ab2290c6531a79146e32b81f109fa14e2081c51b0c26148207dc103059603ea10dc2c705aa086a6a7c6470a2d3536180821c9a9704e41c3c067007a01ea1bbc38706ee0b826a4c06704760f8401f807c9a8f0f7c01e814700f535163b38d438ffa1dfa1d0c395074110ae17d830103511096212861508553506308861b084534fe116807c843f0364080421984320b2410f40bf817e109a69ec3030cc534ee03480929a73139c2624d3783ea13e429c4d35807234ce03782851a631c34402876a99ef019c67b4d2f90061d6a696c205050934ae03884831a531c44693c7e50f6d1be637c87629a4b15ec1ea4d238bfe10123a9c7c30ea53486402875c9a3f09540454d1d811633ee67d875c99eb00e467a806e9a3717ac2014d198af2093c1124d1790161fba68ac5d10b19344e2bb858c9a230b0c3b98d0f90221dea686c0ed0321342e3ad88030e153426029808a9a0f0f642f284029a0b022c1dd82249a071c2c680c8030e2d33fe401872e99fb1cc467dc8050e3133e63ee87c30e2533de1ed807c99eb0714387874f8fea1d3a679c4790c661a321adc35b062d0c4e1ad867b062533c60fa853c99df036421c4ced842a083417043a580b60e92675c2e306360dba0e7c4f50a49072e0e581cf0059) (q (ReplayFast.packedGroup 6 0x2c8e5758cc307e232f2575c3e707ca333a4bec5e90b8d02160428c728dbb026c0554085810a1b741dc8e1312fa0f6c6a58aeb07e62c8c6658dc9198a38345d24ccb810a25f470983db09ce10140428e1312fa1b745758b2307b6352c1fa85ef07760ee46698ccb1752163c706c1351c192c8e1ed806704ee05045d34aeb87b6352c1dd83b916ca2c8c2c787db0fca1edc70a8aeb16c138561ed8e1492fb25f46484aeb826a2baa70dc0e301891a76274869c9c271b744be8c9116a20fd47094e19999a36ac6624e1787ae385627684009c2709dc12288cf0bde09dc1378c4b049a230a708c3bb14a62a8c6d58a9e9bc317bc6e1c6bb0b8d2d1e1228932957b17bc35d8dd70ce71bac26186ed0ce6238e31c86ac810b021408788e315792cee33a8310965f0e643124085957a2cbc1b586dd12fa0eec5a38e1316be163c1ed87d70fb620143f2873f0f160c9c59d83f5049a02146258de10325321e26c8482968f0dac5a34b2f957a1b744be8be5165e370c1ed83f50fb62fbc3f287b7190d377e26980f3032d2d7e5af824d18852d1e1dd82871ae2377c3b54abd9b962af2570c307064d2af636e8b4706d63844402876b050e0eec709858f0fba1f0c3898071157a09345704e1396ca09346244e1187761f5c386858f00e22c1a6ffcbe5024e04bc6ff4e0f951623942c74ddf900a31243eb858e9ae30c1c5458d2d864e320e3ad88030f0d2e461dc8d7095170eec6ef48e59a5e1f5236ec06912fa09dc4728a8b19020f6c6968a8b0dba23944be8c8107b6352c5c88c890776320c0ab8d730e72163c3c787de99070f6c6a58b9107760ee46f48c830b1e38363ed87e50f6e2baa545c8e500d225f413b8a8b021e30cc705c0690246046c6ffccbb1a8e2e82642c4f11b112a2e36e88e512fa2a2c0ab8beb190935ce1dc8d729b8313c42024c8587760ee4660858f0faa200c3978109060e310a545c97d11ca1b745458beb87b613c42004aeb883a1212545cde907760ee46608beb153a32ec2c783630faa1f643ed88030fea1f9439787270f6e120c26481a7035204e40718ba1013600cc085831b015523964728c8915d636f454548e58dba25f4472810f190a37046ff83f11c16048c08f8b0307ae13b46c44e0b823e2c226ffc11f1609370608f8b00990b01a40b78dc1100a1dac64284e7012a069c645c24b06c60a1a642ccc1160236f454e48e5991625f44728277190937ae1dd8cd3161236ac6654c859bd60fc46428ded848a17bc4674deb999a2c146de8aa099171b744be88e500d205bc2738dc1012a2014125876b050e0d8c0d481a718461002642cdeb1549308e034816f0122015402b809509ce0f1c6dd83d70982130c1af81550eef03dc170862308751b76034897d04ee0eec36e8c230eee32146448c8107b6163c3ed87e50f6e322c696c10f174d322e1f88c8b077217bc20284c909d6120c6414777984601a44be82770eee043c3c48c3387b62e9e03d8b8980fe00fc1204777984625f436e87771866055c69683db06d601a41dd83b9171237242c783f119a637840c9873f100a1cc43d981070906026c6648d47174d37862648d889a5b0dac1dd8cbd1982163c3eb88050e7e134c0c94c338eee0dac03483bb012a092c143876b100a1f5c3ae858f1bdd2fae03483bb17d633023bbcdc30faa200c397875b1866055c3bb4c87877217bc20284c909d6120c5f3477787721dda619c0691bc202525e7c4c9080929b62f783d7080923961dd8cc11b522c0236ec97d18461b7408788e5179e32041ed838702222e42472c6dd021e308c471c97d0f120f6c1c3811502362dda3c4c11517c91b761dd86dd1912163c3eb88050ed61f54401875b0e5e308c4be8c8107b60ee427284050c0217bc6438c8b0f12055c083800f1a3230ca3c4c069012a2a2c1258d2c8dbb308c3c4815702ea29b41b583bb1712163c6a88c49060e237c47186dd11c92e261b583b90faa1f5c3ed8803100a1f94397873f0ed61e2c3db8109020e063c1438329060e026404d80e304960aa45c44dd5882a12125c4c0691a76005c5c483b91a8e032420a8485188929b63c481570772370c6f687d48f1329b41b5878897d72fac2c7478980d20eec6ea858f012a092c143876b100a1e241938307189137f620a80c89bab01a45f5cdd50fad29b6611806912fa2f946e18a6d07b61f5c04a880504961dac142820517d6180427284049847308c6e58bcf02262baa6e5c11f022a2b4a611c3bb184632246d48aea98470eec5a3836b1846055c6e58b070b1e1f5c402873f031e03cc5294dcb968e0dac1dd80710e261c343e188050fba1cfc2c7818f01e62a8a6d3c7e50f15308e1dd8b4706d6308c5298da91545308e1dd8c23160e163c3ed87e50f1637fc1934c239b7a308a5a3cdc31b4e2b4a4f6c78f0e2925f61dd83e912fa27b45b28b470b1e1f743e187130faa200c39783e9188e2af40338dcb0246046c5b08d471645372e1f481570772042459dc3071675311e08f80709437055c50d49ed92fa055c1f283b913da05bc6428dc90faa200c3978c471bfa2c12623c0690772311c0848123023633146a38ba4988f0c1c62349ed92fa055c1f28dcb190a32245e7817313da2a2a704c3b9022635c24f6c3bb0b1e1f6c3f287b70faa200c39789ed07ce322c1f28c851b7a2bac70481170222) (ReplayFast.packedGroup 6 0x28761d68aa6926317a41d78cd6925b2cc404248f799aa2c346d58cdc830f286c04283ef07c60eec0c38abf16d236ac5b64187810a0f8c1f78a1b1c2a0dac1f68ae3010a0f8c50d83ef1c2a23dc1b583ed07760ee40c3815702a624b4344858f0faa1f5c3ed87dd100620143f287c30e5e1cfc3c587b70e263754564492d943e28741778b0a830f02141f18a1b1c2a23dc1b58277048a061c0a9892d0dca24ca0c3c27707c60fb470a8e1916ca091413488f706d6054c0c348f7825604bc5854187925a2474498838d030e0bf447b4e19877633646d58b129c2b0eec5fb8bf11b562b52709cb3d064d37e61838bc49437021450d84e11bf13846125815716c9382619383e307de2cf61838b3c9a8b0c9c0848cff0f0d2ebe1838c5296c30fb41f18d7317612cc61f18bd895c728a45168b111b9e1c4c3e1876f050e092c5b2815705dd027e0f083ed07de0ee41938329053a0b941a38107060e027c5714a1b810a0fb41f783eb07c6286c5148a2f19ba28b45b68ce517ee375c1b5815702e604541778b1107be381c5b08baf0d0635cc397880318a61e1c57042ef822a0dac1dc8dcf0e261c2c38687c3100620143b7872f0e7e0a1c14581070212063c0f08347013e0c1c1778ae38586351412e4a1b810a0fb41f783eb07c60eec50d858f0faa200c3978ae31c1226c45b58b6f166211ac35d8dd7097e055c0708e07164a049c6b94e099bf20eec2c787db0fca1e2c3eb88050ed61cfc3ea88030e5e0fb41f1846b139a382435d8dd7097e055c0b986591c0e04541b583271ae60c1c5c54e0986d60ee4143828b04962abc0fe8c2b007e38240ab811516c6041c194818f1762026415480e3028e030a704c067012927361f683e3139a2fe46eb815702e6381c5bc811b1ae52b8e1dd8a1b0b1e1f743e18713010a2b8c6fbc3eb07c62c346e78bf295c702141dd8a1b0b1e1f743e187131bee1f54401872f07c60ee46eb81571c12373c08a8109060e2b8a564c3b91b9e04546b981070652063c56480990552038c0634e0995aa047c5c84df787da0f8c5fc8dcf1625286e04283ed07de0fac1f186831bee0f7c50d8df70d0602147048df89c1b0fac64f4e0987be2d84702c3ed07c6329250dc9b116d62dbc2358a1a9bef37dc0424df987d60f8c64f4df787de0f8c5a9868307d60f8c64f83e315ea0fb41f182771bee375c6b581570bd20f8c1dd8bd919420dac6e78e090e2616343e1876f0ab20a2a6b5c6bb1ad537de1dc8bf906d604ac6e787130e161f0c401876f0e5e0a1c1258b6502ae04246fac30718a9378635d85ef078e0f2434e8de10b8605ac0fa83789bdf17bc6f5c3db0805377e36086249bbb044c6edc15d1b9b134c6e5c0f3032137260778033015936d601183d49b0b1f5c40287a89ad71bac37382ff071a05d413484c3079e171a645c6eb1916171a5b0cdd702e62d82042c08518e535a62728d889a570f6c2004725900a1c92042c08519310fe62f78406810b02141fc86891925333e16b838c87f30fe42758c4507f1332e3888743032d331e26f8c4587ae10025f7c6bb097e19646b54ba98bd60ffa5d2c6590877038421d47278fea1c9a5c4c1e904d92d9e03484c7098202442058d2a86230a8c18843f987f232424d7c3df00ce05044d74b6381da35cc54fc18f123f1cbc401873c89170c1c48f43f9810a0fe46e6868907662a7a1fcc3e507d2122c03380850d0609dc1ef83f902821d1c5b189af9712371a3a3c46b1b090fe61fc8ba48e831e3c3a343f989160f7c1f383e9010a1a0c23589af07ce122c042868307f2055c0b983df0e822d8623584e10d76124c25f8b038cb235a2552c5830b0218923a0c46b07be2fbc270836b022a12640a38ba91ae61cbc401873d031e03b455243f9810a1a0c2458dd707ce0f946ee846b07be2fbc270836b0932124c0878147082a2ea4076809b006602b439387f50e820fe40cb448b810a0eec2458b0317d20fa41f383e516ce2d846f58ccb0d7633141e78e11006201bc38987c30ec631146d58def0b8e17a41da8cd0988b31142e385e9076a331a622c24b15163112665c3bb1c3133160b7869c97d333043448cba96cf02142458b0307720fa45b3836b0256373c389870b0e1a1f0c40188050ede1cbc39f828704962d845b2815716be136c6fc810896cb01a404a4b6196ca1a245b04b03960e1a245814b67877636d45f34b5f86d6064a584ca8b060e1d84582c7350211122e2458cc4932f0de417086610ddd122e2458c9107d2265c5a84ad3802e0084569499782de375c4cb4ad3848a07624cbc3e71935122e245899716022f9465e8dcf02560dac38688050e7e377c54e499787d20f945f48b63160a0dac0348dcf02561c4c38687c3100a1dbc39f8287049602540ab8e051541122e2458b0117ca373c095836b0e261c343e188050ede1cfc143824b16be2f94034809502ae381454e448b87d20f9c235848b010a1a0c4cb89af935e2d9c2708a1b9bae1aec2498d6b097d265e6e583e7010a1a0c0348ad3132e0dac6e787130e1a1f0c402876f0e7e0a1c1258a1b0129265e2358997161213846eb86bb0932124c0b984bf1bea0532569c3e708d6376c5698bef188e138435d870b097e200c6fb4cc599222e961f28c94891732446e5848b114a2f5c1b5889f0dca1374451448b891609dc12283f91199))) (q (q (ReplayFast.packedGroup 6 0x1a46198a29822a048c08f8ad68c73043c1eb846b092a18e43dbcbef1bad18e608a8b3500d2047c56d8d4702362df221dc5ef0d7610ec32986ec887717bc35d8abd0dd61bb431c86ad0c3611cc21d84be81a3027c3db83db1ad203421a3c3bb07721a241a34a25860e0972510c5ef143f0f6c2024a1b812a16f426149b18c4a2a941cc83d48f6f034404f87b70faf09dc2f78153168d1ede068809f05df137c53640d1813e02141f683ef01a21dc449681570f6e29146028b1d14920bba3dbc15713620dac1dd83b902a6286c344858f0faa1f5c3ed87dd100620143f287c30e5e1cfc3c587b70e260ca42428071055210546b98107159a026457180c6943728f451c82ef162d26c60ab83bb15b62ffc34489819722163a4bec743031d24c639780ad10061c8a068c09f01a224b62728d2a91ef0dac14340d18ee202141f683ef077603445618b731b562dc2068c08501a20fb465c40d18ee202141f688f707760ee42c780d10fb62b6c58b87e50f6e321a47bc06907da09dc1dd868917fe2c5c558836b00e21c4c3e187dd0ede1634143828b0a02092c0fc81fd012e2b4c6164771998e027a068c3bb1b51027e042809f01a11d6e0b787ee81a30f8c172409f813e02141f683ef07d60f8c06889b116d62dbc5b6875b02d61dc408f811b02462afc5928e0716d11dc61f183ef02ae0eec1dc88f716d21a242c787710fa923de1f183ef07d62dac47b806702ae0eec1ef81410e8e1a0c2c787d510061cbc6b98d47164923de0ab8abf077201c4385877190061cbc59e81088eb702141f683ef07c603445b783eb16d61d6c6eb812316d11d6e04283ef07c603445b683ed16de0fac5b5809f07760ee43ad8abf1bae2da4344858f0fb61f943c587b709061214264877106c6384a3b8c1a702721074592475b8776375c6d58b6881a3027c04283eb07c609dc06887710eb605bc4d7812319a91dc604f80d1010a0fac1f1827707760ee43ad815702de33744d78cd50d12163c3b887d48eb7027c0688069010a0fac1f18de9012a092c3ad83bb19ba335462786891c1d1d6e04283e3013e03441f6875b013e1fbe034809100aa13a435d8df319891f3e3fe87ce8eb701a404a824b1bd20eec6728cd90d12163c3ea88030eb62a2c62a40d1813e02141f583e301a2055c0b78b0d023e0ee4038870b0ee3200c39781090ecf0c1c62740d1810a027c3f783eb07c603443b38365823e0d923b3cdd7023e2c321b4c78f0ee10d960918b0a81a3027c04283e30fde0fac1dd80d114aa2aa45568dd71b562a9a068c0d1010a0f8c04f83eb06d20d9466a8b0d19ba1a246de4365810a027c068836907c61fbc034827706ca28ac5178b1100e21c4c3e1876f0f1a0a1c145824b03f207f404b8c29002e008402b80551ba20de44964365810a027c068836907c601a413b83bb06ca0f8c1dd83b90d122c2c03887130e161f0c4018ac90ec61cbc0858c4d001e08a21b4c3e30fde01a41f58369161a288c5138cdd1b7a01c434187130f8613bc3b782870516092c102809719b6015c02a85e906f21bac35e899686d3375c3f743659b7a163c3eb87db100a1f943b5878b050e0a2c12581f903fa025c6f38adc81a3027c04283e30fde0eec3b380d114aa2a9c6d58aac81a3021404f87ef07c61d9c1f583bb11ee021404f87ef07c61d9c1b2836906c606041f783eb077224b44988a29145a2c4435d8cc500e20f3c389870b0f86200c5d7876f0e5e03440fd8285075e092c4be8ce09263027c04283e31b7a13a435d8cc508e62604356863912621bb24c0c6eb126317a41d78b0e925b0f8c341892d0d1213a435d86eb0bd20ebc670492d87c613a435d89310dd51d9e1f583e30ece375c554476786ca0da41b183eb07c6375c5868cdd1b7a00c42778071063a1c2c3868803100a1cbc38183e307d62894510804d03020fbc1dc80d1021607ec04d80650ece2eb23f7c3ed07c62c4c08f83bb07c60fb46728b1307d6337c0b78aaf006201bc38987c30fba1634280870d100a1c0c38588030e5e1dbc6de8dab19b201a413b87ef050e0a2c12581f903fa025c5698c2a8fdf0fac1f683e319be138c0268a31146a06041f783b906c60da418e836501a2042c0fd809b00ca2ec43b3c0e3027a06921a3cde50b1d0b961d68a8c813f02141f1809f18e90ac63f7860e813f02141f583e3013e327a12ec3b91a89027e042809f07c6061e1d68aac813f061c50d808507de0f8c1dd892d06d6027c5b48689025e163c3ed87e50f16382204fc115143e055c1b583e307760ee45988b610b1e1f543eb87db100620143f2872f0e7e1dac3c587b7064e2b2404f848481530c1c53f409f86d60ca419383ed07de0f8c143828b031e02a412e8981013d0976172834703c20a6c07481fd05621ff43b3830704b92d861b5827707721a0c3448ac902121cbc40187690e7a2d8466b85e91ad613240c94b61851608145534b3186d60fb41f183bb07723364344858f0faa1f5c3ed8803100a1f94397873f0f161edc5b081070652121401e8099055210540648ae381c6063a50fc11506d60fb41f183bb0772287c1b583bb19b21a242c787db0fca1e2c6fa8326943f287c2c787d70fb620143f2876b0f161edc1938ac9090613241b586bb09860f3c1838a7f050e0a2c12582050b8e17a46284ac9860e313250fc3e30d12) (ReplayFast.packedGroup 6 0xeec6fb82450e2623243e182f30ec61e24462475b810a027c0c38c908e5f1d9c12e471588da1892386c3bb077204546278307064e1e2c3c387e510061d8439786ad845219ce007810a81a3021404f8187197a2f940ae80d088772f9465e81571602373c095870d100a1cfc2698b5e87f7354418a85831461068e59183eb07da337a0c3c3e307ca1774666409f80d2061c0b7809100aa015c04a808503460fec3f784e9010a172c04f83ed1466339451b83790bb6338c33984e906f206a435f86b905c2265c21583030d5a184c3208cf10ad50fee274806902de024402a80570b9611ac6eb8de91bb2131c04f86bf07da2abc5198ce5162600c417083790bb601bc21581a919c61c5418189970f1e1a0c49d41a3830e02141f1875b013d061e0d183fb146a02141fd81a30772061c0ab875d099210ec1b588e1156e1e62470c36b0772238418381090e5e200c39e819291c3314c3448c4c88772a2c21d475d810a0fec3ae85cb030e055c0ba82771ad61a0c0d1843b06d61e646a888e093932a942e148e189b2257405488e08f332b2412e443b87722f14556827d1611061e21d80850b961d741fd81a304ee1e6426489c906d627340c38a8c939b2fa465d895d153927265f28a8b154d1e660348091002e007c04a82690d7635ac26183c708e601ec4718d3d02a20e3417e82f3019110ee0d1827708751d761fd81a3010a027c1f68cd919ca1a245fc836b025e27221fdc1a3010a172c1dc83e30bba0fec2ef809f19922fb466886bb025e0dac624875d02ae2d7c39f830715611d76624812f142a285c03483bb012a0244125826704d2015455182e112ba03cc3308683032e1ba439f82fd05e62014443875d0f130c7c113443b848a054c44c41a380d202142e5827708d6138455c87990d7635ac25f869b0876043c0d1845107be01ec00e83d488a3045408f8ad488772ae43cc8dd702ae09dc04285cb09c235ac341878902ea11444e68aad00d2351c21d49cd877609f41b58df9178a2734465c22709231be439b44519aa209dc1228abd113223244668491071a0bf4465845111092af61b58df9118d1e6670287888f070b0c3cc87828f132ae427080850b9609dc04f8dd71ad6055c34180d18f12034255cc4e1010a0f8c2ee83fb013e375c0ba8c491aa20c1c47048e38dd6238c3764ab78326269c2414aad944a2f12553caa707c62a345564ab182121cc64028730951b0f8c1dc8a8d09061ee43e1878d064e25740544aad87722fc424187b90f861e346fc8326954f0f8c1b58bd8830f0f8c5468689030d2a361f18a1c95172fdc3448bf0946b048c08a8bf094570bec1c649c9955e25761dc84d912b926ce0cb89a796f61eca4c7c5710ade13e429e493b87761f7c49d495d89061ecc07988050e7e065a49dc5910a0215c231cc65d0ddd10ee1b5825d01520c1c5b18b8a834719641e4810f092a102c5528115139105ae183895c81a32f94621836b1449027e04f8cc107ce334a04fc5d10bba330a042c08507d60fbc1f6809f01a205ac5a78b4b03461ddc55c41a3810a0fbc068816b0c722d244d38b4d07d62d2c1f68b4f013e068c21d8b2a83470eec09680710e261f0c3ee876f0b1e1a0c27286bb0bde35a41e48c8a82d7034404f808507d609dc0b5810f034628ac577893b1c2e0484646493b87d6044c5e941a382d6043c068809f010a0fb413b81a31456263c177893a931f2bc40898bd4927724ec567811715d924ee089812117a105ae068809f010a0fb41f5816b191e37bc49d498189d634aa49dc3ed07d628d46474939900a1c323ebc3d709d610020b5c09f125a05aa3bbc3db1ad11dc62738400868f0e5c1ea416b81a2027c0428347147205aa1a3c09f010a03443b887d702d70fb463f40d1810a0d1c06883eb07de2d5a068c09f04ee03440878a2b01a20d1c04f808507da0fbc0b582ef0246047c560443b89ce35a46dd8de108750c4e151831282d7047c56140d1813e03442738d2b010a0fbc1f6809f01a20d1c5ae84e707761aec2f78d69078e0f5c6dd869d097e10ec0ab816b1606066c6f08939127626e44d9898f08f22602369c2fb0355068e03484e702de025404881a3034e0d4402b805505fa2a2c20286d31a7219643bb4a8b85fa139c1e38dbb09821dde3bb8d56868f027c068808507da0fac1a38a49196529b61ed8c84949313c41fc4a458d12163a51ec031040a01bc698828a868f027c06884e71a560d1a51cccc5078e35a2516cd31050d0d1e04f80d109ce28b4200816f09ce0f1c26186d3068d28b604f80d11443139c2034347834e308c0d440d18c72034404f808507d609dc1a3810f144204ac0978a2b162928860878bfb026e28ac56c434781a2027c04283ed07d628b41a38def19d10d1e04f8a2d010a0fac1f680d10c72288426483471bde339a517c2fd199e0402510ca2107b610142f78a2f19cd28b604283eb07da034431c809f145a28d613b8dec94631af413485c6945f13641a34a2d8776339c6748dab163528865fd8c0318020d1c2648a21077636ac56c4a2980ce351a31cc09f09d6311404f40d1813e02141f683ef04ee0344087863909be28a4515c3db00ce2e9a31cc10f04ee18e45158a2d07b628bc093812f070e2c9a517ca2d07b6043c5998135070e2c7a516ca2d025604bc5604a2d966604dc55b4a2b821e)) (q (ReplayFast.packedGroup 6 0x1cca5a6c3f302ca02325a5c57f169315f431242c18c920b025a3c09b023235d2509c579035e284a59ec5791b7e27b43d24b3b8e1a18942bf83d4966701a42f0857b0a262cca59ac3f30fe120262bd85e110111c5e56c80cd8e2e0192063c0cd0032031a599c7f5068d1a563f98265012605b40b48d9319da0e1414b434787ba166c35286950e1a0d1c312478f86ae1e3a3b3c70b1a021d9a598c6f90e552cae34c8624964f0f74592c69f0b351e86389870b0df234043d04b238016022a58fc039035e01cc58ecd0b1a312c563b38719162724e40384b11881e12e421c4b0f8d861baa576c1af15d92c2668180728cdf1bbc376866f0d852bc62ea8d9c8ecf09343b34aef87ea095c3f842c38fa20b0a576c07315d7342c1124ae3812201541704adb881610e256cc3f5142d2b4e39a83c2959f15ec2f0859e959b117c2404aa388be2a8a564c9ed00e52b0e385807295831aec6d74abf807e08b403c4a158bd21a7435d8a14897f1aec25f40df8136047408340db81b6037c0164abd8e6a1c740444ab98b962ade0fc82969563023c67d8224955b06bc1124aa78a5a0e72551c4cb090103960728064951b0f3c34e40a5814a00b2545c24d15161c640454a8b9a4215dc126877f0026089237dc577035e1bec3d24a37849a34743f34a33802e0242511ca230449289e3d8848094471d943d24a17808e347a50ac3cf0b851fd60dc87f49427095c1124a1180b2092c04b49cd836e00b24d7c4650211265e099803700e525762c783c1090524ee20e848091bf33fc23288df020d238667f84650216237e008876e91a71194468c09b021522fe01880729017099469d48098a5a1712402c4690e29200e02380888ffb03d407b82e08feb143429484fe8fe709945b247f1808e022a3cbc7970d191fbe02c80968fcf15dc12682268fcb09543b347e182ca35d43eec00901111f262ba82550b711f0e02c8d9a8f7b148c1d047b380b202423d1c0470e16340404547a18116002c112479f82222d8a38ac0370e2919a63288d908c97046433440bf8c9602fa32dc0671a7d073e32881ce8a4f194429345258ca21492326c64d0cb51ad632786b48d63193c35846b38c9e1aca156c29b05591e761a08cea8f1f0a8c59d41a383460f8c575460f8ffa183a3a4c7fd0e911bee3c786fa8ecb1e3c3b247558f1e1d5239cc78f0e711cb63c7872c8e431e3c390477f900a1dfa3a6c8050e990ac640582b0836b202c0da479b901620223ccc80b0f911e1640587848de71fd4379476f90061dba378c8030de11e3640187e08f17200c3de460f8fe2183a3c4c7f30c1d0f0e3d083c28f031e7c1e1477f8f3a0f0a3bec7a307851dbe3cd83c285871e0416147498efe0b0a37ac77d058506d63a481b4802b1bd400a46fb8df6005237bc6f700291bce37980148de31bc400a476787de3422208c6571ac1037620880dc8ec7195c69b439d872a0e7204bc069012d0e961ca83a4862f0a8c18b431585460c52361c6550d85104e1cb841280ff019c03f408180ce020203cc06700f1198e3298662814b0a9c05242bd85420af229dc6570a751d6e32b8cf08a7b195c29e45378cae14da29cc6570a710e8e1ca83a2873f0e541cf44ff873213fa0ddc2a503750246034809080fb019c03e407b80ce01ea397c65919dd10de32c8436887f196421f44398cb210e221ec65908791c5608c809b1ade01ca386c46f0e2912b612f82e088771f0c3f343fb88d6138c6ca432980ce0f7c6e242e58aea16e20c3c3d709d61012068c6890905025607984d9032d021604a808505ca320204fc2c30c1e345c3be4085810a0f8c2ee8c88812b021404f818703460344194843b07d602540ab83fb1c16310c18384a58eba09f412e43fb810a027c0c381a301a20ca421d83eb0b9628441fd8277048a36646214095810a027c0c381a301a20ca421d83eb1982176c65f8a131422024c03485cb04ee0254048824b04d2015462182e1094a382c1fd875a894b09dc12288a711a2129425688cd0d92234a21dc09304ee288c513870d02ae364c21d89af19aa048c397827d189e1d761dc8b088877172c51183fb04ee2c34122811f08761cba386ccdd0bb6336c5138a23012601a42e58277012a0244125826900aa313c1bc82e10e1a26bc66a83fb02461d6e6b8830704fe22fc463821304811c365118277048a23444648b3b087709fc46388bb06360bd446241df84260b820ebc1df0036075a194c0d1013e02140c381a30b961a0c21d84ef01261c341f58cc11422284c2ed8329197d1c3604985cb1446289c66e85db19b60ca6194816d02d2265a049c06900ae099c049432980d20254048826704d201544cb40d1810a027c0c380d108760ca41f58bf319aa04bc1b58aa912ba3352206c40d08e90ca60c3843b07760ee465e8be5198232ec267836b025e120c3dc87b30f8620143ee876f0f1a1cfc2c883290e1a055c5af470d8552140403480950122092c00b8021050207e40df81db183d10ee5f483eb19aa1a2466e40d1810a027c0c38e0d01a2055c042809f030e01a45f2843b1a8e37fc5d0836b16c62a72068c085013e061c3ad80d107d62fcc1b5870c8eb701a40488055013e02140c381a3012a09a4133824b0b961d6c1f58a23144e2fcc6278aa905c20dac3ae8d47175a03b41fd830711be0bf4444475d84ee) (ReplayFast.packedGroup 6 0x15e44704325820a06141924ed3883a235a768c12d00e13b3e64c8cb91d9b099470747e98eca1fa2765c7c50e420222764c3f71ce5395664c8e5519693b1e1d48c989d8b11940ad81089d8705145ce815b01363a32760c4650e293afe1de8011077e3adc1838ebd8e6e3aee37c82289d7304fc11880789d6f0c1c091810a9d6b056c0c9873f0e7a1cc4680808d010e0ee400481069d6704fc03c4eb1856e0752757c13b07060cfa756c121020d34a669480709d5709340454ea98a2a143c3124d57808e0fa41268d5707f93a9e70e8996833b06743d94ea5899a3a8e1f283fc9d430f9c1f28cb29bb30f1c6ec4e9f8d1215d46d14e9d83c6149e27a85269d370f9c2e783fc9d330ffc25a8aa68bef17dc1ec84029d2f205435a4e958aee0c1c1e1877d0e6a1be4749c10b001e3222748c3e1047a01fa747c3db0cb53a362328117020d3a2e09784cf08be0342744c12b00e5384667f8d2f021238441114d858bba15dc1fe8d850b19334e22f878b1a02133c5b58163008a334a2cbc3dd079e165c24d4e87812206a402a805706f13a162058e8381c210e2740c5130b3939fe2418ac995921eea73ec3d909ca17ec1ff4e7b82de1eca73cc0f3110939de1bd8e75841e0a6269ec46b09c234f2719c12d16f738cc038405b80b62dea025c04b0ef539ce54c8e718766328a737c39507a939b602c839e9cd703646f14e6985ae0b1c0804e6787d20ff2732c0ef1119398e0b288029cab15841d0496187be050403f495f966e2d6c2838b5892b7026c01b8e4f0215256629685c504d6016421c83a292af0a8c1508e548c731a6c31c495582860cea18fc31f12c2256418d895e863f25544ad831f12ad255618e832112a939861d98e5f875a324272ec3ad192d034e06b80d30059396e1f4808a9cb328141da8976933f16ec1d04971933e011c4b84e578286125e35184969cab050c1c186a30671253e0ff894e8fc333fc68083f30fc1381e2f18e069ca7142c3864e439c86026c5ce4e51808e014c52945df8bb6177c6514e4f8e6a1c440394e0d8cce3834346879b102539361f4808c874b14cc1d24e4b993e05945a94cbf879e0f1c2f1859a901b18bc65f46fd8dfa2032724c6570caa170a723c05b0741391602080c29c872e7463e8cb11c862d6a54ec3ab07620edc54e4e4382362d3467e8d749c8332641d78a989c7f107471a4e3d8aea0f9c3b74e3b8bba0ff23bcc6bb0ef138e62e8858e9c6f048423281069c6b04cc4cb8e339a521202718c415093b132424bc497078e1272717c35d04d938b61ed807a9c57044c0384e2986ba0d7c2614e2789920642712c14b046201fa6d1cda300e5388e1bf829481bf119406f4e21883a2a8a70fc0f7070a06aa70ecd8307f932262bb822896e303b4088809b015a1c8c6808cff16e116961f08c888b3b16741e485a49b4b07d429c41ef805a36940f782e09c330c0c080434b86961aca134c26902da2d9270ac24f044d384e1ef8141092918ce1eb84ed080911f6319847d0d19383e02c8d3a9c1b199c3594e0b868a0dc2704c34306e1355e6ab808a9c0f15ec2d04e058bee37fe1ec83fe9bf311ac1ea4df7807201ba6fac5e70b8937b635d85c89bcf08b4040467186c21b0a209c4130ce1196e01f865a9bcb15ec2cd46958bda1a526f0c46b098137661e7859e9bab0f3c24a4dd180aa0dda6aec64d1aba0dba25fc4e1097d373e01e8147010137160188dbd825a01ca6ddc14116c536a6090846509012d26693847e8ce316942cf867116913666108822f053136560b780909b2305bc0d34d718d3e13bc24c83cf0b3535be0ab8dd69ad7340c5774d6187160a626abc7210f5d1bee04d84650df5351e0ad80889a8b176469fc5770a0e163469c87558eaa1f7a69ec69f092534e60d781c4851f202c02b828e9a6f11943bf4d1f82de1fca68ec16f09850a3e3f982651b260e14107828e9a2f34043b44d15849a34046978cc11a13002c66447e78fce093437c871f010d34161f78a3683bb093c0ee4cf181c603220eec5770f4a1ce43b28ce2817300b405c81dc99df12b40b9c173012133ae004806489f313e43124ce98e623484671ccc3020d33866c6877c99bf15dc3b74cd980a60fbc0444c5581e6315266bc5770efd334e257842d073d334612a808c999f0934664c5770449330e007822499830fd468f4cbf85ce193265ec2db04d9323e24c84950c8619c43124c8d81362ffa645cd1d1425322611a807c990f095c5584baf82c6133c5d74b71808e2dc2640c15b100531560238bb098a3038421e4c498aea3452513c46517fe133c67f8a26988b0fc43b744ad812212b469d4c338e5a1eea616c41f169511162228190984705cc0ba82e0895b0d742564acd899e2b3260fc46b092530160ab8096980710c42094c01858e05ea5ffc15d17f711a40834bf78af208925f9c05500ae0b825f7c46502b6041c5f4c91f03212af6232815b157a041a5eac5770452342c0384bd399f602325e8c44f08aa06425e2c3951a492ec60b184d3175f2dac5d3c19117231d0c38e4b7b80ba0b825b5c3f316d52dce07d887e96e3056c6b9808896db026c0564b6b82c60222584c05307de056c08986a596120222185c3dd0d4a108424d4309849a06bc682409f86120c2c04f4b6987c208ec01f808096c70f8411a807e96c31ca43884b4f8e4e)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c6d04f1b8bb6163278cc23d00f93c5e004873f0e4a02b278ac3d90bfe100a789cec71b063b42788c4dd1db13c3e3d38d010f5234841268d091d553c363a7875e9a470f646914f0b99da0a625b5c04716d5201e22f848288cf119c37f88070d192cbe1cb8b2e991b04446464f0981da2db60888b6c9a8b00d46a24f0780ca002c0e24f058be6100a781c39108be0fac3b74d4584063512669c3f319a53c066908cc89d97058c1f984cf08be3b2a77fc03d01010c263808d010e06348418443ff89be0ffa77ec605080d3bee22f8c448f1f15d42e6858c865b0cb43c7417d9dea05f44064a3387c202024e6ca331c5918de1ca805d13990abe31b82ae82ff03840bf4ef985d2156c6aec62f1ab93bde31a82ae9deb18bc15642bb8c8a0aea779c0d502ed1ad633386b486af0d5c18b4ead86ae171a37dc03b0df519ce6978cff044e088c1e0867297a70fd45e98a129adb11947568d6d00e13bc635184989ddb18fc7764eeb9dd6041a028c04f00a21d22777c09b01610be617c82bc9ddb0be43314eeb877202226b5cd6b117d3b9635585a0906f20ec41b802c9a630a1c69880729dbf0f1c20045218c7a14820b8c6bf02e2130a765cecb095d3ade23283071d6e12447734ed589a20ff268bc08d1a2e0a1a0cfc19f15313b0e14282e9050d39c60a58a1a9ccf06bc68c46a98d5218923cfc46b0f3d39060fe828a833f39c40cf86011969067e2e58ed518d2067c57e8dbf0e16340473885ef19722b645ad8e411b3a398e02c8e31849634ea025c05907410126024804a9aaf01240324ca380b200b23cfc4df09850d6607681fd00c90a2656c82551721067e7388ed518d2067c5ad835918fa0a245ce879f17c2046c1ed8d571a1a328a6abc09b0e321cc46ba8ca38ee232c23cfc11b02b60dac076879e85133b54634819f16b60a2456c8cb90bde328a686c3f31cc5328e0cf8b5b1daa31a4144804719460fa477242899ce600f41ac8c7d033e2d6c1448be1027238b2144c71f1b2e3b5463485cb06d617bc3008cb9196a095410282889723345c1424a1b807e286a50bc625154a0e646fc479f8f3e063c5c8880286b30d64655814b033e2d6c68686a3142e2f840ad88030e3a1d0c6ab8a291739355e0ad803301da04445b88e310321285e1ac8cab0d46067c5ad8d0d02960f7c76a8c690b9613bc1c18747093232c422e816510061c6438f87311b2e28a45ce809b021a0c144aa8237183630fc0fe824d05090d660cf8b5b1daa31a42e58359142e399c5ce803d1c5a355a733c19f16b6343476a8c69008e3b9450b8ec317c20e0c76a8c69033e2d6c1ac80470b96399c76f815702ca038c65884e90349285e7618be10706067c5ad8d0d1daa31a41ac80470992135c65183db0bde0e1c0d58cb9173a038c76f8a169dcb3aac61f4edf823a026c01987190e361c9439887050156234c03282a9060a07f419b82371835355e6518d57187d3b761ed8d4a9ccf1c6468087310f4e037c5ce8d4b07b6399c6514ec39daa31a40cf8b5b06b2045c0cf8b5b02b6011c2e58d0d10062af438f8d010136365c3d38b9d007a3b0c6518ec789b60ff2761ced518d2067c5ad83db0bde020465c82551db934361fa83e9197217bc6514359808e043c09f814517c22e740ad8ec3006603b404d87330e6a2af4382871d0f3e019413c8086833f067c1ed8e70833f34341ac8c7d0296067c72ac03f046e01f21acced518d239545f08d0d021e0d64264836b1d8e32ac5148b9d01da065c39f8731191a13846584ec79caa2f8476a8c6906d634340878c3f1ce23b943b587690e62384272acd0d06b23b546348141027204fc0ce8cab173a31f464c8465013630fc1838eb70e6e1be47738cb90bde0ea46514d0d9a1a2f8472a8ec69c2311941838eb7001e384272ac35909da39c2686cd0d1d8e0f7c76a8c690302306c0fe807b070e005c5ce80ed01f60eb41db8e5511053b1e0cf8d0d807e38b4738409586d604bc04a4a1b846e0202480c1291a191eae1b1833e86b330fc76a8c6912020f1c763803f00ce0d6403c87ab18fa04fc0a28be1173a3b7c0ab815d143632c276fc3df19560f6c65184db1dbe3ba648f80de9437286c261809116ca1afc466c05704d91eae763803f12020f6c651835900f20f7c65585cb119a136c5f081390f562e721acc3df19560f6c65183c7046e01dc63e83070246227445183131aa213341ac84c319613b9e2bc8e149dcb3b5463485cb05160a1c102824f196a17ac65c47ab821e119404d830702161cd43d58ea5075232c473d8c989d8f067c1ef8901880239c23e0c301042d067e0cf8be119563b2465183db08023b942648ed518d2016470787b307420e7c12581570b7610b425b8cb919620fc422f84af0f821f146cb87411dba3b7c03f419f9956172c7738cb108be067c65184cd07ca3a943d3878b1d8e158602c87b3073e055c21684ae833f32ac76a8c69183607f41ed84011a962e7421280f1083a0eb41db8c99196a01643d983a1033e15844804ee79cf63b961d68c989dc732ac06f8b9c9dc305bc6f442b985ee0ae276eced518d2172c76e828503fa306a76fc10f03222d7c0768c7d028a2e7276eced518d2172c11b88f718f93b6e02c80e1073d3b6607781909daf06ec01647e98af206bc2db87e904493b563038ca30762180c65a48e1860e) (ReplayFast.packedGroup 6 0x40ce1d38c96a063181c203502f8076049c15580aaa05b0e9c579502b835e3c9a814c4dd00de360c74d502789ba3a6a354c4dd0d513af6234811b060e06bc2bc8ebd11a13fce1d38bd69e7308cc79c4f8f84623e3a082c4910209292e6938e20948f291c52582e09c3b08cc2fe8ff2814b06ec05246a99c3a01b234bc6970d5140960968baaa04704ec15b8336a0430414084800f078208a280fc2c901fd3a36107820905c11f760ad87dd1d1940762328484a0370b6c16480fc83df07bc0f982e080bf0704004805f01554066164901887770c1c1dd5019858e09d21ddc3b907761ab280bc13b06fe06aa80ac69f09de1baa809c3cf0935104e6ec8412a023144c79a500f8d1e18922d1c6ab07ba168a806c24b03f20a427a8c5f91ea1165e3558596a0171a443754f639ec631d2804c4e5080d401e32b86530add40161c0829883ab0a8415281d4a0070e047f8500189d61baa7ffcced05253ff61018d389ff70dec14b43ff87ae0ffa7fcc1af19113fd63018ff49ab3356403941f780ae07da7fbc3071912003c0824ff587020a427f9c38105293116622813715853fc6108860305313fbe1c5860705290ace11582b2956308ac1484989835e2ac225ac4b50b85261e4c4898705c13fb602d843507453fae32a85c88037009c00d80ca9fd30f1c2014fe78c36109a79ac22b1e693f6e1bf8fda8ddb194c32a86ec9fcb06ac06a81a69fb3181c7ee4f5d84563d727ebc6030a5a3f647238fd719d93f8e2ba85cf0b1d3f862ba85cf0b193f7e12b87a18f4201ba7ecc6031fb13f762788406964701bc389870b0df234045918cc89fb708ac14c4e9f826e3a7a7ecc52d1b3615bc723805d0cc20b847ebc2630d7a17227eac307023e19cc5614fcb878a10126c4c3d709d63622678cfcb02ba33c22d9c64f0ca216ca6c3c3d709d6361a60fc3d709be307a7c5ce9d1e5e16d2222c4d31f15110622084449fa7044c0c84807899e201a7e8c24b1a693f3e1838672892f052424b4f4987d63d22727c1131c9e3f2a7e6c399037200b27e5c11317fd3f263f586b29d6700fc7594fc780b20e847e2ce0f03ea38ba7e1c68304e13f061f88f489f7f03c408e80ac8b830c1c77345bd8b7a17042b54fbd82ae1eca7ddc24112c13ee621681571e3d3ace11b8eb29f6f196432a84c49f6b093c2bc81af14453ece3448fb18246120a7d7c4d111dd3eb606e83a28dbb045407682ab0db93eae2ba8efa9f5305747d4472f88161cbc0614f45822a3d1448f8f7e9cf3174473c49b3899e3a2c09789b29c37026470d4a9f82ba2a7c6464fa9822a063a7d3c57507da1dba7b2c57507da1dfa50bc24b1eca021234dc6910d36285a708c1231c213e9633e83149f47057423484b09f4314d41d14f9f822a3d161838f44892b046c46842f788d6125210fc0dd0196031417b821e892b138424a4f9d86d639e27c9c24f1edd076e0fc81da926f0c1c08a893692bb00fc7c946c1825e2572340c6c10d0139e6127828685fb0e3417e8e7899e3064404c8cf09f370cc40ed4f9988ca38f265ec2d719793e5e6978cc882fb0c840be48cb919604127cac2a1054a076a7c9c2371f1d3e460018e8c9f1f051403c4f8d8006289a6fec0991bf93e2e2178f729f1303541704f7f82ba3dfa7c3c14909293e162bb8aac9f0711940918e949f0303840bd4f698af23da27bfc11516bd3dee2328f7a9efb15dc69c87550b2116e612785b89ef7045c2404f799e063dde3d88e8a8a5f08dc75841df8416077a0fbc52f03ed24c60768c8d0222026c4984f75822a0c1c77384911e893dce0ae8469095d2b4e2348ad319190e26745868907113dc66bf876a9edf0dac08a8307050e19cc3b44f6d80b20e8429887c31c5d3dae64783d49c5f1ecc7178e0e9ed3093c2db4f6786a60e327b2c1570fdd269e09784cf1d16269c5af4f63825604c45bc4f6184c22d941a9829482e701540b94f5f88ca04842414f5d856e04ec1bf833e895b015c2564f5b80b21ecc0b484ac9eb3195c32c80590745165e1ee859d0b2e168a7abc40b08453d56130816d012d3d4e1c2821505313d46355859c97ef06bc5fb4b3b87ba2cea7a7c12d15993d361ee859b079e124a7a5c3e51e9311a43b74c4588be15e46224f478bf23a02159c20f05653d16234815d02113d0e15082a306793a8e26a8ea29e830f74355849a9e7f38740394d9382de2d92159c2b303ad2b8e6c98ae29e7b196407082e09e77184430c851c9e730dec14c4f3781aa03f279ac2b703ad238609188e0957b045c55e4bef822e2fba5b3c7b316cd3be613f8ef897a7095c5e94d6d824235b24adc11912b535c61ee8d709a0b014c6824a27822e289a3e4c5d10f913cce1178f249b4300d46d0417d85ce05f2798c3db1b813b1608b8ec482e313a40b84ebf80263afa744c0311d1139761db8e5c96e300cc5b84d998c0e061a14fc5f91b3106d614f81b49e330f8478c4ef585ce3bd2797c3450d693a762a38e9c9caf13bc72b4e2587be389270cc3db00fd036606c8e1891a7047446946698a8e19a26e7c3df1b9d39c61ef8e709e5b036458147f58b021fd206ec65901b93cae3f185b89e530a7414f8f278af208a2772c3dd1dc93c962fc85130d3e1672791c4e71a453c862e885b69e3f117c2574d0f9a1e170a758c0411d61005639480149e3b18142014da1853e)) (q (ReplayFast.packedGroup 6 0x142e2cf85a10a22142c80741c9806a01920e1c1c9000a070a206cd41081912461838f9f035e12446444c878af2321a859d0b317bd186630f861908e942d617f86629ffb00d47fe4db59b6a34ea859cbe10a0e2ed2858c5a70eb542be72e8a96a15b0f6c855c60708053c761ed8f1ca153139450f4eff828a3bfa10bc2d5058e085a853c24119ed429635687de9eef1ab43dd48e191c21c4267ec45f1f4e3dda5a3cb4719fa34323e2c0df0f8a3c7a84fc09b08ca00cc84f4f1182ae3c423b8c3db0ee1428e0778b6c9dff0f8411e8efe9abf055c06f46478c8e10a430f8d4e8aaf155c0df817c85eb0bd415d430d86920c32317c62f1abe20326c0c1fd040a30625f4c15d17d1082e1ee8d8083ef082c0fb4f5184663d427a4c3911e9124c601989309cef08ac73b4f5b9eb23d6a3e4c3f50f914276271909c89ff143c27f4f5787b63c127a3c63d1ead0a761178f46813f0a7404f40b9808202e2647c3cf191d407e3b482848f83407c3e050a189b22dea84fc41d127630cc7df493b89ae24ea84ec46b1c25426e6818dc4a133024c1348ae297d3323426a811101da2fa284bc57507e23c827d3c3911f4d41c6838804a9e6b056c78847dd8f521f743d345338a163cd227fc1b90a6613fa7ffc80b00aa09942f68f611ffd374640580931ba142562ba8ce11891424e30f85189c03175470050919a1e09aa71cc5751c7136c62ea82551b6133461fa8cd092fb25f438e508f8992100256dc39d1c8e2b6a846c6011fb9422e5c6841d18c53e6e7cd81d8a11341e4136508795ee107456350858c46378a823c35106ba06a25c8cb9101153b662698ed8975f04a45d745bf8b7e07d48234d818d3e3602591c24d16451f763988d010fb93e1e26f8f86a10705141c350818d5a1e9283fc5750ba2291283ec5d111ed381e31e866289f311c423983cf0d76178c703859f0b861a6427c507b904a1dba69ec6a11c0d267e707899f080513f61ee8d3c83e307c427e853a81af035406b809089ff15f427f501f85b6407a780cf010e311ede23587b6a0f334ec1ae80909bcf0f7434f8e068ecb04840394739807e379a356c7390eca1ab283bd02713ed41d63988106a0e704ec19b50718a463da2837c13f16d141b60028d18a0d70fa43f8433785460a841bf8233066d41a611782110a26075a833c3e11a95328e09f8e90854f01a415282a7072a328a832c57b07ba37e202fc00b00bd3f460fe8fd09c03346412789bb9c020a124d1c9bb049e09544d14a3b9476093c4ef5063884e124a830c6c30dcd273e50281ff139d417e0798890882f105c30749bb937609344f1449b87ba0524355846b093541760ad8d16a0b700f40a280c2a0b3044478850578e6a037a827c3c1090916266fd83e909b6045c2328ec70efe1624241480387d2056c4018d010f4e1c646fd804709b6045c2328abd1d8e120c00885890efd3d0e0a48f42a053056c0c84f438d563d0a25ec5ed0a5a0e7c25e85c8a04f0ecc4bb4fe1813610745134df584ca15ec6fa47cb85c60c6c3e5879c9daf01641ca80691cda0e8406e85311dad3e6611586ab1e8d3cd62888b3a804f40ec01383769c7b33e47f043779cc22a3a013c02706ee37361d9890a814b044c8274027814a0ddc0138a5107660dda677c00d1c79009e6e683b3004e409c3d487a7127201bc0038f98804f0ecc81387a9127237dc6778977004e29d26e6c3b3204e1e9c81480071c7a11a454a4cef80e204ac5444377a0760ddc64848e18e8637321bbc3771521083e02c8f590412083c82b46978e7a0642286ccff077623821bbc37715e9009e0a480591eb2084479a822b056e009c286841f0d2e0cfc1bd8ceea0af308c04850558b9a36aa1bbc377193a414e0798dc5025a13642afc7110e86157a1bbc37708a1402e1838c368d731bbc37586610d7e0b821bbc03120a6044c02c8f590aea39b41d08435086214c429586b90c060dda2afcfbd03210dde4fb8da30d0613841bb855e8d73172c4fb837709c218e431286b92015414e018811300e61c2c2ba904f193d41463418daca09f33fc7e0801117fd411e27d853892170ec454b46a9876a325a052c0a50b9e0f9c4858a510d522992485c3b3014b029454847ab85521eaa052c0a508a30edc65040a5a076324457a845100862e54036870b19fe323464f8059072a01a473683a1086a10c4298852b0149157e3758639208d11465488af51cc21144018806f0e1e1c9c5ca8125172a03b402c822b04220e8404d80ad01560aa40eb80fb0abe114c4854451952231d42288e6115ea30dc0188e891faa1c4c385824b0df233fc3f781571fed394e2888e52a09b00e453a504b876a2bea013c0410456084415b80cb004e3ac27c7c03d1f1d404610890109f333e645495049875a2952753c4db1d4d400e11590029e9b1a7c7a650478d721892258c4d5096140ee6d383a92075369e1d38a90864b1d7c3b087270e6a369c192902e918b231415c8884a08b0c1c8154bf784962fdc53e504385e2081a820c1350d12121a81fc41d111940f61d68a6aa0770eb45485039873639741d58a96a06f2d2c2d147558eaa1632525c133132e292c38845a9823e40da258c46902ba044c1f88e4f00e6004438589390f163d2c3d484b10b523a8a81bc03900e540d624888d0a02b17f480a5033a06632823e2c7390f89) (ReplayFast.packedGroup 6 0x3aaa4f7c24d04aa31024f5c805172d278e1e88d2493c31a8415b82391d5d0cde0f4833686171aac18541db835a076a2aec239206d087e6cd8aa7002e087a185cee5061615724efc4ef0c061bba4eec4ef1de1273e10585f5139d275e26889d380de360c71d49cf9ca635c2006cd010aea1dbc0068cc08e1b1c347b546598cb2195c1ce49bb80de340c66046999ea63d6a2d6c6a10b590f4623683d10a6518be0a28a1a85cf0b9c317468f8d1e1a64597492b9b3e0a122d8c21714550b5616a82c7043902061ef808089772474187892a84f712ec74141e183c209ec82141cf83ca16c40e7420783c209e410349b9862e0ce24dbc2351465268e83c8edb02f5266e2ba83e904ae1e8400280011f2a33224cccc490faa1f7c68089ed1982000403749958dae15424c6cc5d113f07f444f44b9881e12e423a498b9a1a0594234809b20ea1c62051c0a30082052415b841f01950c2e1e7830b18590a262ea8205051114d683c817a8743017429a83a08fd3093c3f449878476373a4c2c9bb1ccd25ee2968ada92e72d243ed489f8ba20a223d1c3db1a351e5e2bb8a4485670acc611463fa0da01ba244c6891cfd11ee44b88a504fe227a1a1c03f00f50a6e14d83431a220ab20c1c2ed030638220c5c18b08f61e5c705433786ba3e22156c63506420ab217cc63f05f1054e31e8d548193052c74840c5818a032415b815283ab41dc4f281d5215a26420eac1d50c6607543d189fd091227ac09b897700620cdc50580730e22349c344845f0996120a244c1d509121e8e5108a00891327f4090845f12ee00c426584890d0639fa244c9e506fe0a8c15083390276292c4de433792ee279481389f71e46280424489910f4641cc19b89bd168e348c4d5819d075a27c23d1d02713ee07543d1863313f91e8e4f289d7091226444f589770062409c4fb8f2314020f6475f8c45190a283a244d0270f4627da211c48908451e962bc83ed0f4925c604d8bee92df15d41fa87a4928f08440eb48e384ae21c601c87a08f4742b44f2477f8162115405546238d76238a310c7270c3b026c78b46178226056c44a458590e21dfa28cc5491089122e0ad8115091512ce5098cfb15dd0a963d18dbe83ab0a940ea860713ed0a966778e5883ab41dc2fd81d5033d07762678f1e83ab07541678ad705a209b425989e50b9638bc69d8b65002e055c28c858503ba261451d89df1b7e1c4c6c68d971a26140415241dd95ae11940ee89e312e627747d08dbe83bb11940908ad713ca185c0ee898c8c2f279483b8ad71b7e1c4c6b686f9001e346450c83af0c0229022c2d07712de26541d7860113310a9615282a111860a140ed82428a3307541678ad705a209b483b8b650c3a18842c2806907ae36d4169846b1c2e05ea259d07703aa01a456b86210c3a0b4416782d307b609b42c28d3b16ca36d400b84b31b8e1462259c1d5059e2b5c168826d16ca187431184750966185a0eec1dd12f5185e695907683bb0e441f681dc8a3311ac0bd41d593ca41dc28c81d50bf626e20eac51903aa0b441678ad720ee172c16282d30c2e081402385b30bf6291a30bc51920ee17ec4c5451983aa2b5c2e58519135625dc10280470b66266c4d18d9c8b2736fc67c8c488a33075429f8ad70b0e395416882cf04e6188430b85190a2e2b2a28cc53f15ae172c4e789ab0a32141c4e989710b65146656b85870a7e185c3108519139e268c4a341d59caa41dc56b85cb05a20b3c16282d30c0217ec52089b7130e28fc12a83f515b2011c5c887190e3e273c49c8d7f1b2e0a1c6df8999159600fc28089e103aa164c51b8237063a27ba74bc2431185395667782c505a20872677c60120ed19ae1ed8e548b6709541fa8b9080a30f9c2ba87d50f1a16cc3ef83691a0209543e48cc1011a0a1c761834519de12a4028866b1d2d13d627a87cd0f3214227efc7111a4e24ea7d0cfa70e1535e67978d791c153e5667d8e5a95af17bc2f48ad69b3f1dac6908aac95af39644fb4acb807e3e522aec55d1dc91926324851e958b192c5628acb02222b5a5b0caf7023a2b1a54eca9d20652b1608b811d15891ad601b86b4895b0b74256496d95ee044c5ed4953a04a2de235ac133132e2d8405945ad8bea16720f3c3cb078a079a253c4a7069a1ad21a5c5ad0695151629f853b0a8901e601f807892a313446cf48ed849a3dba457c12318e912ae1e384c2894712ac25188b9094222ba251c4a3094e23b24a6c35302f523c602e8fa0880b181c20241b7836e0762475c3f50aea3f7a2aec3c9202515666e68ca0895723c447584ab1161155632986550dcd154628985708a8b15442a285590aaa254a2a8c55d0a9a15444a8455d929a15744b6505180ae02427dfc1eb18d6173c63041eb8bba174465241e783d6079a78bc033083a3efa787c03f1c591f1621687c48d2f056c3f08696976333fc39e8ed896cf058c5d88f171db1267e8288c1e8f3f01644cf46c789be11ac0b783ff0f3e2d9c3638c1e999737140968cca8b130fa47878e3a81130fa40ad8abd0112004438c8d010f4e162285ccd2119ae093c0098cc885eb073417a41e783ce00b285bc48908490fe627283f88b2f05242cb500f8aee3aea285c5f50a1537561f385d31d8d34960348d249697148c02545118792375221ec7b30122015421e450b8a162d2c34c85110b39))) (q (q (ReplayFast.packedGroup 6 0x19b4422882d17e6152421b402b804a008c05f801d0db600ac41681bf102a1fec28c880c837f062c1a280250046148c00e80bf0d921b6c4228bf3105e1524359880d0c1a1fdc33d88270a4a0cb40f2402b83160d1401280230a46007405f86d70db620b4176839906361e746ae87950a7e112c6b286410a3a06f477a4025803a02fc36b88468047007405f86d7108e008c05f801d0db62112011c0231082195c012802b0316007405f86c907320e5c425882d10420d144068ef90ffe2fbc3ac8827054619d41968625105619040df81e0805700940158657003a02fc36486db079a0f141cc83970822171c20190770d26209c0c580bf065a0a345f78c5c8057062c00e80bf0d921b6c0608541104e10440e7884b105a169c1a084488053150417a8826804b007405f86c90316195c3228399072e0a843128675039a19941ca80250fee2044425834b0d6642c44154025817e195c3228399072e0a84312869103160bb4326862d1a8220ca011c01d017e1b2436d853f004a210200ec0bf003a00ac0118029106e0b9c36a844685cf3f2c68141f183e220fa0e7c0bf105e2114196827d105507361a2834110c9062e0608830830718ac2a1864c82fb0e5c211402587320e540128536818302fc015801d004600a436f86d9174902fe2a684a10a3e05f4313802b003a008c01488211092153c415875b108202fc37086cd0dc6145c41b884b106220fc1748631104e060c40a87cf0cd2169c0608323063a155c40e40c18306204c3cd87750cce062c060881c8307129c21f8f2e81831a346798477106610a405380c11dee20b205fc51f02fa2084424845b005600740118029108e0bc4314864d10021fb40e78831071e20741918183103e073441a8ba5064618a432688010fda1fe43cd83970da2212c333847d1c161a3422688330252205c17380bf10590e3e0be88210942116c28f88490a9e20ac0e78831104e211c31482f10c9a1fdc40886270046111c41d86d11096199c1a286b30b4e0e3c18e8557905e28dc2b1438f90761b44425854f10561d6c420862905e219343fb88110cce0d1435985af1e5e209c40087ed0ff21e6c2e5838f1c161a343458efb0faa1e9c6248ea30aae20b41988c750c0231ea0e7c1cf0a3d153e015801d004600a413c88310dca1b8c5d2443f887e207a22dc54d0a3e0e641ca853f08b62e4442085ef0a6d153628f85f50bf62e42250c51f0c4e0e641ca8d030c0217ec2f785371082319c22dc17d1042147c2a3885b0a2e20fa21fc49f094210fc41a41f183a6116a0dfc821105a06fc41f4025879a0074012802300520e543ee81f10b851506410884504fe20c228fc3c51a21116e1cc864882fb340c0be8b228897112c43e844b10f2150c43a444b8a9e15042a48876889319b421bcfc9101910461cc839503d905f6424817d07320e5420883970a3e159427584e5086e1b84225845b108e1b94224845310ce21b4434854d1482109443180a706420b9a22dc395109a213c2a690ae8897116c225886e8acf0b2c16d821c8acb2cbc28f443f872e0e54070843e8a3f2e440bec56702fa073e372802b003a008c0148ba482fb17a4313802302fa34ec83c8b8882fb20c40be85e90bea15942b3853f07320e54208862700560074011802910922104423883f0a3e0bb432687f70cf609bc41581cf10961b445d2c447106d07361cb8395174905f62b3853f104e07344188849105a06f40be88468c4f0f1431386031a23100c6814627872a2a741e290aa8a3f0e6431386310c52147c43b450d82461432565c2d31ae127760898aca8ab7050c4ee420785d2081a0f0c55b03c11e961c887a4888b047484f440f87d61112133c46b1a2107de13381f684f7103c13d4cf1822633c235cc6ed0d71017e000805e9b0733fc70844f9878e13e2286cd2f0a1935c61658fec991f0f24647498fa00e263a688c3d71f0d1ede27087b6804f060401346dd806a1b7254fc111153d2d861c88f648c7b17ac74c4429872e18f421441e583ca20aa523c4b702f529061cb80be8ac702441374517873218ec2b1851693df2f240888b8c90f704846544873948e2d823adc399072a16ec3ad486ba01631d2211c86b0c86108a42eca4110ba27bc12b8c2e90bb2ce41278b408aa7318c61c824d16a9153e43d855310e514f629e854f10f90ab617182ac90b72174410454f8a9e216a681c3951a22340a699c3a7151d34461ca8e609a1b3984681cda7151d33ee0b186a499df0fbc1124c458e6234847fb4459860e4082223c397072a211c22c8447102e39ac41a485d8a9e211a2a5c9391d1114f62a4854b10b907b60f6853c97e721042d5884a87fb136c1fe4bef905a0c6c4174b91872a2a72597c3c508012c8e1e284029597003c0058cff1a022b2a49dc465023a24ea56bc3d90bf63702565c15b1dd5291e08c8121172d290663589ef16b928fe1f9845f151516ce2e885b304aa0004699433786020cda23ec66708f9270e0ea89c280a317440288fe294770d4c1a88b6492570b8c0df82ac866715dc49540d38602034c07f42f586660bd251bc32b061d28ce235849894570f9476a4a1980b60e8a507cbf3012d282e6be8f668fbb170c0fa85c683e307c429d839900590ff61f487dd07f928062bd85e10b8526c620f8421136108961268b230aee0014000822519f6) (ReplayFast.packedGroup 6 0x11bc2bd80751dfe08f40a586ab0b4602a418b80a9058e0d3c15f833e81530cf419d82f3057d01d620d810d03e612e4305821900ce0f141f08bc518ea111c5548a8700ea29740b28a7f062a02a449e824d1286358c1ae817f11e101d620d8c75088e04340f984b90c16086403383c507c22f1418a80a9128201d44928115023629bc8338a6680eb050402c806700ea024c048853501b603841d281ba83e704342f385e10af6392436f81f285a70b4c16889588bcf106c2cfca91088f0edc2ac441b883640ec5478e6108370434033841b204e0f842bd8bc508da37342f08e49077e111a25cc2351bcd07ce0f9806707c22f1402c84b888371acc20d810d0b3e07cc6e6459f821a019c1f08bc500b212e46e641f380ce0f845e2857b101217840f9405f8ea61c9c02f41f38a5a12e40f985c4897314b450083a30cf212e220dd0270af6179c7248fd7021a019c1f08bc5204e15ec2f38e49046a167c20d84748dc70ed45ac46cd876e3062086c10d0d9a3052086c10d0d9a19b2228c3a10b89043622886e3021a1bdc2f0857b0a5a343c40483a104d51bde83b85e10af614b46878e491b36391c02d8ced1e711b8e366810d0bc215ec296880908a21b8c63086f703fa2a4237bc23f0b8a07a445d46e3821a17842bd8e490dbf41dc7eb44518f8604363668a910d9a1142047c10d0012023a36bc57b0bc239241ee83951ca6111a366c3b30d9a29d236aca7d04963f5454446cd87620ecc366851f00721acc52d83e9152e2024125806f0e1634046cd804501151b3635986c18f863732359d03b0d270ecc547417d808e05f2348c0031ad914d629a80908d1f32544028b928d1b119428e41dd8e22349c3a1870b0f1604b40b183f303ba3d3a345c163025e2d7c669873c8cf70024352466da0763242334c12f1d69077622081dc8ccb0ec457d44f9847e167220dc57b09f20e5220bc41b082d195e6c1870a898f00ec0d783070942026c263464d874e287231fc4690c7d19262698f448c831d0c76c428d96660a3231fc30712b518d63b3806e8c5b3b445ec4359874e2a445ec804d06b118ae1d390488c3304fc5b1451d825a428223acf3b0c3211d430a851c8b8b42442e24627899e3d12311cb4f01bd182e3058aab0c162a1c0ff8a768c1b109484388a08c1736046378203181d178e11c8ace852708ac10885ed052516be1128a7c866f069c0d583370529006e6a7801a8b5b0adc09d8e448b5708945c343759272348431f41a582860dd40d2456580363ac21bdd0891a750dce2108c2c859b09942f681f704222ac41bd837305da0b32223c3dd0bc6111a2b1c4651f65155e2bc85b88a9f055c760454d88de0e522a4c2331c45150e5098a7c841b083410a82cc8a8317b413282ed0d2914f62778fae871f3bec1c7453785562312299cd7f1bf61a245228135209d14a64028b9a8a4b0c14644451f8766294228cca8d1b85145e08e88988a230f4431144c78dee0f0475d44bf94ea141c54c44a78c063582250c11b013606bc18386f30e662342224c4e3089111f60a3803d136e2a12231c69f0aaa273a22dcc7f1f063102226c5f11bd90f46239858307290b7e1fb8a9c85b308e42d6402988c600a2151c2df05b205dc263428d87ba15ec2f0828d079a39241518e5307a1112e3988d21204111262358db907be019c1cb8583028e26c428844478af62c92178c57b0bc23924178443f87be019c1cb44378e061c94057442f8d12136c76387a91bf635fc36042e98bd224ca103c2e90eae081a214c6891ba5108e1278cc88823045457043d59cce29821e8c6ab0b35098e1318293052e0dcc123401d803a1c32069c01d01a5036e00e80da83df00740f743cd803a34921e2c01d20c90efe00e85328733007459d4397803a37e205cc01d01710e5600e83d4839700740e5402d803a00b21c7c7a71d490a8e00e85e107ba34941e882a286df2d9402a836102f50d2e50988e51fc5088e183846902ca2d3438c87311a42088c08641c580260efc3aa81c48447003c111434786ba359c139434580fa2a72196c3070136232a18ac67f06290c8675f8f8286371f8c7b442f5842a3fea178c01d0af60f8469285e107a22c9a176c6571fd501f640580170bda3ffc03e83c91c910a362bd85f91bea3924294828c85cf03c45ba42cd9846283a15dc46b097d0a8e11f8dd881a304dc068428d803a15ec03483dd13c60d1a0f8c2571f2a284a0f2c24f03fa26120f0c2571c9907460b283f302421a92059c4651b6502be0598003015d014e02983ef157a000c58441cf803a0d7c0f74029864200a20e6c5cd18f506fe1c186ee8317176c51e40bf8c5202fa0c1cbb51cce2f020bec12d19f500ae217802a8183324c1d68a92817f0bb432687eb1e5d00ae0298eca805318d415686fd0d1500966be8f3680470c1c682401d803a030405f83cd07320e5c36d86d70d92062c01185230b860094176802b0542191401481bf108a212c5f9834502fa0dbc18c81cd0d1e189433286b3102a1fec413818303e1073616689e914860aec1088ff103a615aa0dfc523073214fc29e844b03a214720bec79110221e543fd818b068a00941768023017e007436d864d0c1618b435985ab02f900a601580bf003a1b6c06080288057007405f86c91096009401185230316007405f86c90db60d140158827039e)) (q (ReplayFast.packedGroup 6 0x72c065834d044a0ecc1d385dd14d62a245478ea30f5a365c73188f684830d3406581cb03a6089454882411ce2167c1a18fbf075a1f0c6484343986e39c460a81fd03ca0ccc652824b1cbe0cee02c852d0fde0e8c2e483611f0109065ec8c750c9230da112ca2906b22f6433c8b950e321cc464641d38196072c0a083df068628a44b084ff0481072e0e5851f069a072c0e98359044a01644d187b2844b0e9c1f28ff3151e135431141d386b6072a027cd970876340402741cb81960d345488af51b7e1c443a181cb1bba2f620e5c22515222bd46df871308761c2c4fb89fb09de0cec2a986a307061bac3578c370aee3d2464881cb194a07ac1f885b883971a8c27783830dd6050c03486bd0d6e0c5c2de895506721fd40e981ca8aa711a45488af51b7e1c2c67f87130df231d408f8c3710d63a4a19dc4ef15222bd46df87130df2154c0a1833a8aa7305461b886b1ff114f67ac89f286b317741ac435b8bba032c29e834c86b305e40f988b286771a8c1c186eb04860d6c19d42f389a63dfa065c0cb1ce50b0e5258b9c83c7000466040cb869a0bcc06585dd0586078c2ee83a7192630e42a985e706b22d543d98eb3061e182463b45e78bba305c19981fd1525154e1258e0f0aa50b0e06582c30bce0d3422f80cb099a17741f282f31d4a1ea46fd866c8d8b0ed461e466d90863acc66b85631861179e06585e70585152610c81030a9118b62b18c7e8bcf0d3422f80cb099a17741f282f3074e3a943d487ad0f4e35fc3a68d211b2e1e2c31685e70ac2296c59b8b39006a07f40d7879704e20a2c64481c1168a1a0c1b18305055204fc19c45e78bce30d2316c0cb069a13342c48569876629f22a4ca750ad22a5a1acc4d10b11032e179834d193a1b141ac86c917b2133c61b85770cda1b2c06581eb0c59032e02c8a9117b23274267803f09e603cc2a48c75046e242407d8145056e032a365cc9d17b230dc2bb84cf1942176c316c38918ea08dc31646c99d6631d40918c370642021470787b30496055c3ae43598d8a2a4464e82f3069a30542cf86c9186e15dc0d7835919221f0c65281eb03c90d665488bd903fa00d422f839107d601347bc8f030f021bcc63a87010e9602641ac81c903822e5407182a920b51b260fe803508be30dc2bb81af075a324470787b300b241e41258157155a1d7c3b0874f0e6a070406f82a9172a00f409c80cb194a07ac5c483f110b23ed2065c52d01960e8a362ca91193a0d345a98047147e30da359c179114d18b6279896286ab1bbc1aa86e685e71acc179834d205a17741d3862d19251ace179834d15ea32745488c911b7e1c2c7818577186d18b675287a9127212a6090807085e70bcc2ee834d07ca12a457b845f1d4a1ea42f38ade89530d3417983e509522a4c01889d6895317741f284cd08be3a944e987a9000e00c466b8a7c801b12a400642f3869a0bcc2cf8af51522089460a805903fa1f0c0f58e311a69167e10c81031942305418dc5db0ad10bce1a682f3044a1ecc57a8c9d15222f640ab862d025a2382179c34d05e6089657a8b5307e6089461b42f38b3e0d3402c8af5193a0bcc037845f0e22349c2658a4b01a22e5463a8041056e04ec06583a30a4614b465281eb063630da340c3f302f919e65488b5316d62f6232ec0591c5e3f147d6863688a314b4228417d806205f2254c7c909523342311c03113a518567368fb90fdd10f6628843c8bcf210c66b45e3826638822f0c75d06411716311861c8b7b1bbc3758eed0d6e26e218dc3f121720c6a065c0dd0e5e032a2dbc24d066516ce09b8d2901a106fe27786a3037d15ae30a90928acf159c0bd45698a0e253a2a4c36b136511fe22f84cb0d1211fa299c45f0a3913fe277814307061a8c7f281ab0dde0c0c07f41ed8ad207b42b844b98a661c621e2c3c90b890076210841f00390d361e28c9e858717740f1c4f312a223ba027c5d10aea09541fa89990b6633043e487e519a23b0c2db81e31d3a013c1a682c2895b158c2278484894302c4239cc33090911c601b90a2888f3344390896e88670b5c07f405f806a017a20dc1f715c50f2e12783751c050f161d98a9486cb2fa45cf434f86ea1f8a19fcf5b04663d4a130c6d51c1d097e2a4826104be39dc571405f855611a425083070236234439b805f0e650cf613788da86270ecc54d430b876a32da179c03115210bc61ee83cf08de11b4754859a83773e940dd428d85e20a3216dc1130d2d0a867a182a085a7144c2f141f785a207da15fc471180504362c1810c818b010406242a182920c2a14dc2e30535084e1c589de83ef0b6c25641df87ea321a03ad03b00ea0dda06dcff317c901d603a857b02fe20242f0852d1a1e07dc06d82a105a241a43e1826a81b717842bd852d1a1e28047248513101213fc36486c50d9616f406d821303be10cc50c41f7a0ee05fc2968a010d7605fc2f0857b00ea144c2cd83cb1d0214b4500829d1a1e392427f86b708a2072e296805903ee0e8c06e81cb0ad6198432e82e1086618920f9c1f316ae056c5ee41f382ca0574596405b8742016a0ddc3131d5a35420bfcdcd0b3d0436239868081b71bbc35b8b2a81530d9463a405b9e7a016c1cf407580ea106c3364075821a0f84033857b178a07cc1e2846d097201d42f0852d1a1e0b4c36b4075821a07cc03383e1178a) (ReplayFast.packedGroup 6 0xe6c7668e0f0f6631046598ea10496055c266816b1d9e3e14190876118fe1cd47c780df173d05ae7668c410f66186411a8b6318fe0c3c0ce816a836f06dc1d3822105260e9c26d822d1a922afc087825f1d9e076403e8c9b0f66055c22280f3173e06440a2873f1bf618b20ecc3a7045a00fc3548ecd1c1e083c025851b0ec60762149cbe31d9a3fca12fcd49045a0e9c767825f00fa31046598be31d4215dc22f828f18fe3a2c83d87b0851f3e3c1b2425f87ee2a74766830a836f0ea40db8221983a3b3460941b78a7a3524759822d1d9e0a3c64d8c7f188239ec75083208157147c05583f720ee0ecc53a81b714b6088454d8223807201bc38986f90a85088653a83a7151e25e41fb80751bee1c4c6c68fd7153229d454b85d90a0e344c53e41b7874e2a3c0db8a9b1bee1c4c37c8bf71c1d06de1d38220815702ac1fb907704be147c1d98a89026e0a4c52d83e9036e29ac1118a9b06762a641ab8dd51d8e2a5c2e58211053a0a7c36c855084470e9c5478a8912f20fdc03a8a99085e176418941b787660a4c52d83e91512010417c8a9b06762a6411783b1152e0e2c2fe82110a260a446ec81b7049609d453e817104462a521abcb130f510cee2ba85cf1b550be654483f700ea0be2149c3b3074e2a3c3d9826102ae1a4212fc51f01560a4c12f43139fae2a5a166c0f316e5097e18983b314ca2a2401b890b0c06097c1668a9886270fdc1d98a891536296c03a83e905f32a6416fc32114f90a4e0558292859b08442a882f920d10a4e1d383b314ca2a3c01b826084bf173c74f42219d9a2a3a055c0ab07ee41dc110825f0526294456f8abb008e0b3457f82571cb634043d38dd520062bea166c293157629441fb822100ea200c57e429384420a4c1668a7d0cf2404448542cd87ce04b426d8dc500621c2c79f83b51a020c4c2e7906b15de092c70e8c3e85270fdc11083b314b62a6c1f4807515323c4c2ec835a84bf0fdc83b80ab04420e9c12f8adf15e60a4c57f83e7004e15e457e901115f637543d381171f7a237a149c3a715e608840c082650cca0b342f6833a84bf0fdc83b80ab0442097c01383f71b9a4044739425f844204b426d83a7056e01041d98a8f15360164132809702ae01c4385871119fe1d0c693819101c63dec6fe8e36844308ac1108a5115a23d741bf90230cea0d5c16f904a844308841c78a6b17822cb41498be313362f84808825e85272cb41f48a6b00620fdc03a8be10aee0ed43d0829317bd0e3e1158f5d06fe1a0c81183050cea0d5c16f83b314fa2a5c090838f13c22a621c7c57717aa17640028dac85bf08ac1088ff484430e9c115822114d62a3c7ae837f204619d41c74221856e08ac018822105be097c808894717c2140471e806e85bf08ac7ae837f204619d41c7900305bd0e3e1ab8e0e84430e9c1108be304ca0e042f88ab10422097e1da8bde844314f41158f5d06fe408c147867506ae383c64d40ab8a3e11dc12f8181158a0fdc055822114ca2e1c33683b5004e2e6c3248b9c84430f9c75385d30b9e08821add003152d0c4e8018b5884430ecc54c8649152d02ae055822107ee265c49c87a90626296c53e8a9b07d201d4763867f1532176454b431387ee0d6c5ae8b3900ea0c4c371435b89b603b46658363132e24e43d4870f0e0a1c2c6808037008e0fa483580651d8e092c55c40ab88ee060456284db074e08ac0a780ab04430ecc53240ab932e1c2c387871119fe1c9c69380ab04ca02cc0ab87ef186a00dc04b80450136234c428892904421bca055c037153603b404d8f5f199602ac34187aa84bf147c11583f720ee097c1ad83e70a320e3c33d451988ee21cc5f08bc116ea053c407846510a2337c385438f874e08ac28c8b9d17262e1c2bb85cf1cf620941c78b988a33400c4cb89390f520e9c28c85d3076a3a945478e7b152914661d38519192d0d6e1d3822b06b6153c5c98ecd173d153e2a78ff317c601641328465180a1c522a7c3a70a7a0a3c1d38c9b0a33153c3d9435b84be15a411584770d6e1af45ce8b9f164229942bb804707d200c40e8835b076a1e845cc81571736092c2f685188d7b19fc6e646b790e6053c44c467f932e1c2c680822b04220c4c54d8b5d20d6092c7fa467b8ad20ecc33cca5b13362a62149c24b05250c4e4cb870b1a021c4c37c829304960ecc52d8a991a12396a12fc47710e60c4c33c825f0ad119e653583b517be1926350829c84bf097c324866d964235ac532464988ca3f7c4cb425f874e14f42fe825e8c6f19fc1ca431387ee01d418946238bd2074a0b2ccdf1585023e2348165011d182618e8ee68bcf1a244b98a44809f013c03745bd811a16e6126825515c9167e47880dd0c6d013e389804f0e15154e0ff8d3e8a9328b403844ff806e04c4698433d90ba0cf2256ccdf0faa09c21b0c24d04aa315a1adc1211ada000c33d435988ca12b2191c323050d0d0e04d8eb684171a7c178820a83c709541fa857906ea1e8438c81e286670d548304241923e2402112c1cb18c1074e0e980cb0395074e0658c6083970ecc54240cb9ce6032c1a681cb03a608941208343074e17741f2833309aa3a8c3d687a708761e2c1d98e71151e15247b98059085a0e8c291852d14fa3da454d43339ce217747f98a6b176a07f45e08d4503ca0ccc5ef8be304960cea1a1c24103a6))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c1d9842e87cb0f94017442f805e0fdc03a83e594b6294454d834f83c629f2149c2931d910cfe0d78e0085270ecc1498d49005e0fdc03a8a9b0bae0f9c53a833f14f90a4e01783b307ca016452b8a83069e2ad46cd829287cb0fdc03a802f14a22a6c53e834f869e0f92192c0f3064910a65ba85c11dfe2f321f2c3e70bae41c21dac0450f790cfe5a587e8864b03c45be431399da129a114cd9b1b990416183815b08961c646a3800b0012041411442bd88d60a8c27082bb1bae17c435d8435086205dc34d82bc84eb09d416b80ff208d0af61a986ea84c310c429689c8841f32f429a420da13a138c2358db9036e1eda0e7c655039d07862fc8f0a833b15dc0ce41cb84ca016425e87ee805f00bc0e541b787be019c1cb85810282138c64784310575022607d8884805f02241d98a93041e0f7c017865b14fa38945148a75151229940db8a9b1d9a202c5478045041906de71283df0cb629d40db8a95145229945448ebd14f906de53e8a891452299415581af1dc210fc5358573024e0c1c04d8325045100be6e683b314b6083c0448a9307ee078403a85ed153200bc5358a7d04c22a540b181b714ea08b47388a89037605e4183893e836f296c13083f700ea2a640178a7d145229941f48a5b14d62a540b1857702f2124456981b7151109861fb8075153200bc5358a7d145229942f680fb01de098453a822d1ce22a240dd83b484c30fdc03a8a99005e29ac1d38a8f14fa28a4532852d07ca0fdc03a8a990e7e34841308f84805f0f7c71283291a962a2432d802f14ca29d453e81af05560c1c04d811b19121d7c3b087270e6a02c46ba8415213a2a520f0c3b314b60224549820f15360c4c53582bd03c22a6434f829d07fa29d20f0ca5b062629ac54a816309aa3a6c3d38d0103c229f215ec3b314b60224549820f15360c4c53583df00ce11ac1ca84dd067e2a6423e8a7d04ae10a453a8e7116d241a414e8a891f4a191415e848d060e40644b34429862629ac1feca7d0697056c5e9433f862629ac26e83df1d361ebc3a0833f14ea08b439c8dcf021e3cd4532433f862629ac26e8e9b0f5234842a1431387be36ec71281411a962a64544865b14ca29d453e811b0136284c1a587610d061cd43a38d751529083e1d98d330766242c1d983f720ee0224549820f07660fdc83b89791fad0986125844c841f373454d8313153210bc1fe8a5100720cfc532820f14d601b409287130e221be43a18bf71e221fba107c20f04c10cfe5288a7d00720ff44bc842914d612c41858a9515120cfc7a8431395360ff41fb8027062629aa222cd55073d0ff65288a5b07ce0ff453e857904ae21c4217cf3314e910a64bc841b827a273a1fec67914f90c2e18585a887cb056c82c43e3813600ec155811b1aea1ccc393877e81173c0404543b5860e24121d8c3151f4a39ba1d4c11502b6351c6228718871f1b745989044857f0afc285436582b60d6e5d38c8086af00d40198b7e867f01a41df84311cd90cee0a1837f09c63642189c4ef0716180c02c8e7b1eb63d54330866e8617342c82240898112072a0cec11708ca067217cccbd00b23d64034826d059207d41d180dd03dd074e2e581d2853f0484232829e85eb24e43988f911b790a7e2bc83071d7e4202149c3b115650a3e2bc88e284bf19f431b42219b4a012a10dc21b1a85083e2fc833e841b0e44263419d833a10a20eccf7b18662db2055d00d00c902261fb9077015602241f383b30442097c53e857903b22a64106820e83b329f419081d91512092c75c80171a75097e05580890766088453e8a5b07ce15e412b81d915323524107c61914ea083c54441d988ca0c8454482311d6604fc7c78a7514ca06bc08e81d884430f9c1fb8a6b044240ec53e8a8f0af21ecc0ab811711be1ec41478a990b4a00f412f428f87ee40ec54787b302ae0f9c53e857914d6045c46f87b109b6158c5448f8f04bf24ec532422194fa29ac52d83e70af211940ad811703c21c643988d370022041a107c4650af2411437c8ebf0ef908366a4822d033e28347b0841b070a39d20ecc851144505ae08e8b20811302ac1fb907702d60ecc54d8a5b00ea0fa454c808903b20b7c54441d9846204fc7c7851714c9022652d8a6b074e2a3c1fb807515320ff404485d9008a366c54b41b78462215a0cec3071eed05d608e898a82d70fdc0b58a9b14fa01d44058ecd15320114547839107c605d453a86fb1f0629947c78a8882eb3b341fb822d068905ae1fb81b702d60a4c1d3853d033a076464d8c35041e1fcc13280931a8a055c0ba8c23192e17b4106811705ea0a5c63983630d12289419041d989b63b3470787b31882092c0ab8465022e076465c85a5007a2e7c774890083b315dc674873f1b9506761d3853d07ee067464d8c35041e351464b8fff046207620cec29309b606f47668c411966067465c82350b4a00f45cf828f01da14dc63f419d9966117c0d78e0f04963a8423b83f70aee288c279883882d706dc0b58d1f1cf6365464d8017008a0e441f18eb908b608820b5c1b707ee05ac0ce83ad041d08866208cb90c32419c63f84c7173d083e64d80751d9d06760b5819d1016099400b8eb903b20e441f1820f0d2a17b4176420f8d8a35147c18c7a83b330d464a8c7307ca0c820cecc9b18823a841c8804d08b61bec7c78b9e82d7) (q (ReplayFast.packedGroup 6 0xfa45da46fd95a20ff637e908d07f91bf63a584bd0dfa09541fa8db1054a2a5a3a5c74b0ecf2a141db8c66838b0eb45d140078baa07fc1fa8507212a001c0e247638c0a28823aeca4b195d1d6e1d68c208eb30edc65447578bee2bea3a5cfd907f91d061db8afa8b2315d401a83f50a0e17341018591038a33821acc68906b10ff621783fd0a2d1c861d68b808daf03c438b428f8a2e0a3c1fec4b3087d0a3e28b83f5051e150a027cbc917c227144e0804e87d30fd41f443f79406013c65a43d587b201d2140c36b05010d1e0ef86e3019a1d041a390ad07aa0ff4079871707ed0ff60668741068e0ff41ead0ad07ea29d40798c0d04aa2b6434b8c1102b61c7c77f843b183617443e48d170d5e0d8c36b43478e820fd40c080fb0e961c843ab834701e61c5c5c6818113de1cca1a3c18101f62a141a3815b19a21c6469083d4868f09540a585a701de06040ad811111ea0d1c47c475787ea29d45bf875582221cca390c741030203ec3a587210eaa03cc38b875718b91c5e01a804703fa1c5a3abcb8d07ea049c399c0f30e662dc23aaca890eaa03bc34b8a848eab056c5e98a608e431c84606869718211d2e0c0860507fe05e43a580f30e9b07cc440474b94ca03bc3a3c15b11011d061fa8a290e5e17742178b7102221cce22783648e5f03cc07785be8e4303cc0778a5e8e0309540c0817903e6390c2e8860111651bde18c818102b622a450588d4819b03341f2c3e516b21c341f2c17f1d1e0f947388a9718ce31ec079869786d6056c08a869687cb0f940bf43a7874e29f21f2ce7107c904161fa8c5d18d230bc2ba810487cb3a3c39783f504aa17541db83e515111a5e4be8cd08527134c34b40cd8e421c041498c1918ce03341a58a8085271bdc39783b705251cbe1db8a848e432d64386c3b714b51c06856817e8dfb306437bc3b714e91b8e3718af68ddb095c64541878bf6061a170cacb05c11b8e3eb84a08dbf17dc25e4105822a041236bc6a30dad123626f8a32819b011c56c80f3006a07f406641df83be2f6c24681df211a116a36ec3ad1925077e24681df1b0e129a36ccbb514d6227c5f046d78c02400234dd03d17ad077e24686d71c2e077c0a085d920ee273a349c6930d36273a0efcd0d1ce617f4217804703be089456c87191a42227c28b8e710d2210e62e0843e83bf0f7c194865b1a9610fc00b8517035e10e435b81de8daf385c25046d581522942365c5171d7a10fa054c3ad15e5003600680a88c17003430546c9801a21aa362c00d12a51b0600688ae8d7b00347b146b7801a392a354c00d14691a6e006897e8d2b00346724693801a260a348c00d18e919fe0068bf88cfb00344e5467b801a295233cc00d15a919d60068c288cdf0034629466d801a3372332c00d18e119560068b0a8c93003466a4645801a2c32321c00d155118de00689f48c5b00344fc45fd801a2d4a2eec00d1729176600689fa8baf00345c545d3801a2eb22e7c00d175516fe0068a668b5300345bc4589801a32922c0c00d155d15ce0068c6c8ad300345e54551801a2fc22a7c00d19b5151e0068bf48a87003453f453d801a313229bc00d188514be0068c4e8a4f00345d0451f801a2c0228dc00d197514660068a868a2f003460a450b801a309a27ac00d181d138e0068a7689bb00345dc44db801a302226bc00d184913560068b8289a3003456e44cd801a30aa258c00d16dd12362588ca9091a12c6258844a898f0edc535420b8bf6082a25ecafb076e2942258ce1702fd129e0068bd88943003457a421b891a32a20d0ce8f16c617fc691823503420a6410d8294891b0edc549447d8c0e3cc222dc00d1939112e5358445876e2f7a21fc00d186d10e60a083df213a1d1c3218444885f003454842d98a260b62214cebd18b9102e2148bc087ef0d2c61743e9851e2f0219bc38b1ac21bb419b43e78d3626c424943e586d641721dac23120090ece20e9040874f23dc68a876884530e9c56f41f187be196a0ebc15b1fa506e62f88d60836f1a7c277849280a31a2415584650076026c20e84a0805f3b443d0800515d500361d98d33076607c4017805114b60fa400685af14a100361d9800d152a13441da400d87ee06e41d9800d12ee25e40db41b9876629ac0288a5b005e07c453e84dd0b11014602c8229001b0ecc0f8802f0bba2a6c1f38051152a06e452d800d145506e602c83b300a22a541fb839f037229ac27781d714a213441d98051152a2a6c1f381f10aea00bc74d89d30f4e001c7a541d79bd205a413d84390816384a0dcc3b300a22a5426a81f1005e2a6c1f385dd1d460e6c0dc405187662a6c1fb81d7099210fc21783e507be050451986830766296c017897500a207c2217c3b3085e075a21fc1d7076639ec217c4dd14d5075e1d981f10736075c54d43f787662a4c26b83b5876607c401783b514b6162453e43b587660e6c1da86c115350ed61d981f103af0f9c74d81b98f521eb46bf8d211b2e10ec0dc8a7c801b1eb43d3843b1a0200320dcc1f1005e17741278d851cce3da4142854704e1006e11b852f028a0adc0dc801b03ad0e9e6bf8d21087609c668982710c62108c7b481b109ea149a0f8c3a70d260ecc0f88a98867f16fc1ca429383fe0cfc53e41f1885e352414983b307ee01d40178a5b153629d453e85d707d21fa41da81f0885f) (ReplayFast.packedGroup 6 0x14000808a844705d41118a748697145c1a5843e869f168c1b98596845305d403583e9000e08a425385ff069e2f7c108829d853a2654702434f876e082a114c175000e082c0188be111d62f02105c00714d5074620e85dc82eb0744856817507ea082c07981cd045207441a7822d1b9e116a1a7c083068e116a114c175041603cc00380fb045211dc144c425207e1772114c175041607441fa808308b60f7c1a38739021e1ccc2ee420b800e129a0f1c3ad0a4d0746371817507ea074407981cd89b207320e8c00715a1073608b836482eb10bc8568a50811f10747324007811e020c00383f50b4e217415281748343078c1124175800e0824047cfd9011d04665648aa2811f001c0478031008e046411481d10699023e7ec842e800f001c0d081cd011e05d46a48ae705121d5a0bac5a70342020c00381cd04de023c0ba85f704320d5a0bac1190416132c0e6818101061bf476e8477084a169c0d0826f011e422c0ba8257069d05d60ba8b8486af09543d3408f800e023c6a48a50811f082c0d08007039a060437e8ca31dba0d5c1f18a75011e2a221f1ca7b14e20f8c530435794e6298c2148a78811f399c37c871f0ec21cd412a8307011d0d3e27889688417169c0d0808303021bf40e682291dba046423b842504de2e6442e8ed2839b001c10581cc866f18742e941cd885e0684250800720ce1b5c11241a1800e07340d08e8f0dbd068600381cd0302020c2d386fd1e3a068210dc3ad1725073600381cd0417352425041cd800e08a4250861920ce1a442ee86cb0699046600383370bee060404181df066e046410d800700d60ff409e81cd076e2814504820a839b04f4003806b07fa25dc4bc820a82330cdc003811909e23812098ca85075a317a08cc5a70106001c0c081df00d60ff419b81cd1fb2217410d826f02320edc5a38b9a823329f45328131151208e40a181191251073619b80070452329c54a84ed076e073219bc1810106077c003845b0bb241dc21783b70ab20cdc20d85dc866f08a45a3834c839b381465740078ede08a40c08083039a01ac76e81df000e2a6465881751739001e0418181039a01ac0ef84770ede3b7411483f50b4e10940038f1d066e19ac137885d069e3b4c25c434f88ee109454a8a8514ca29d453e845f083a21847da43378106060403581df1dba08a41fa85a7066e011c1a7845f09960d5c787810f04de21743d58c5d151630c21abc57507ea0d5c25c87750f5112e65bf889f17190d3e63c8c651732174456c841d09710cde2ba8a9515122a14532845f099617442c84007810606040e6806b03be11dc3b78edd084a08a42d38337069e19ac10c826f10ba001c3d38c0d2116319c1018944800f2a5454b8a8514ea117c003434f8106060403581df1dba08a42d385af0bce117c265834f1e1e043c137885d0f5631ec1448c5c8f57117c23b84250aea1a2424187b90f62363477d907f211621821a7c34f0f53263460845e7995e0a2463245af8aea2a5454b8a89150a299422f84cb0baa164620e85e68b0b04fc1188e18869f0d5c2ba83f50d121dd45bf8591173507360e6822919622bf454c876f0f5232ac018804703a107360e6833707ea0d3c01888eb185e0fde12a82a4869f0fd42d78a84839b0cdc0e685750302020c3b7822907ea077c57c8a5115ce117c2658ad90ba21c6427886010b090cde7ec876e839b073425e820900620fdc4758c2e84130d3c54241cd81060ff43b785a7039a08ac13b81d509e2181c7f783371fb604ec10441cd897a1dbc3d582290f5a132c22f84f10c0e23bc2d981cc8f5b15d4657905518f11eae3b78e1704351ea60cf86328edf020c0c0876f00d6077c11487a9069a39cc2178225008e28fc21f47a98ede10bc7398083030201ac0ef83f50f523e3c3d086908f53020c0c0806b03be08a41a681750bb91dbe73984a1085e00c4475843e845308a43b8876e8f4f360445e476f8ede08a43d387a91dfe41bc21786d78bba1b5c28b47a98f4e1a442178ad90e32348421c454381363adc2a147a78ede08a483387a70c3208923d3c2290106060403581df0bba10bc30e872319fe1b24469476f84521dc43b78083030208a403581df093e10bc7398ad90e321c7c6bf8d97087641fc12a85750ba21f242c78ec31af20a1a3b7c2290ee210bc3d38225045204fc041818100d6077c23b83f51ce63e3c2ba85dd084a1074232861d023a1c8c429876e8f4f1a440418181045201ac0ef83f51ce61e86190843e8f3b141c01a82031ef90e6e2ba8f2084530604114839b04aa0fd4152834e8f370edc61e4131806e04c40398fcf0e150fde01883b7140e0fda1cdc18104520e6c3cd84e707ea020c2d38efd150a217415241e383c610fa3cdc181045210bc13ac03104ea01ba138c5d104e11e0603a8622811f0fcc0474459823e1162231c4ef08c506de1ee81b6819709dc06543d587aa34f2169c3d505a507de16481f68eff3c5403a43cd87aa0f323b1cd0700e917962f2807488c717d4231439b82fe3f643b342758e163404577843e84530fa413a84bd0daa12842738e05073614fc0de83f514a22bf456c85d10e3208a438f4275897a2b9c3b184a08413082480c8274866f13c430383368eeb10740788689026a12143d887b50ede1c9c00880ac8e970eb45e146ed87ea1bb21f4c3fd0dfa))) (q (q (ReplayFast.packedGroup 6 0x3647a380c48167056c0b080b314c9013e105802f0be6044c041804f07ae088c4bb8a75007237dc584870b151e1f841238a9502062a5c25f883d0579013e0ad8053048e095402780b381662a4a029c257151e014c54942578062075c58484d91925013e0ad811304aa29d45498a97007237dc26c846505ea39fc25f87130e161cfc027425583ae13643ac42478be6056c089852d1b360114038870b1a021f84043824b1b6e1724111863d152908a684781d684472f3c0ebc11301e600c46ac81d6809f1a1c3a9804e841700bc0028a9b02260014079803100e61c443a181d7076e136465b8d87195908261dc8db3173d081e04c8415018907361eb8f0482c305841d683b718c627f44ff8ca91fae324a0b0c1bd02c20eb45c689bf137a2e4c1db8fd71735071e6ad807083430c940778a68832703cc8144161825a1364077806d083a1ad438887431a4e065c0c883b3090e0b8c15681611aed05d60ad82f50e7e075a027c12d19fe00e40ad8ec513ba064c3e581c6805f00bc0bf9077044a10bc1088005006216242ec87f50bda01bc3858d0d1a0214b45538b6b0ade15b41a6863b04c210c46ef402f82fe41dc112806b000a39cc2c485d9085e145c2f6804701e60eb46df83770e261c2c387852d0df23404382843f1f0a2dac0e483a104960d340fc826305c20a5c17f856e800f0eac2a34005800e0014105400781060734035802f000e11dc6a48346805f073403581a102ea020c027800708ee03341a38e71198e1c02003c04f04aa05d4002802f000e020c10480ef0b4e081c549417d952605f454a420982ea0014532420788ee107421288d701fa2232100c4d912e105f620e812901de2ebc00080ef16cd03f680d827305ae0b1c07e4175809e05d40be82010106001401785a7152e17542fd833c840305f42fb817482fb05d4041817d00d6080422d8987068d0806027817502fa3bfc348836b04aa13643344175800a2a640d081cd07b6013c00281750c5e174412a83a7151105d610081cd00d600140ba8a928403013c12a802f0b4e020c137882902b6119422341cd800a00bc1048a5083430014217417d805e0684250410584de3a5a027c02f150a001601780070b4e020c002810503be11dc5e48255009e03ec5ba842501e21074137890c809f013c0038105005e2f2456c87191a42001456880a70815013e0038105005e2f2456c87190e4a35fc027800515a20f6c04181df17c21b6483f8bcd0c5e18745ba410581e6013c1fa808302fa041410081cd16d2043c103822304521ccc5cb42239dfe051c34b8c76839b04140798717000a0fd40ba81cd182d08060828ad90e3e365c027817d07b60fd410082070446091c7388a1b172e043c3994247809e03cc0be810515b21c7c6cb8201040e088c1fa86970eaa2e3a111c25507b6020c31782230453361c1f24223995641f463b4201820a2b6438f843b0e3234846bf80f30e2e0edc1d683f5183609c46034105809e0edc0178c670bee00bc0be8201040e318c7388104840f03cc1fa81cc8403011c0178c0d0dda30ba0bec3b7075a03cc0278005005e0fd457384bd15b21c5c2fb87190e3e2bf46bf8d21087609c456f4175810611dc1a3404f800e129c079802f000e00142d382250942095456c87170e3e145c6cb8d491ce63efc47b86911ce225741444005800a013c13a40058062011c4dd80048117067c2014005800a09d40178cc701e605f46324005800a022c027c02f000e00c41db804f0bee2f7a002c3b7011600bc00281751b8a1c2c68085f715b2319a0bac5f719510016017820118d200140ba42018062011c4dd4175805e30ba0afc6012011022e017800707ea022c1fb8568811700bc112845b21362b62017c02f1b32022a055c12500da058c32087108117022c217402f811605d411483f5152629f42bc8257005d022e05581750452011c01880f302be2bbc47587190e3624e438283b71b8a01940fc82011b321564739808b1e49080622d8cab1952181414e415f845205d40af83b7187a10fc302843f01e60ffc61d817d89a60b6a0afc3b7045203cc0ba8031008e02ac0de83f5187227544ec812d09b237141b2835b0e161c3c0b0815f1a021c143f8806504b2081a055c22301561e6c25986cc815708a4111817507ea02ac1a5860502fa080412384b313a2306c11981130e660a845bf424793b630fc089873304660a845c3420182ea08a41a58223040212cc5778c110a961c62100cc31025631541ff8c3a82fb0d2c018800500de1c2c1ff8d0116d630ea055c175044608a41fa8201051e18140be80ab09660f8c60b40ab81e600c40238c3f187208cc6e283650e161c3c1b18d010e0a02ac3f8417d82ea08a4147822307ea05f412385790966095c0178c16848f30fc73e8c3a840305d4111822901e600c4023806b04ee0fd42c3800506ae301c4ea89d9187201bc1528605025a0d94387824b04b2096c35283630e0a057c03281f904020a443a482470f2a35ea1f1c229044603cc0ba8031008e0fd46e283650e161c3c1b18d010e0a1fc457780650496302c0fc823305210d9607984d919950d5e0ba8229000a088c0798031008e0fd4152853d049613646e28ccb0e1e0d8c3828603156e01920bec17d18aa04ac63b428988b603ec144422f99f21e3a045c22f1ce500161fa825711d6) (ReplayFast.packedGroup 6 0x8e2538001804a00040118e7d009d00960128023009e020c0bc90ad010609bc0ad802a804b0004011804f0bf6008c00080251bfe013a012c023009e13ac012402b90ba22a2012c00504b632b465986811535008e3b180018002008c0178277004a0dac041826f10ba1bda012c00518fd00060158025016600040118053000a0234015806d09b202ac0eb8a9a815713640028a5901e6315444884e51635023608b8113162d0006000802500a600ac0118005010639a4779808d09b22c5c0ad8617089e02f4456408d82b613944584001800a008c02980ab02b6038c01780cb021e081c0c8873d00020934625836119a6316a000c73d1a021cfc49c808d010e0fcc0008ce70eca2c6a0b1c12d038d032e011805302b6020c0bc802f112a09dc041826f115216e4096836080db00146564025804600145cf80050046014c07780cb00a6008c0418025000a1094036815b1159032e212806d111902ae26984d919cd01b620e8cac80a700ac036805307ae052c1c34053805601b40a583d700a603ec00280230342020c0bc874680db00ac011808300da331c0bc80050292185c57f406d8046001465c8023000a032c5cf802f0056008c00280ef0156058c03680370e161c3c680872702b6082438a8b6d011a0f0420a827d133d058e011825a815700140118163015632ca0b1c005022203bc1498b1a8197008c0028b9f004600bc0778111019601b4388874302b6063a065c11101de056c0c7873f0e7a1cc46808d730b79014e351848c805700142c4802380460fe406540238056008c658802f00a631e4065817d07b6058c5d484c9187606746534023805e014c0158c7902ea32c461d8023192905d6041817d02ea05e40a3802f00a600ac06583db00ce087c63c83b102c6122c62c4163995e30ec2ed88ec805705d401580f300a600bc269816316d6315438e810f0e860eb40ca836b076e31cc10f8c7a82fb00bc029817d18f20dac015802f010605e40f98277115628bc0e6417d805600bc079805309a6058c5b587190e3a24e43a1819506d636fc574402b82fa00ac029802f04ee092454a808302c61aca015c02b02fb37bc065402b830a08a40298c7d005e0804655812f00562c1c0be8ccc805700ac1308b188453014c63e802f040232ac26c868b196106160658def005e014c0c282770106091453e817904b2229c67781631541061601781750082014c53e82770106093412288c31046167c6b1826b114e39a41a88885030a23220eec04704c5014e0298175019602ce1ed908280a700bc11480cb04ce0774059847704aa014c2f5824684ab136423b8255152e176c2f784e511dd07761148267025a01c40ee84d903ae2a52133c02f0452032c57e826709b209dc0418adf049a17bc35d84e51ad223641e481770955099e04184d902f2056c13388b10bde22cc2ed8afb0a5a100c56d8daf115a1b3c22988b484cf2be40158af28453032c1148af71526075c12a84c90bd6101a123c52d08062a9c12384068453032c0ba81490452331c041817903e6225408986d4845305d4065808302920f5c139815b0452044c4bb8979103222540bc846b04ce0f444d8427382920bbc10f84bc8403362406540d98ed60a12065c0cb02ea0804139845b1ce6136406c4273805e25742178517087e011c079826383fa0c240e4420188b6136425081d7085d05de3ee8d62819734340ba80cb010611ac15184e10576375c21a843102ee0b3c1ae82011b8617a40bf420188d60f4c1e4858307cd032e23b80cb09a60d32065c02f000a032c041815b02f222c437086db0dca1b4445a88b7115622e4314836b06ce38320bac17504021ddc131417584c608040ba802f07b62e64269816314ca011c0798b6b18aa1c6c38e810f0e0a1d0c0ca836b171e286c5bf81fd0391098e131820102ea36245cb84d909ca03ec82f8a6484c705d40178b9d158e2e641f985aa840305d42ee417d83ba3b420bac175084a08040be80ef01f6223420e8a93076e057c654420182ea03bc100845a84c32c5462c417d82ea03ec0778083084a05f40bc81f311fe1074653811118a9088e1d68c9482eb09841eb8d69010603ec07781790e9905861d6853682630f5c68d402f800a00bc635816102ea0f7c017813104c6089426f8ba8826305840ba802f0446051c131821f0261098e0178766844700bc5428c6513de31520bac223005f05d401790ad009d096e0028afe84b339445278a5304b2293210fc97b043d00be0b0802f1452096c130c42f0bba056c088873316e22f4448f8d7284b73d5c01741cd81e62202017c161005e0734250425987de0ea212bc5071ff9091e1e484b482c305841128161000a091c1ed8c6b0bde100a123c161044700bc573420b833a10fa103cba719b105860b08e73215a05840178afc82c305848568174832710745cc4175805e26440028aff13261b547eb84bc82c300bc250842f01e60a2422d84d908b63e3c06cc43f033a1a42027c0050b1100be0278c69009e00bc00280d907ae3c1465c40d9809e32ac059ca9909b204b46e287110e86064a027c02f009e2a140eb822909b20f5c631404f805e082c08985f3009e02cc1eb822300e21c2c3f083ff152902ce0ad811300d6014c05980d904aa2a4c26c846502ea2dec07182071ad903662f982110a5a2a9c6cd856f003e)) (q (ReplayFast.packedGroup 6 0x244c0bf86e50db61b4437084f30a7e243c48c891b122e127c05f41b98ba20a1c79782e482b701c40ed87128007000c0b384a71ce607ac2c4842f02b6257407341678372129c0b3800303a2109407d872f120e08f425041b982ce129c23284d91c7e17720b3c4a700063bfc0adc4a109b204b421780f31b8a1c443a183ad032204c67de8376800708943488003094e39cc21f81b90b11000e11284a700061a44097872f06d613640cb873f085e17742c4843f0066107409840b982b610ba04ac34d1eea10fa001c589094e000c250842f0d22025439f8d21076e02e4730415b8a2e0ddc0fe804d039102e602c80690ab210fc7338d190a2e06b45b4823b0a2602e2098c579049e071a001c2250d221624001843e8163116c098815b0162059c2178225094204fc75984250bba145c078841d03fa047447d87c1124d059e21782250b12081c739820102ce0adc75985750a3e2b7c232839107da1df40edc24f0ba236346cb86f918920a1468c850103b5080610382a700b239ec1004207807a12820b3ce730ba2039e28b81e5087d02c60ad81310302081c0ee8a990a3216042df8a4b0c8605bc4cb870f0e4e1c2c67f87131b2e292c2ba81330ba2363c01b8da3083a119404d895b01be3e9c05680b106922a3c07387ef02ce092c39d8285050e3594495420987e2237a103c13b0b120894739842f0aea07ac6df80311b5a1c4c34186f90706081c15b8339087e0c1470a4207885e089428b81fd1a6a0eb41258e0f06ed056e098815b194612820adc5890262056c4f0842f03bb00c40ee415b82b608920eec7650e1e18842ee415b8242145c58f843e826304c40ad41d7823e042c083831d02ae28442a4415b82b61a420e6c5750ba236aa0adc45b0b120894739907f0d121f543ed84650246349c7d3848306ee132c73d834c826304c46a4815b0941071e3928d21198602b20adc58902b610ba001c24f1d6e000c7ea415b8d2208946df87130df210e2098c5890d22071c09884d709a213d483384d501363adc26d4131839a04c40e6869102b6075c28c85430b7d075e3488161208a1d7c393861d03c5056e0e6906702b5073634881cd09ae134427a906709aa0d0c0eb41cd8d22073432a8e7b20ce19242e78ebd0a79073634881cd0cf639ec83386430b7e3af40eb41cd8d2207740e642019c1e41e417c41dd8af2128473d90671c1e092c556875f0e4e0cdc36585dc839b07340ebc0591cf63f1429787b30746175c1f884cb02ae1f120e6d06715bd071e348843f038e13d4271824f00623f520e3c30b0d2106e62e8907f1ee23e720d0c03107e2117c59e806f00262c720c2c8a5066a23ca0bbc0751ce505d6035812112d904e63488689087e1b2412e8320826b0eec190408b82ca2f02017c1411e1d008e1b58689064d00165428a751532040c54b82190bde0c6a000c08b0002008c0028601196e0edc54d40018002101c045400180460004002802e817b292c659408b800a008c2c4402f89e21622011c763005e008c05e83db011502f6739802f804600bc1ed8c850001020e7d283150729011e20e84730c3900be01786910002008c05e842f0106011c09c845b0d12145c6a5843f0f3a0c842ac83ef15820dda017c0010046011c05e842f010604e409a845b0a2e119421f81fd006a09340ee802f0b6e3e1422b84550b162d243b04139a0ee112209ac023008e00f40e38000808f020c2178047017a008c00081390d2205d483b85170bba08340fe80f10556116c0e48135083a10da0bac69102ea1a2428b85dd01e204d4155841d015e1c9c3da901c82eb0754106845a8273020c2178023000204e428b85dd01e2077421f4139827e04e4212845b0bba089420e8231030904e67128224810710bc02380bd0046019c000803f0372020c194845b0d22048c344843f0d9215dc0ba81a102ae1f543c384e90d76163c19384ab0b960d8c28840838046073405e80010272286c1e483c7037209dc041817702fd073621781b9017a008c0009077041a116c0e68691087e177409a861d03421c8a0e6c001004604fc738842508b608dc2ee841d030906e60118001044a08b40bf82110371071e75c8224834309347e741778bd21aec34e81771b85061608e892e82f3107423f40bd804605fc21787810bda061434880bd02f106160008047010608c41bf8eb3052a092c1a6843f0a2e1adc1f98577131102f67128a290d220d3421f80bd0bb905f62ac85070a2d05e622d834d087e0fcc1904175860e1f9a0adc62b0a3d04c6326851a81970edc2a740bd860e11a41f9809b023635d474a87370026403a055ca4b14c9008e01185ef1fba0002046ccb1058632aa027cfd909e2013a043c3c90805013e5d485eb07921142011c42f0942008c7398225006201bc3858d01008e000421f8cef049a0ddc59a8087069a055c0bf852d1429008e2ec800104ee07540bf8fd71a190006002800100462f8a017c1af1a723c34667402b83fe33d2012c5eb0a5a0e742e18e471621008e0128def00450096011804f0002020c0178ad117b600ac5ef805d17922f045eb80250c6a2c5401c8137176a0b4c5e6405d8bd614b46cd840300ba0f12017c001005e1a6c13b89c300db19647eb4053883a2dd2027c00500022f8c0178131004500be0008bdf00570004263402597922f045f08cef17ad) (ReplayFast.packedGroup 6 0xc1038077069a12847c785a514521a44739845b099e082a03bc003094201dc0418089044a3e3c03c86c9061e231a044c2f701071774253842f01da01dc0444079842a1ecc686407780f201dc2ee80030942085418a8225046208b434881730a2e0ae407c82ab058e354436488dc80f30854253800309420bdc1128235046208b473986910d9228a421f85170d52116c6c181af08ca1a241058787191210443b08189160901de253842f0bba03b410a8003094201a403c822504621a44093887f00ee020c364888880f3129c21785dd01da000c25080790466052c144431581f60bde00184a100f20514119427d80061282119c079094e09f400184a1041b10bc0cec4a70d220dac13b843f0d9206742c48f930af2170412785cb1f7e175469781e11ce615643b48683041a145c11d8e80833b1a4421f84a706d605dc119819d08b508ce0bb8691087e129c0a385dd01da063e6b78c450e7e063a03cc4a704fa000c25080790d2206ec17b8177087e1b2411983138aee1e5c23290a485ef129c34885891f2610fa0ddc4a70d220dac13b821500d210bc0dd8fbf1ce62da41f08517010610fc36481fd126e16c449241bb8b9606ec364889c80f3129c13e8003094210bc10a807903ae145c0fe80f302e6225c6c5887e84d705dc2c441d796d2286c73985df03d615645608d0c80f3129c13e81d700061284135823700f109ae1318e73085e145c01a82f7087e09ac2ac85e911490bde21780e70b11075e00181d7094109f600184a1021e045c119c45b03af0f7c17b41d18b0e074a08fc6f91a5e1c4c3b4832300e502c667f84691f8200440eb4003800610bc0188313023e129c0e8834d087e044c2bc807301621c2a0e8c313087e15e408f84a7022601ac1898215004e39cc81d83770b4e10bc01881d1049601cc3f787130e161c440ab86f919fe1d0c81086c90466026c2ee849b001908ce10a815700d60c4c08f84a7004e39cc0898e37020e116c22e83dd04fa1aac0a484930e5e389a098c011077a041a08fc313042a08cc739857502621a4408f8c470e160c541a68d9304963f3c21f431599fe08547e08f4900220ddc7de8bfa82630c4c1198e73042a169c217803106360d340988e5708b504c623483f10aea085409087650e163e9c09888de8467085418985a7085e00c418a831b069a08cc21f431b86760032119c42f00620c4c18a8e5708b61d94385846907e215e4119907a862b085434886c9023e10fc03987130e161be467f86731e4e092c0078d93021611a41a641d1885e00c40e88aed0a2d080e28b855902fa080c78343138b120c266868215009614b40bf41d183a208941848e73061701ac10a80270b12176483b8158861310bc03a843f06121a44185834d09fa0032185c8bf0e1633fc7cf4309842a0744112807520760ddc2ec90770612098c108804b03ee14e2184c0751f320032182c275087d0be6127843e82b709dc0ad41d184ee000a0adc5891f7e3e740e8815a800710bc10a83ad06ee3db40bf40018002000a177c0010e1905ae000816a85cb00044af42e1800226d216dc00113590b5e00089aa85a700045a142c380022ce215fc00113410af600089a48577000459b42ad80022aea153c00116410a9600084b0854700045a242a180022d7214ec00114b50a5e0008b288527000459f429180022d62147c00113390a0600089a884fb11ac7a042758a2e2c7c2c4400d80020032099c1330d8909ce35d862283ff2ec464641c388ca15dc2ed850703fe344c3ec87db0fbe1d3c69383690d5a070c241828b060a0aa43418363067109ae2ed855284cf1364077803b03b310740ec4247800211dc1234215800217f20b3cdc50e221d0c0b34159812609942f8844d1d9a37445b2877909f60a5c61182150a75027e6b68159013d098e000807500190986217834d1262177212ec6a1047a167212dc001165909660008b5684ab00045a8424d80022d6a124c0011681091e2d3800c845f00045aa42298c0219842b8421f8302077a108c61f0c26143c2ae420d83fa0a02104c391151d08063448797095a1f540098f9683c334b411340b98bba089407680b880e301c467c8e3883a30adc348419d89b206720cdc4d91ef501fe01c807e82d304dc244407f8a0e08bc039400d8bfa000e22d8003001a34340b48181033603ec39784d900b241e47ac907700fe0804348817f09e6180c0b98ced0769066e7c7869100ff05a403f84d9041639ca0b4c19b094e1ecc02c90791eb201fc0b481d11ce607843d9816920ee016483c8f5904121b020f0c46520ee0784348820982fe08c418941e186321a242428589087e1b243dd85750d59066e7c786911c1e092c3d9815700fe048c73985e1087d01fe68685a5007a109400c823507c241dc7ac807f0302136439780fb040205fc15f84f280ff169400b90790f663d641f0823500fe41dc253819b02d207840bf400d800600346864201884a0744489400d894210bc829800d094d071e26c8dc501e6157a0b3c4d91b950036006842f1ce6162425085750062048423280730e163e9c1bb8e7b0f660d340ab8208801b0034119907702fe34342fc8698801b1a44006842f094210fc018865700e5000e001845a817f148c84b40b19c9e00447e04003844a02c4001816701f6109473981eb094e074426c872f122a)))) (q (q (q (ReplayFast.packedGroup 6 0x3a3c15d825b1dba0a9c03c808104b60144151858504910206040825b1dba0a9a040c08101060aec151807900a30474028408380f2169c13b847704de096c76e813f054e05ac212885d083a24d2040c66b00fb0a8c03c907f0faa1434161407980d6077c1178d87019901de0f282c280db17946f2401180223eaa02fc06d006b0edc148402d84220d3c05185150731009e0c0801a804711dc006401b803600340118517004e128400d8589094e39c41ef865b044a00b411d8e731f7e10fc7c98690805b129c01384a10046145c73883df0cb6089401f805f082a373c040810f041a0982013c4a7004e0494217803100be105445f870f0e4e3c22013c42f1b7e17742538113005a009c112402d8e26365c0118517005a1a44253801b006a22640a4800c806b010411c8e7302b610fa013c02d0d22129c035801b0b12008c28b805f042a01a42ec9077004e39cc006841f084208441cc402d894e10bc10a812b20760ddc02c843f1d121c4c38586f919fe3f3c125809702ae116200dc1770046145c02f8415042a01a425385d920ee10bc21f8035003639c4250803100de1c4c38787110df21c9c3a180771e1217740a4841f0842010455280f31bb60eb41a68377072e0164247802d016e21fa016cfcd005a18940d68525021901de73881130941006e01a80230a2e129c22d801b025a04a4250895d0bb9006e01a80750046145c02f8415094e176483b821500ee08dc00d87f31f1e01f404982610c8e0aca00dc03f08b601d420a8079069a09843c08a27028a0adc317801b0132030c0f38d4c80f308942178237084a0edc0a2855903ae0ba203bc45b08ca017c20a84a70a3a128201ac0230a2e129c83b82150d2200d401c822506d601dc22d812f0d2205dc344843f0aee01d410a86c902720c8450b81e080ef00d410a90770046145c21f86910072129c112836b00be105403b80791452177203cc42f02ee029c076818f04c101de08a8690807308b47668344806b129c25080350d2210fc0bb842f1d121c2c67f830b1f3e0d3201ac42f094e1a4410a8075044a09141b588c914760bf2011c05f082a129c01c85dd0076008c250812500e61c3c39390a28047129c01c85dd004600d4112803b00ee10bc07681fd02ee01d40de805f082a01e40be8103043203ec48140798bba03b403c87030e4a2db203cc2150f8602e203bc42f087e1624733875f0e9e06f40fe80e71a72172c0f5850104ba39ca01cc0350046017c20a84a7007228a421f845b00ee1ee40cd40779dfe39cc11281af0ea61be47338cc90b12092c21782570ab209cc2f485c90a5a343201cc43f006a089401181bd00be105425384a1022609d403a824300ee052444c4035885e00d4011805f082a129c01c85dd01da04445b687230e5233fc3888079117e128203cce2500f2357c22d4039885e00d401181bd00be10542538f8f094200e403bc68d08b500e62508215085e044c45f87110e861c3c38287130ea601a42ec907701e60eb46ed8377069a11ac01c8589004e39cc1b983dd072900e610a842f02ee072c101402380be10542538691085e00e422d812f00460aac07680af0e4633fc6af80788047129c348803908b604bc01182250bba01dc25082070b4a10fc03c8e73035e055c3648c890ec21cd44d74077894e1a4401c845b025e10bc74487130e161be467f843f00ee04d40bb4077801a00e62178691094e00e42508e890e261be421f81af0d923224815826a807310bc348805f082a129c21f8a2900f217740ab8127055603b4057872b0e461be467f80391fee39ca01cca290bba10fc217869100ea0e3c2c4402380ee177401c80231452116a011c6910072129c097843f0d92189c0d7834d010639cc0118c831911020e21f8691094e01d42c48f93085e06740dd40398d22129c2508083094e116c095803900e61c44693805f082a06f423284850d1205dc18240838d221284095803900e61c443a1870b19fe1c4c37c836b037a0bcc1a680830112065c079842e811311ac34884a10256132426186bb0609020e250869102ae116421f4077894e017c20a8691085e0aac093803b03fa03b407c80af03821ca4005870700c9017e253807701061774044805f012903e607687510ea61ca4384902f0012072204ac691085e03b41a6822506d62a7a02fc4a70006128421f80890d2201dc1a6805f046a08b473984910a2d017e2538003094201e40ab843f010617740448691024e01dc1a6842f060e0c3c25d885f02a2017c0f885168113129c03b834d0106177421780ed00061284646815d0222022467f845b0e7a052c351849d032102262678c8d02ba0902041c077094e000c2508083044a022404a869101f2051421781f903fa145c11b82b70ac903e603b834d094e020c0ae8225011203e422d811703a2041c3c0858907e215d446f901f05f20892083c4a700ee020c07c845b022e0d3426780030942022404a8691028a05741128559020e248c48e82d50acd041e11b843f0386145a07cc4a70006128403b808301120254348822503a210bc73880e70b121e040bf4095844a07441a6815d085e000c10384a106d6269c22d814701f20a2c1028559012a1e042c440f9822a0574234876b0eda1cc43a181071c363ea2044c4a700ee020c1128003094205dc73985891dfe02543484083894e) (ReplayFast.packedGroup 6 0x1dc51c845b1b2a331421783c7002e01fc0ee84a1027e01ea03fca3900ea347c0bb807708b608946ca80590d2202143d040779b2a015402c816f0d8e37a41fd84a11606000a033c03f1d1e01a432e402f80b21ecc736907901c2291a016c15d03fd00ae01b824f1fa900964bb8979053a00b454d802f152a01dc18c8005079a0064528802b1526009453582692132024c5258a6502761ff415a840d018d00960168a9b053a001403b8319003229440158a93079a15ec217802f152a057417a87bf07aa1a8465f823908ea00942078a8e805701dc18c8005003229440168a9b053a0f343bf8a850af610bc1ec806712f225dc14686ab152e166c178802b14f900160168a9b085e36242178077000a02cc03f80c3152501fe217800500ce3cc2002c07700ce00bc54a802d153610bc14e897912ee29440028a6b0c6609a484c8093152602ac00ec37d02761ff427881aa800b29440178a9500ee019c0168a9b085e0a74034897912ee06040ae8113100a001453283d7029238ac385878b0d4613ac24b8499003a0f3c269840f14622484547817b04f60e92002ca510226060454c802f152a11a403b8067005a2a6c14e8a7d000a0994766880b16ca2a3c02a894d07220fac14a816504564132002ca9914a22a4c53e8577005e2a540ae880514ca133c0c0802d153610bc14e8e2b0a66058c6b6870b082a038c04c8f49018a2a3c3e1800480ef2a240178a95085e01dc1ed83d907ae294454c8a93026e01fc54783eb05bd01fe0168a9b053a01647668d9b14fa2a1454b85db012d01de217840300cf10bc01685ef153500be0168a9b07f210ba015c501005629d2016c42f012a2944033842f012a29441ed802f005a2a4c03f8a85152a01dc54c85750ba20e2405c8a6a812b00bc0168a9300fe2a14217809515322b5c5358ed10e221d0c05282f31529029621780951532029456b85cb09ca029a052c07f150a00bc05280af14d5029604a80e7153102560168a93005e01fc0e68a84805f00bc03bc42f00e30f6403b402f805a2a4c54c802f152a01c452880950e1612a204ac02d152615d403f8a85053a1e347818a8f1c1e012c12580be80e300b45498a89005e2a5422f83f100fe2a142d3842f053a19ac53a8a7d1f8e08247da402f885e00bc528806787b61dc405b8400805f00b45498a9900fe2a142e88575085e0a740178edf08ca019c5358d931cf634741258a8f0d5e0fb45b08f2a80cf00b4549846500fe2a642d3829d1c561c2c7d380c8805f1394217402d885e00b46638a94805b29f40338319085e00b45288a2914ca01fc5428f751d7a29ac53a8d49005d019e24f842f053a00b452883d700fe169c544814b00f6005c04a8066805b01c4544807f150a00b454c85d1085e0a740528a950d8e29ac7c98a7c814b00b454c8575019a29ac71580a50e15033670b842e80e310bc70b802d153215d45358e2b0e1601c40528a9480e329ac0168a9900fe2a14715870f0e4e044c0388683085e0f5c60f848d082a05242388a64805b29f403f8a85085e0a74034897912ee033454486ab01ce29ac0898b1f14ea08e40168a65006e026c039870b0e1e33fc3938bff152a307c20a90a281cf2b5c21740cd885e2b5c03f8a85049e29ac05b8f6f0b96029a064cfc7151d01fe2179031085e01fc27380b680ff032405b842f00fe1002064c07f085e02e620084f1085d01fe2178fd9152a10bc1eb8a9308be0f6454c83db14a20fc414e8a6b025a133c05b80b9151e383c77e824b14fa2a5c2e6807f040229d4544822b0c0e258a05cc0b7085e0f5c5498a9514d6133c1ed8a51025a117c1ec8a9907e22d8467e8fa70f7e2a243d888070d06181c1c086eb0d5e3e8a05bc0b9016e294205cca6b004e032454a80b9215a2a12064ca6b09ca009a061ca6b022e009c53280fb084a107407788fb02a219ac1338a74817329ac05c8a9301863f8453240c3804e0f6c8418a891eea29f205cc4eb004d02de5358027016e13ac54940b794d6009c05b84e5152902de08984c907e2057417a873f0f7e3dcc2208f8d023102be1b583cb14f9029e5358407004d028e1ed9083007a42b48534097860e0c4a017c02f1f7502561eb84ed1dbe156a040c075001a28a401dcd490036177403a803b09b6003400c8307023601d426680231dc236ec28584f508d240d4773403b887e177401d8019055601d4011826302823b846dd80810b1206bc68c875f0e9e070430581fd0d2502062b98ebd0cc9006600c808101921a42040c1870031019e1078d3a8033020400c80670af615f401180950442383a04ad03918e502062fb8080811319c4361835f16c90066011808100ce15ec6518f19002e34ec00c85351e2a32f200cc08100ce3c540118f19002e15ec1bd82dd05a202242fd80231e32005c04880191dfe08f41f08a1f0b3a12dc35390b7082502262ca90a88103019c2bd800c80cf019c13140778bf6100a033c3e100ce0e542fd8fe8804701dc01182a080ef17940118deb00ea0a92011c0230bf637ac011c5a7004601da03cc051048e014403bc06b043e006a028c05100f2174403b829c80fb00ec0fe80ed19d6372203cd0ad0491014602882bb1d1e0922028c07d05760a741ed862f0ba201440c08079054e03b4040808385de0a42040c2a708ee180421280fb083a2452028c0810492)) (q (ReplayFast.packedGroup 6 0x86468d8b888093002421287b300a2023c441804903fa318a028cb9d038a1c844448893110e222c441868703fa1f2a024c00900661ecc024875a808306c414d40158012000c0168025006a1ecc5b2824b0122005c67b8e2d02a219ac11e804507b60104019809b00a22ff45f68bbd178e18741c881af00290146001805117762ecc5db84650c3a1cb43d28d69177d01463a5809b006606bc7c2875f0e4e1bcc30e839117cd013e07982e6806b00b41ed8401006a0024001802501e603c40178041875a2dda01ac00301f6109401a888d000612dc07d8443111d00d6695802d8006053c562860d004a000c01a82e7005900d60358003006a053c012812d00060b3201acb9701de00b6001806b029e192c5b9402380a62f6a00fc0030035003e0178406801701a4004c215001217dc041400985de0a44016822f05de0934148800900a20ab2004c00b05ae009400483ad00be0952005c00b04b608540128009075a095402780348017085476887130e16363421d86f9049209341618577001614fc01182591e06095402e82a11cce0fc4138400b849a15dc76887111a4e1d0c3858cff0e26363426c800b0522176c78d858f148a0b9428186850546010415b81db001e10547bd400f842a0a842f7800b056e010414082db09b236a4678841704b2205427286bb0d6225aa005c00b001e08ba005c215003e402415382150bde007c27286070006127c007841d084a002c26c80ef122603f442e89688047057c10a401f801e08bc007801f054e018415082590996117c03c802280c309641538a4b055a0184536821480c30a9c007801f04b604a456687b119fe3232011ce350559003e011800f04b500b66c382148047021403082a7049a0964011802c810b0a9c030825905de0a44028802d805a0ab2028c21500a21e8c150402d824a00b2030ccc70429012626c81d8803f08bc20e82a6801f385c10a400b84b6000c12c4009810a11dc00680a704b2002480486070c020b4a004c0a7054202642ba8093055a00940188dbf0ba236ac6d687130e1e1a1c3428d8d1b2e1d4c38287270b1a03240048da11c8207f4282828504a60b6c00781c1001601940798dbf0e26365c2e88e4103fa1c3c382803100ca0bac14282530aea1d4c6d080c91b560dc43ca80eb0e91003e01882e3001e04b405b877b01721dcc15882af083202746e4400f85c60dc43ca87911aca0abc00782e100060a3a007c74900920392004c0990542174404982ad0aea00946df87131b1a163437c843b001e002427b84230585003e32786510b6a093c15e40098542024c05382ad004a02642e8800907960d9405f400981260ab404c80251b7e1c2c1508575001e118405385d11b561c4c37c8cff0156365c0648d8d0b1a14043878705006236b42c38477015e0604096836706da007c0308279018606d404f800901421e14186810a814304b40b3409f88c20e4c01880650de206342048e3280c30e4c2e88dbf0e26365c06485751b1a163421d80311b5a1c2c1428061018a027c3e687d3036a02843c140c58726204c40a81b50e92028605086f0803f09dc156824f1a32007c13781051186226c0d681f9048a3e6c020814e815f026415085d101260ab42ba80251b7e1c4c6c6858d006236b434380c5015e1e6406340c984a207ec14240c7849e2bc428440c5814e02fe14b8003052502be05382a1013215d42e88093055a00946d58dbf0e2636342c686f90876365c0188dad10261f343c9809f049e02ba007c2a10126029c1568025013215d42e88dab1b7e1c4c37c80ab1b1a163438787050876365c0188dad0d0a1a1c37f860f0f120ac43c887c7102a1f44007809f04a6094405f8031018628f428440c384f202e205fc093055a02640128dbf0e261be46cb82a10ba215d46d580a7015f02bc14b40b986da1bd405bc0e91aad027e2e8857503720a1c14283ed1f15003e1278ee71a320f2c7618341001e06c404f8370815f06040018293049e3b9c1e58ec306820dc2055cf29057d029e15080ab01260ab405380248157024c1568025049211dc006849f1fb2096c09681f302cd029e0d082c28133026412640a5875a009204cc08308ee17dc006409582ae059a049c2a100f3008c03c824c810b0edc012407f827613c4451401da13209a4049801c80f70b2417d898e80ef097c18b40219d1a0a6200fc24f0041000e00182ef0522057c00f405582420d62023c465008d00861ba80d8800b00c4002401f842a000e0018181138609dc1678084800701ec0b784e91cf605cc6c980031c520d7c6f9400389d205bc0b98fb720a23a1c6c98d95002e007c001806903de1ff4181802100ee09b2010cd95004201a400b80d302de05cc8288ad71cf601546f1861f1fba18042b58545215d01560b784e91f6e01a402a807f1cf61b1c6ca905102e6364c00f8017210a3a1c1bc81a71be234740b881cf0ffa0214215847d0c0e3f6c0aa40859b2605bc828800304d901fe83b807b80f6015473d8f2d02de13a47db8e8680f705bc001800d1bd209f202ac07700aa365203bc4e902de13041e38de100061014006405589d205bc26286bf000623346c9400380ee365402a805700b233141e3845d147210bc83b85d906ee116c03d8d4b094236fc1d7812100061c442ac84151a4e120424284c90d060de42f486b880f7) (ReplayFast.packedGroup 6 0x19c0518025000a360402c80b301e6109408180232166252a059c0fb1105019e6f78025125a019c72e408b81160c4418f40ab80860322043c087113101a601e8068814f048c189407b85fe01ea023c11d008d016e32c805a814b367400240a3814600f204fc4770265027601c81a4813302fc0634097807a1af204ac0b30079024e0018642812300f42ee4089807a174a041c03d0b5101e6102800480ef000c07c401d818216ec0274005804a01dc0028095014e0f5c07080c6800b029c012801d000602740028477002a02e404f83db2106036405b8082803b00740528078803b025c2658093013e029c06e809d0132030c090845f000a33fc07280af02ae00940988031011202ac7d581690122007406c40c38126027c06880968127037404e800519fe029c76e809311a6037c0ab80c3027e0364183808281bb029c002809701ba027c1ed8cff01e200941d68079015e055c2e2809281e3420c06c8f9f0105037605c802481a3292c04940b9875a028403c80b182ae02ba002c0a7000a02c456b809c816302c404f870b1da10016058809f0e16001404b800301710016058809f0f621c2c00280b99da20272002c5e3012602ac22f84cb01a2036404c80a701ca007409d809102420fc42788855000a059404140b18f62029c05880ab0172025c06e80d90166024c08e8e2081bb02e404b80a71d1605e404e8edd012502e605383db08ee000c00a809d210613642b180d88163029c2fd8deb014d02263c5845f07b21d8c84780b907e2024203bc3ad00f100f6686801b02fe02fc006802500060224010803d01e239cc053834d0b12128413e85751b7e01dc38580b10d220e7c06e8e851aa616b40628fd10a2d022600d808901e305fc03a9077001a04f42314089803639cc001800080ef0094018800301e236b201ec03d0651002604480088017002c03b400180020742058c0b1001103f6000837b0011007600e800880cf019c00440f9887a0022078c00103a503be005839681db185400440eb800213e2074c00b039d039e51d800881cb00044f240e18f3e002206cc00118b9035e06b800881a741e400440c99dae0022063c0011f8e0022062c7ef0011030e4e680088183383c00440bf8f86002205cc561001102de6c18008815f1ecc00440ab800231a2053c0010449027e0008ae6813b00045e440998002279a04bc00118c902560008c62812700045c64091800231aa045c0010719021e0008244810b000411f4083800230ba03cc00118bd0176000821c80b3000410c405796ca0022028c0910011012e69d8008807305b4004402180b2002200fc00900ae07a469d4001803e3c54000401f803e00043bf800d0d3e00e400d8001004217e43bf800d20ee118c1c584ef036e084c09e90150c721984213861b0ce21b0c21981a88073002c00d8001004217e43bf800d07ba41dc1e7846d0072166c1df8653042500e6000877f0d3e0032010c0010efe003454e83dd001f00240058e6d0096383c3d9827b067d00060078001004200be001834c800300040078d0c800300240079077000200847668f5b0f6600340ab880509de01442ee40218036003e7ec8d99004a003c060802f0eb1003e00480011b3205d401080250062020c23280390722003c5b2826500f22f8a007c0090106271c13b89c3010a2f8c007815900b902160418025004200046cc817508ca00e41c8803100f30fb4045403980122f5c03c8e0f0f6615d45e0824b02ae00e2041c009000236640ba8025014a071c01280011b8a1c443a186071bb6402464a407980122f5c7668be2804300240008025004239cc3d9815700f22f8408981671b3232aa03cc009004239cc61f8059101632e43d9815720f207dc7ac8001004a09dc00181d500f232c465583f10b8a0a7c2788b9d18fa1ff480b40799c2e39ca010c0a51931003e00481f704ca00842f98b6505da308c043800e80a304f470f4039804a000401880730e261c2c37c8cff19c5003e004826500a201e2000c0010c0e000400784f1080e0002010c5f31fb9003e01c8021001d01e603c8008805f00240178efc801f0024000800f0da901e613285c680a300241b78d3a807300046f580218c0e000600d80511ce6014400084a1004210fc01c845b001200e42e5805f0d223ae400b880b0019017e0918096807300240018e2500be371a000c4a1001207c483b80390001008683b84a1003601e42ec800903ee08b47b08ae305960e14010407980120144250801b00f2371c75c86911ce6000c83b802508b60d3428b843f0d121e74190855907e215042c440798012006c0018017007a017c712837f04620a5404881571ce610fc125851700d33e143b0845b20ae177202fc009002e202c01e80250d2201a402f81610012005c405805f03461a4401e802503c60d341838469092a15dc39b87350df2322400983c280d31a54337866d0cea3af45ce405f887e0024707824b0f66055c348803d0aee017c030c577060e11a411387610e6a042408d85dc80bf174c08d832c80bb0b2c600405380161b0c33b854c80a30204250404f80960022010c009045a3d84010402d8996117c01640499cda002201ac12d012900b60188e7e802b002401683db0006009407d803501222d9400b8e2d19ee0544195833506620cbc856823d0cd6013c00a8049042e))) (q (q (ReplayFast.packedGroup 6 0x86c00080250dba007401283ad000200545258c94805700940798006803b001c0088001158e2bdc0c0842501f6023a00bc025076e004457d800119522e6c00a875c802700040028af7195232ac2ed83af014a00bc6494011800e00141b5805e800f00940008007001a005c1b1801d002200ac0098079211a21ea016c001195e132c654401389e206ac07b80e3004200dc01c8031211a36fc387870500ca011472e805b002500ae003800d09e200440158897211a00ca008c00106c6001c0068021002e2b5c278801d006e055c001810f027622fc3858cff007a004463e8cab135e0c7401640118002001c001800d15ae0d8c278801d0042005c01b8157021e04ec00288bf0e2636343858cff007a004463b846902120c7471c803f195900460038003001a2b5c1b184f1003a008400b803702ae043c09d88bf0e1600f43888d271ada004401f805518fd00fe0068a49000d00f60008005194e32c463c8059187500de00180af0352069c02b80f701ea02d403b80bb01d2128c111401d8002001c00684f115ae005c035836310e622fc3858cff006e06a40ab8ee300020d8c003800d09e2005c0358873006e06a40ab8003009a0004003800d000a005c035836309e221cc01b81a902ae22fc3898d9700060074846803b0bb60ebc142824b01821a3a00ec001000e0034002801706c613c40358873006e06a40ab801d000601e413f803b0c02233c4778185084a11e4474403b8a5232ba01bc001001a001c00b8ad7117e1c3c382870b0062000c0718037033202bc028804500ca01e48468fdd196a32bc6548c970bde117c7d38cb6806f035c0158897060203fa015c001002e001c0068005103600c456b800306c607e403c847b00e617bc300819f0e1632dc6578fab195100760008007001a005c035887315ae05540434017800e00345f58001000e00340018af715f22b5c278803b0daa132c00b801d15fd005e05781570182092c22f800507e215d400b88391a6d005e1f887bf0fc612bc1cd842d0a460e72006c00d007e1282006c00100d6005a003c001000e1544041804b001619e44cb870b19fe357c3888d270e1e1c9c38986f9006e00f404f8be10cfa015c5e0824b083a119404d87151f0a33242428eef015a033c0204007800e0c64006805f15a100360128005000e0d8c6df87130e16363421d86f90f16112c34d800117b601240278523017e14c45f1800d17c238e4341802b17ba132c1f89097049603b2015c6010042139421a86b8801b0b640c14007800a00040128007001a00040418551179a01d45f08689008d001e0008007005613245e68bdb17c613945ee845f00c62f84344907f0fb6349c7d8406380c617ec6f5406380022f6c01584e517ba001c5f1802515a206845e04007800e0092015c025080e00042fd85ef17b62f345f08be320fe1f7c4f68dbf00550186000801480bf0064005405d9222018c4a44053800230e2026c9eb194d012e0008262807f0204005403b95fa067c50f402b80162b4200dc52b009d001e34d80bf088900063eb801b000e0002004c0d50201001e00380090055003e1db83ad001e325a017c24b018100262fa8008800f033400485e5018e00242fd8009004e036c2fa80068057397400485e5018d00261ee840300ea002435583dd0056006c00181bf0286395c2ad895709de118c290846f0dd60274361402b80120e0c00d40098012012c0134009809a00bc004802b000600fa015c691007a00ec03a8005005600bc004869f07ba19e40418bdd0cfe151c01b80ef0baa16645e08965049e13fc08f86088057002434f83dd00da00ac026c0090c660ffc5ee402f8bee1a7c01783dd00da0024015c03d000a00ec348804d0cf2020c33f802b1781013600280030c8a0224659802b0a5d00be00485130bee00bc01e803b00ea001433c84dd0cfe025c58f8bc080130024025c3dd0805002600484ef094d00260258009080e00f401d827d085e054c0248e608097101c24f80750d3e012c02686110a2a0ccc7a6865f1c0d013603a803d07ba013402990b50665014e30d846f20c501362aa8075007a0f7437786eb0cc60b1416382f10d863f9c249404b807a00ec03a80eb1e760ccc31d8663058e0bfc587403f8196024a004c5f707ba01d434f803f001213bc1aa80530dcd002601f869f0d2200f401d807507ba00242d0859b0a260212004c57f0afa031c00481ed0dd2144c160859900f6039c045403f8d3e00f401d83dd000613840a68a328067007c18086d2803b00747ee4021804a0edc1d68a05013227c200fc01f00b9004e02580fd03ea013a000ce170006002c739834d0942024421f8021000218fc348400188ee15dc002842f0006000404880371b5a36fc3898d8d1a2618c437c843b0c6e18b41a683190612162421183f10aae004c0d98b3d0cce119a010c00b002f09f401e84248017008c033801b087e000c000800b007e3acc194869100be116a005c0910036000c1a68001085e00cc21f8005007a145c0d781fd002e0ddc01080c1015e034c12581571f0a0184034875f1a5e1a441ef81430e9e1f543b4800b03820a0c15483631f860ce200bc1af0122006c04d8003069a10bc0198391009a0fac37986fb0ebe116c7c283290496005c0254067804639ca02cc3070d12029c2528320804737ac300898117d6) (ReplayFast.packedGroup 4 0x3a003c00700b90106003818a807f001c73c400d80fe003201ed08d001900e6114800c806f001c1b2403582be0032019cfdd001900860108f3c806317dc006402f87b20032015c3db001900a600388e6800300046564027800232a2011c4030019007600381948037001c1434019800e0a2a00bc00119250056300800c802713c40064011801a067c0088fdd17c10046000800700220d946554011801a008c57e4007800e009c0128001000e0044002836b00262ba463b80a1075a055c0578c728027006401140118022025400980250e82004404a8013004a02640544013804a00040088071012a005400980990db900560038015006a02ba00ace5d000e0eb4050815d02be3252008c001002e00440038025000a0dac00e801500c200ac0148c7705b20eb40218c9300360322014c001003a009401880071b7a1c44693870f0e4e1c1400b801503020044002836b00c200ac70284c901e62b141d6802f083a38fc35a807d0052121a017cb8f17260b6400d80aa805700040464015800e009400b8601003a00ac01780bf009e148c0198001006201bc389843b0302005405080fb02ae03141258037017a2e7a01bc001084a00142e8909703262452019c001005e005c05f8005000e00ac0c08011158a180465685d101f6053c47e402f804a)) (q (ReplayFast.packedGroup 3 0xf4001c00f0b0e002c009800917be02c40098001001e000c657802d15f600ec22f85b30242003463d401380120004007807900820044568800300262be426588c100520bec00f4009801e002439f89391b7e161c00b800b0e81005e00780090e7e24e46df8745087602fc00b804f0182148c01a824b15fe425c57c40178056005a004c00109b203cc058801c800f003c2e8804f0a62012400a8dbf0b261c4c2808d970032006c0fc824b00720314004802106a6001a000c00f0b0e002c0004017802a008a000c3ad002e001400786e3008236fc0138713017e365c000803f00a5004600785870015003e008802f0062) (ReplayFast.packedGroup 1 0x940018e5d002a0044001800100661a6c01b80a90007001400785870012000c05f800b001a2b440038be2801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27276 : (runProg 6 (evenMask 217) (s27276,get4 s27276 0) p27276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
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
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h13 h22 h34 h36 h38 h44 h68 h72 h77 h85 h98 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s27276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,(R (R Z6550 u34 34) u98 98),Z1003,Z1003⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),Z7480,(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,(R u128 Z2902 128)⟩,⟨⟨Z298,(R (R Z4734 u8 8) u72 72),Z298,Z298⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z6814 u68 68) u85 85),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2351 u38 38),Z7697,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3155⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4943,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1428 91),Z7001,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2541,Z3351⟩,⟨⟨Z777,(R Z5999 u68 68),Z777,Z777⟩,⟨(R u128 Z1647 128),Z7206,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u101 Z2738 101),Z3577⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3988 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1053,Z6609,Z1053,Z1053⟩,⟨Z2162,Z7533,Z2162,Z2162⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z421 1),(R (R Z4759 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6851 u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2388,(R (R Z7744 u34 34) u98 98),Z2388,Z2388⟩,(R u128 Z3199 128)⟩,⟨⟨(R u13 Z680 13),Z5066,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1513,(R (R Z7043 u34 34) u98 98),Z1513,Z1513⟩,(R Z2593 u98 98),Z3390⟩,⟨⟨Z819,(R Z6117 u85 85),Z819,Z819⟩,⟨(R (R Z1814 u100 100) u103 103),Z7257,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2803,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4032 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u85 85),Z6694,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2224 44),(R (R (R Z7595 u34 34) u85 85) u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z504,(R (R Z4792 u8 8) u72 72),Z504,Z504⟩,⟨Z1358,Z6895,Z1358,Z1358⟩,⟨(R Z2430 u103 103),Z7773,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3251⟩,⟨⟨Z712,(R Z5315 u22 22),Z712,Z712⟩,⟨(R u27 Z1554 27),(R (R Z7108 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2648,Z3471⟩,⟨⟨(R Z904 u22 22),(R (R Z6309 u34 34) u98 98),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1885 37),(R (R (R Z7413 u34 34) u85 85) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2850,Z3755⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4387,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z1182,(R (R Z6751 u68 68) u85 85),Z1182,Z1182⟩,⟨(R u37 Z2281 37),(R (R Z7644 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u91 Z557 91),(R (R Z4842 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),(R Z6962 u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u128 Z2464 128),Z7812,(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3307 128)⟩,⟨⟨Z732,(R Z5462 u22 22),Z732,Z732⟩,⟨(R u91 Z1598 91),Z7139,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2680,Z3522⟩,⟨⟨(R u27 Z941 27),(R Z6434 u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1941 101),(R (R Z7450 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2886,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,(R (R Z6556 u34 34) u98 98),Z1016,Z1016⟩,⟨(R u57 Z2074 57),(R Z7493 u85 85),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4739 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1226 u8 8),(R (R (R Z6829 u34 34) u68 68) u98 98),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2367,Z7702,Z2367,Z2367⟩,Z3178⟩,⟨⟨(R u13 (R Z642 u5 5) 13),(R Z4959 u22 22),(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u13 Z1461 13),Z7007,(R u13 Z1461 13),(R u13 Z1461 13)⟩,(R Z2565 u34 34),Z3357⟩,⟨⟨Z787,(R Z6016 u68 68),Z787,Z787⟩,⟨(R u128 Z1651 128),(R Z7218 u85 85),(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2755,Z3599⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3995 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1067 u5 5) u22 22),Z6617,(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨(R Z2168 u98 98),Z7543,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z2947 57)⟩,⟨⟨Z475,(R (R Z4770 u8 8) u72 72),Z475,Z475⟩,⟨Z1307,(R Z6858 u68 68),Z1307,Z1307⟩,⟨Z2398,(R (R Z7755 u34 34) u98 98),Z2398,Z2398⟩,Z3203⟩,⟨⟨Z684,(R Z5088 u22 22),Z684,Z684⟩,⟨(R Z1526 u22 22),(R Z7069 u85 85),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2621,Z3417⟩,⟨⟨(R Z828 u72 72),(R (R Z6129 u34 34) u98 98),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u36 Z1825 36),Z7263,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2808,Z3690⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4044 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1147,Z6703,Z1147,Z1147⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z7602 u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z509,(R (R (R Z4802 u8 8) u22 22) u72 72),Z509,Z509⟩,⟨(R u91 Z1380 91),Z6909,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2435,Z7784,Z2435,Z2435⟩,(R u128 Z3293 128)⟩,⟨⟨Z716,Z5369,Z716,Z716⟩,⟨(R u27 Z1565 27),Z7122,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2652,Z3479⟩,⟨⟨(R Z909 u22 22),Z6318,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1892 101),(R (R Z7424 u34 34) u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2857 u103 103),Z3776⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4592,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,(R Z6762 u68 68),Z1194,Z1194⟩,⟨(R u37 (R u13 Z2291 13) 37),(R (R Z7649 u34 34) u98 98),(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z570,(R (R Z4872 u8 8) u72 72),Z570,Z570⟩,⟨(R u27 Z1399 27),(R (R Z6982 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u128 Z2471 128),Z7846,(R u128 Z2471 128),(R u128 Z2471 128)⟩,(R u128 Z3312 128)⟩,⟨⟨Z755,Z5552,Z755,Z755⟩,⟨Z1617,Z7146,Z1617,Z1617⟩,(R Z2694 u100 100),Z3545⟩,⟨⟨(R u91 Z967 91),Z6488,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1962 37),Z7456,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z2890 128),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1028,Z6570,Z1028,Z1028⟩,⟨(R u121 Z2106 121),(R (R Z7512 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4744 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1249,(R (R (R Z6840 u34 34) u68 68) u98 98),Z1249,Z1249⟩,⟨Z2374,(R (R Z7733 u34 34) u98 98),Z2374,Z2374⟩,(R u128 Z3187 128)⟩,⟨⟨(R u13 Z672 13),Z5008,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R Z1495 u85 85),Z7013,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2578,Z3376⟩,⟨⟨(R Z799 u8 8),(R (R Z6062 u34 34) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7239,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2778 u22 22) u38 38),Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4008 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,Z6621,Z1135,Z1135⟩,⟨Z2207,(R (R (R Z7578 u34 34) u85 85) u98 98),Z2207,Z2207⟩,(R u57 Z2951 57)⟩,⟨⟨Z484,(R (R Z4777 u8 8) u72 72),Z484,Z484⟩,⟨Z1331,(R Z6872 u68 68),Z1331,Z1331⟩,⟨Z2406,(R (R Z7760 u34 34) u98 98),Z2406,Z2406⟩,(R Z3232 u64 64)⟩,⟨⟨Z688,(R Z5095 u22 22),Z688,Z688⟩,⟨Z1543,Z7074,Z1543,Z1543⟩,Z2630,Z3443⟩,⟨⟨(R u1 Z842 1),Z6140,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z7270,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,Z2824,Z3742⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4131 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R (R (R Z6721 u34 34) u68 68) u98 98),Z1155,Z1155⟩,⟨(R u44 Z2236 44),(R Z7608 u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z524 27),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1384 91),(R (R Z6936 u34 34) u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2440 44),Z7791,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u128 Z3298 128)⟩,⟨⟨(R Z720 u77 77),Z5405,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u91 Z1584 91),(R (R Z7128 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u36 Z2657 36),Z3493⟩,⟨⟨Z924,(R (R Z6364 u34 34) u98 98),Z924,Z924⟩,⟨(R u101 Z1902 101),Z7438,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2863,Z3789⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4659,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1198 u85 85),(R (R Z6793 u68 68) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2313 101),Z7665,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u44 Z580 44),(R (R Z4888 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u27 Z1403 27),Z6990,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u128 Z2481 128),Z3317⟩,⟨⟨Z760,(R Z5974 u68 68),Z760,Z760⟩,⟨(R Z1629 u64 64),Z7161,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R Z2699 u100 100),Z3551⟩,⟨⟨(R u91 Z977 91),(R (R Z6534 u34 34) u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1972 37),Z7462,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u128 Z2894 128),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u68 68),Z6594,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2124,(R (R Z7527 u34 34) u98 98),Z2124,Z2124⟩,(R u121 Z2939 121)⟩,⟨⟨Z406,(R (R (R Z4753 u8 8) u22 22) u72 72),Z406,Z406⟩,⟨(R Z1253 u72 72),(R (R (R Z6845 u34 34) u68 68) u98 98),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2379,(R (R Z7738 u34 34) u98 98),Z2379,Z2379⟩,(R u128 Z3195 128)⟩,⟨⟨(R u13 Z676 13),Z5027,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1500,Z7028,Z1500,Z1500⟩,Z2589,Z3384⟩,⟨⟨Z804,Z6086,Z804,Z804⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7252 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2786,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4023 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,Z6665,Z1139,Z1139⟩,⟨(R Z2219 u108 108),(R (R (R Z7591 u34 34) u85 85) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z491,(R (R Z4783 u8 8) u72 72),Z491,Z491⟩,⟨Z1354,Z6890,Z1354,Z1354⟩,⟨Z2420,(R (R Z7766 u34 34) u98 98),Z2420,Z2420⟩,(R u128 Z3240 128)⟩,⟨⟨Z708,Z5161,Z708,Z708⟩,⟨Z1549,(R (R (R Z7097 u34 34) u85 85) u98 98),Z1549,Z1549⟩,Z2642,Z3449⟩,⟨⟨(R u65 Z866 65),Z6158,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1879 37),Z7403,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2830,Z3747⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4299,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R Z6729 u68 68),Z1167,Z1167⟩,⟨(R u44 Z2242 44),(R Z7624 u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4819 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),Z6941,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2448 44),Z7806,(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u128 Z3303 128)⟩,⟨⟨(R u13 Z725 13),(R Z5441 u22 22),(R u13 Z725 13),(R u13 Z725 13)⟩,⟨(R u91 Z1591 91),(R (R Z7133 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u36 Z2663 36),Z3512⟩,⟨⟨Z932,(R (R (R Z6411 u34 34) u85 85) u98 98),Z932,Z932⟩,⟨(R u101 Z1934 101),(R (R Z7445 u34 34) u98 98),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2871,Z3813⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4696,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1206,(R (R Z6806 u68 68) u85 85),Z1206,Z1206⟩,⟨Z2341,(R (R Z7692 u34 34) u98 98),Z2341,Z2341⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z612 u68 68),Z4907,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1424 91),(R (R Z6996 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2516 121),Z3326⟩,⟨⟨(R Z772 u77 77),(R (R (R Z5992 u34 34) u68 68) u98 98),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u128 Z1642 128),Z7194,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u37 Z2716 37),Z3570⟩,⟨⟨Z989,(R (R Z6539 u34 34) u98 98),Z989,Z989⟩,⟨(R u36 Z2016 36),Z7466,(R u36 Z2016 36),(R u36 Z2016 36)⟩,Z2898,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1005,(R (R Z6553 u34 34) u98 98),Z1005,Z1005⟩,⟨(R (R (R Z2060 u72 72) u100 100) u103 103),Z7481,(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R (R Z2060 u72 72) u100 100) u103 103)⟩,(R u128 Z2903 128)⟩,⟨⟨Z300,(R (R Z4735 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1223 u22 22),(R (R Z6815 u68 68) u85 85),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R Z2353 u38 38),Z7699,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3158⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4946,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1430 91),Z7003,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2542,Z3352⟩,⟨⟨Z780,(R Z6000 u68 68),Z780,Z780⟩,⟨(R u128 Z1648 128),Z7207,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u101 Z2740 101),Z3579⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1063 u5 5) u22 22),Z6610,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7536,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4761 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6853 u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2389,(R (R Z7745 u34 34) u98 98),Z2389,Z2389⟩,(R u128 Z3200 128)⟩,⟨⟨(R u13 Z681 13),(R Z5073 u22 22),(R u13 Z681 13),(R u13 Z681 13)⟩,⟨Z1516,Z7044,Z1516,Z1516⟩,Z2594,Z3412⟩,⟨⟨(R Z825 u72 72),(R Z6118 u85 85),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1815 u100 100),Z7259,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2804,Z3668⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z4035 u8 8) u72 72),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1144 u85 85),Z6696,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z7597 u85 85),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z506,(R (R (R Z4799 u8 8) u22 22) u72 72),Z506,Z506⟩,⟨(R u27 Z1377 27),Z6899,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2432 u103 103),Z7774,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3263⟩,⟨⟨Z713,Z5328,Z713,Z713⟩,⟨(R u27 Z1559 27),Z7114,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2649,Z3472⟩,⟨⟨(R Z905 u22 22),(R (R Z6310 u34 34) u98 98),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7414 u85 85),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2853 u103 103),Z3756⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4440,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1183,(R Z6752 u68 68),Z1183,Z1183⟩,⟨(R u37 Z2284 37),(R (R Z7646 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3102 u108 108)⟩,⟨⟨Z565,(R (R Z4845 u8 8) u72 72),Z565,Z565⟩,⟨(R u27 Z1395 27),(R Z6963 u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2465,Z7813,Z2465,Z2465⟩,(R u128 Z3308 128)⟩,⟨⟨Z733,(R Z5490 u22 22),Z733,Z733⟩,⟨Z1606,Z7140,Z1606,Z1606⟩,Z2684,Z3524⟩,⟨⟨(R u27 Z945 27),(R Z6442 u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1959 37),(R (R Z7451 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 Z2887 128),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1019,(R (R Z6558 u34 34) u98 98),Z1019,Z1019⟩,⟨(R u121 Z2093 121),(R Z7498 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2915 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4740 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z6830 u68 68),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2370,Z7703,Z2370,Z2370⟩,(R Z3180 u64 64)⟩,⟨⟨(R u13 (R Z643 u5 5) 13),(R Z4963 u22 22),(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u13 Z1467 13),Z7010,(R u13 Z1467 13),(R u13 Z1467 13)⟩,Z2568,Z3372⟩,⟨⟨Z793,(R Z6018 u68 68),Z793,Z793⟩,⟨(R u128 Z1652 128),(R Z7219 u85 85),(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2764,Z3602⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3996 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1132,Z6618,Z1132,Z1132⟩,⟨(R (R Z2169 u98 98) u108 108),Z7544,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z480,(R (R Z4773 u8 8) u72 72),Z480,Z480⟩,⟨Z1324,(R Z6859 u68 68),Z1324,Z1324⟩,⟨Z2401,(R (R Z7756 u34 34) u98 98),Z2401,Z2401⟩,Z3204⟩,⟨⟨Z685,(R Z5090 u22 22),Z685,Z685⟩,⟨Z1534,Z7071,Z1534,Z1534⟩,Z2623,Z3418⟩,⟨⟨(R Z829 u72 72),(R (R Z6130 u34 34) u98 98),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z7266,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,Z2811,Z3692⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4048 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z6704,Z1148,Z1148⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z7603 u85 85),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z510,(R (R (R Z4804 u8 8) u22 22) u72 72),Z510,Z510⟩,⟨(R u91 Z1381 91),Z6911,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2436 44),Z7785,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u128 Z3294 128)⟩,⟨⟨Z717,Z5384,Z717,Z717⟩,⟨(R u27 Z1571 27),Z7123,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2654,Z3488⟩,⟨⟨Z910,Z6319,Z910,Z910⟩,⟨(R u101 Z1893 101),Z7426,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2859,Z3784⟩⟩,⟨⟨⟨Z247,Z4608,Z247,Z247⟩,⟨(R Z1195 u85 85),(R (R (R Z6783 u34 34) u68 68) u98 98),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2304 101),(R (R Z7650 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u44 Z574 44),(R (R Z4876 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1400 27),Z6983,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u128 Z2475 128),(R u128 Z3314 128)⟩,⟨⟨Z757,Z5849,Z757,Z757⟩,⟨Z1620,Z7147,Z1620,Z1620⟩,Z2695,Z3546⟩,⟨⟨(R u91 Z970 91),(R (R Z6494 u34 34) u98 98),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1969 37),Z7457,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2891,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1030,Z6572,Z1030,Z1030⟩,⟨Z2112,(R (R Z7522 u34 34) u98 98),Z2112,Z2112⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4749 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1250 u72 72),(R (R (R Z6842 u34 34) u68 68) u98 98),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2376,(R (R Z7735 u34 34) u98 98),Z2376,Z2376⟩,(R u128 Z3188 128)⟩,⟨⟨(R u13 Z673 13),Z5022,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R Z1496 u77 77),Z7014,(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2580,Z3378⟩,⟨⟨(R Z801 u8 8),(R (R Z6064 u34 34) u98 98),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7248 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2779 u22 22) u38 38),Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4016 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1136,Z6622,Z1136,Z1136⟩,⟨Z2211,(R Z7579 u85 85),Z2211,Z2211⟩,(R u57 Z2952 57)⟩,⟨⟨Z485,(R (R Z4780 u8 8) u72 72),Z485,Z485⟩,⟨Z1344,(R Z6878 u68 68),Z1344,Z1344⟩,⟨Z2412,(R (R Z7761 u34 34) u98 98),Z2412,Z2412⟩,(R Z3233 u64 64)⟩,⟨⟨Z689,(R Z5098 u22 22),Z689,Z689⟩,⟨Z1544,Z7076,Z1544,Z1544⟩,Z2632,Z3445⟩,⟨⟨(R u1 Z849 1),Z6146,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z7398 u85 85),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,Z2827,Z3743⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4155,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1157,(R Z6722 u68 68),Z1157,Z1157⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z7609 u85 85),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1385 91),Z6937,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2442 44),Z7794,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z721 u77 77),Z5409,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u91 Z1585 91),(R (R Z7129 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2658,Z3495⟩,⟨⟨Z927,Z6394,Z927,Z927⟩,⟨(R u101 Z1903 101),Z7439,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2865,Z3792⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4676,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1199,(R Z6794 u68 68),Z1199,Z1199⟩,⟨(R u101 Z2316 101),(R (R Z7688 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4899 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1421 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2483 u108 108),Z3321⟩,⟨⟨Z768,(R (R Z5978 u68 68) u85 85),Z768,Z768⟩,⟨Z1634,Z7170,Z1634,Z1634⟩,Z2700,Z3563⟩,⟨⟨(R u91 Z979 91),(R (R Z6536 u34 34) u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1973 37),Z7463,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2895,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3979 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1039 u68 68),Z6596,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u44 Z2129 44),(R (R Z7528 u34 34) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z4754 u8 8) u72 72),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6846 u34 34) u68 68) u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2380,(R (R Z7739 u34 34) u98 98),Z2380,Z2380⟩,(R u128 Z3196 128)⟩,⟨⟨(R u13 Z677 13),Z5028,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1501,Z7029,Z1501,Z1501⟩,(R Z2590 u98 98),Z3385⟩,⟨⟨Z806,Z6094,Z806,Z806⟩,⟨Z1765,(R (R Z7253 u34 34) u98 98),Z1765,Z1765⟩,Z2800,Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4024 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z6666,Z1140,Z1140⟩,⟨(R Z2220 u108 108),(R (R (R Z7592 u34 34) u85 85) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z496,(R (R (R Z4784 u8 8) u22 22) u72 72),Z496,Z496⟩,⟨Z1355,(R (R Z6891 u34 34) u98 98),Z1355,Z1355⟩,⟨Z2421,Z7770,Z2421,Z2421⟩,(R u128 Z3245 128)⟩,⟨⟨Z709,Z5174,Z709,Z709⟩,⟨Z1550,(R Z7098 u85 85),Z1550,Z1550⟩,Z2644,Z3463⟩,⟨⟨(R Z878 u85 85),Z6162,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1880 37),Z7405,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2839,Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4300,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,(R (R (R Z6738 u34 34) u68 68) u98 98),Z1168,Z1168⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z7625 u85 85),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u91 Z550 91),(R (R Z4822 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),Z6944,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2450,Z7808,Z2450,Z2450⟩,(R u128 Z3304 128)⟩,⟨⟨(R u13 Z726 13),(R Z5443 u22 22),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨(R u91 Z1592 91),(R (R Z7134 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2665,Z3517⟩,⟨⟨Z933,(R (R (R Z6412 u34 34) u85 85) u98 98),Z933,Z933⟩,⟨(R u101 Z1935 101),(R (R Z7447 u34 34) u98 98),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2872,Z3814⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4700,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1208,(R (R Z6807 u68 68) u85 85),Z1208,Z1208⟩,⟨Z2345,(R (R Z7693 u34 34) u98 98),Z2345,Z2345⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4912,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1425 91),(R (R Z6997 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2525 121),Z3327⟩,⟨⟨(R Z773 u77 77),(R Z5994 u68 68),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1643,Z7196,Z1643,Z1643⟩,(R u101 Z2729 101),Z3572⟩,⟨⟨Z995,(R (R Z6540 u34 34) u98 98),Z995,Z995⟩,⟨Z2019,Z7474,Z2019,Z2019⟩,(R u128 Z2899 128),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1008,(R (R Z6554 u34 34) u98 98),Z1008,Z1008⟩,⟨(R (R Z2061 u72 72) u103 103),Z7486,(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,Z2904⟩,⟨⟨Z320,(R (R (R Z4736 u8 8) u22 22) u72 72),Z320,Z320⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R (R Z6819 u34 34) u68 68) u98 98),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2354 u38 38),Z7700,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3166⟩,⟨⟨(R u13 (R Z639 u5 5) 13),(R Z4954 u22 22),(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1447,Z7004,Z1447,Z1447⟩,Z2548,Z3353⟩,⟨⟨Z783,(R Z6006 u68 68),Z783,Z783⟩,⟨Z1649,(R Z7215 u85 85),Z1649,Z1649⟩,(R Z2748 u85 85),Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1065 u5 5) u22 22),Z6611,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7540,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z455 u77 77),(R (R Z4764 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6854 u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2391,(R (R Z7746 u34 34) u98 98),Z2391,Z2391⟩,Z3201⟩,⟨⟨Z682,Z5076,Z682,Z682⟩,⟨(R Z1521 u22 22),Z7045,(R Z1521 u22 22),(R Z1521 u22 22)⟩,Z2616,Z3413⟩,⟨⟨Z826,(R Z6119 u85 85),Z826,Z826⟩,⟨(R Z1817 u103 103),Z7260,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2805,Z3670⟩⟩,⟨⟨⟨Z88,(R (R Z4036 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1145 u85 85),Z6701,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2227 44),(R Z7599 u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z507,(R (R (R Z4800 u8 8) u22 22) u72 72),Z507,Z507⟩,⟨(R u91 Z1378 91),Z6902,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2433 u103 103),Z7782,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u128 Z3291 128)⟩,⟨⟨Z714,Z5331,Z714,Z714⟩,⟨(R u27 Z1560 27),(R (R Z7118 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u36 Z2650 36),Z3473⟩,⟨⟨(R Z906 u22 22),(R (R Z6311 u34 34) u98 98),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1890 101),(R Z7415 u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2855 u103 103),Z3757⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4512,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1184,(R (R (R Z6754 u34 34) u68 68) u98 98),Z1184,Z1184⟩,⟨(R u37 (R u13 Z2285 13) 37),(R (R Z7647 u34 34) u98 98),(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,Z3105⟩,⟨⟨Z567,(R (R Z4847 u8 8) u72 72),Z567,Z567⟩,⟨(R u27 Z1396 27),(R Z6969 u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u128 Z2469 128),Z7815,(R u128 Z2469 128),(R u128 Z2469 128)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u13 Z739 13),(R Z5504 u22 22),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1608,Z7142,Z1608,Z1608⟩,Z2686,Z3525⟩,⟨⟨(R u27 Z954 27),(R (R Z6454 u34 34) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1960 37),Z7453,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2888,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3879,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1022,(R (R Z6560 u34 34) u98 98),Z1022,Z1022⟩,⟨(R u121 Z2096 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2923 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4742 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1228,(R Z6831 u68 68),Z1228,Z1228⟩,⟨Z2371,Z7718,Z2371,Z2371⟩,(R Z3181 u64 64)⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4970,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨Z1469,Z7011,Z1469,Z1469⟩,Z2571,Z3373⟩,⟨⟨Z796,(R Z6022 u68 68),Z796,Z796⟩,⟨Z1653,(R (R Z7228 u34 34) u98 98),Z1653,Z1653⟩,(R (R Z2776 u22 22) u38 38),Z3603⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4000 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,Z6619,Z1133,Z1133⟩,⟨Z2170,Z7555,Z2170,Z2170⟩,(R u57 Z2949 57)⟩,⟨⟨Z481,(R (R Z4775 u8 8) u72 72),Z481,Z481⟩,⟨Z1329,(R Z6860 u68 68),Z1329,Z1329⟩,⟨Z2402,(R (R Z7757 u34 34) u98 98),Z2402,Z2402⟩,Z3209⟩,⟨⟨Z686,(R Z5091 u22 22),Z686,Z686⟩,⟨Z1535,(R (R Z7072 u34 34) u98 98),Z1535,Z1535⟩,Z2626,Z3420⟩,⟨⟨Z830,(R (R Z6131 u34 34) u98 98),Z830,Z830⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7267,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,Z2815,Z3694⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4104,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1151,(R (R Z6718 u68 68) u85 85),Z1151,Z1151⟩,⟨(R u44 Z2233 44),(R Z7606 u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z511,(R (R (R Z4806 u8 8) u22 22) u72 72),Z511,Z511⟩,⟨(R u91 Z1382 91),Z6915,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2437,Z7788,Z2437,Z2437⟩,(R u128 Z3295 128)⟩,⟨⟨(R Z718 u77 77),Z5403,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u27 Z1572 27),Z7125,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u36 Z2655 36),Z3489⟩,⟨⟨Z920,Z6320,Z920,Z920⟩,⟨(R u101 Z1899 101),(R (R Z7434 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2860,Z3786⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4632,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1196 u85 85),(R Z6784 u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2307 101),Z7662,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z576,(R (R Z4882 u8 8) u72 72),Z576,Z576⟩,⟨(R u27 Z1401 27),Z6986,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2476,(R u128 Z3315 128)⟩,⟨⟨Z758,Z5854,Z758,Z758⟩,⟨Z1623,Z7149,Z1623,Z1623⟩,(R Z2696 u100 100),Z3548⟩,⟨⟨(R u91 Z971 91),Z6500,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),Z7458,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2892,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1033,Z6590,Z1033,Z1033⟩,⟨Z2117,(R (R Z7523 u34 34) u98 98),Z2117,Z2117⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4751 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1251 u72 72),(R (R (R Z6843 u34 34) u68 68) u98 98),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2377,(R (R Z7736 u34 34) u98 98),Z2377,Z2377⟩,Z3192⟩,⟨⟨(R u13 Z674 13),Z5025,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R (R Z1498 u77 77) u85 85),Z7022,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,Z2585,Z3380⟩,⟨⟨(R Z802 u8 8),Z6066,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7249 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2780,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4020 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,Z6623,Z1137,Z1137⟩,⟨Z2214,(R (R (R Z7588 u34 34) u85 85) u98 98),Z2214,Z2214⟩,(R u57 Z2953 57)⟩,⟨⟨Z486,(R (R Z4781 u8 8) u72 72),Z486,Z486⟩,⟨Z1345,(R Z6881 u68 68),Z1345,Z1345⟩,⟨Z2414,(R (R Z7763 u34 34) u98 98),Z2414,Z2414⟩,(R Z3234 u64 64)⟩,⟨⟨Z690,Z5106,Z690,Z690⟩,⟨Z1546,Z7080,Z1546,Z1546⟩,Z2639,Z3446⟩,⟨⟨Z852,Z6151,Z852,Z852⟩,⟨(R u36 Z1837 36),(R (R Z7401 u34 34) u98 98),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2828,Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4163,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,(R Z6723 u68 68),Z1158,Z1158⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z7610 u85 85),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4815 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),Z6938,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2444,Z7803,Z2444,Z2444⟩,(R u128 Z3301 128)⟩,⟨⟨(R Z722 u77 77),(R Z5431 u22 22),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u91 Z1586 91),(R (R Z7131 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u36 Z2661 36),Z3496⟩,⟨⟨Z930,(R (R (R Z6409 u34 34) u85 85) u98 98),Z930,Z930⟩,⟨(R (R u101 Z1904 101) u103 103),Z7442,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,Z2866,Z3810⟩⟩,⟨⟨⟨Z290,Z4680,Z290,Z290⟩,⟨(R Z1200 u85 85),(R (R (R Z6796 u34 34) u68 68) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2325 u77 77),(R (R Z7689 u34 34) u98 98),(R Z2325 u77 77),(R Z2325 u77 77)⟩,(R u121 Z3138 121)⟩,⟨⟨Z592,Z4904,Z592,Z592⟩,⟨(R u91 Z1422 91),(R (R Z6993 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2490 57),Z3323⟩,⟨⟨Z770,(R (R (R Z5989 u34 34) u68 68) u98 98),Z770,Z770⟩,⟨Z1635,(R (R Z7192 u34 34) u98 98),Z1635,Z1635⟩,(R u37 Z2703 37),Z3564⟩,⟨⟨(R u91 Z980 91),(R (R Z6537 u34 34) u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1974 37),Z7464,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u128 Z2896 128),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3980 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u68 68),Z6605,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u44 Z2130 44),(R (R Z7529 u34 34) u98 98),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z415 1),(R (R Z4756 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6848 u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2381,(R (R Z7742 u34 34) u98 98),Z2381,Z2381⟩,(R u128 Z3197 128)⟩,⟨⟨(R u13 Z678 13),(R Z5058 u22 22),(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1504,Z7034,Z1504,Z1504⟩,(R Z2591 u98 98),Z3386⟩,⟨⟨Z807,Z6111,Z807,Z807⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z7254 u34 34) u98 98),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2801,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4026 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,Z6667,Z1141,Z1141⟩,⟨(R Z2221 u108 108),(R (R (R Z7593 u34 34) u85 85) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z498,(R (R Z4785 u8 8) u72 72),Z498,Z498⟩,⟨Z1356,Z6892,Z1356,Z1356⟩,⟨Z2427,Z7771,Z2427,Z2427⟩,(R u128 Z3246 128)⟩,⟨⟨Z710,Z5196,Z710,Z710⟩,⟨Z1551,(R Z7099 u85 85),Z1551,Z1551⟩,Z2646,Z3469⟩,⟨⟨Z883,(R (R Z6194 u34 34) u98 98),Z883,Z883⟩,⟨(R u37 Z1882 37),Z7408,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2841,Z3750⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4304,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1174,(R Z6740 u68 68),Z1174,Z1174⟩,⟨Z2276,(R (R Z7633 u34 34) u98 98),Z2276,Z2276⟩,(R u128 Z3089 128)⟩,⟨⟨(R u91 Z554 91),(R (R Z4826 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),Z6951,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2453 44),Z7809,(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u13 Z728 13),(R Z5447 u22 22),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨(R u91 Z1596 91),(R (R Z7135 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u36 Z2667 36),Z3519⟩,⟨⟨Z934,(R Z6414 u85 85),Z934,Z934⟩,⟨(R u101 Z1939 101),(R (R Z7448 u34 34) u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2875,Z3816⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4712,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1210,(R (R (R (R Z6808 u34 34) u68 68) u85 85) u98 98),Z1210,Z1210⟩,⟨Z2348,(R (R Z7694 u34 34) u98 98),Z2348,Z2348⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z614 u108 108),Z4917,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1426 91),(R (R Z6998 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2529 121),Z3339⟩,⟨⟨(R Z774 u77 77),(R Z5996 u68 68),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1644,Z7200,Z1644,Z1644⟩,(R u101 Z2732 101),Z3574⟩,⟨⟨Z1001,(R (R Z6546 u34 34) u98 98),Z1001,Z1001⟩,⟨(R (R Z2035 u8 8) u38 38),Z7476,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 Z2900 128),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1011,(R (R Z6555 u34 34) u98 98),Z1011,Z1011⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z7491 u34 34) u85 85) u98 98),(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,(R u128 Z2905 128)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4738 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z6821 u68 68),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R Z2355 u38 38),Z7701,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3175⟩,⟨⟨(R u13 (R Z640 u5 5) 13),(R Z4957 u22 22),(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u13 Z1455 13),Z7006,(R u13 Z1455 13),(R u13 Z1455 13)⟩,Z2554,Z3355⟩,⟨⟨Z784,(R Z6014 u68 68),Z784,Z784⟩,⟨(R u128 Z1650 128),(R (R (R Z7217 u34 34) u85 85) u98 98),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2753,Z3598⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1066 u5 5) u22 22),Z6612,(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7541,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z2946⟩,⟨⟨Z459,(R (R (R Z4769 u8 8) u22 22) u72 72),Z459,Z459⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6857 u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2392,(R (R Z7754 u34 34) u98 98),Z2392,Z2392⟩,Z3202⟩,⟨⟨Z683,Z5079,Z683,Z683⟩,⟨(R Z1524 u22 22),Z7047,(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2618,Z3415⟩,⟨⟨(R Z827 u72 72),Z6126,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7262,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,Z2806,Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4040 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1146 u85 85),Z6702,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2229 44),(R Z7600 u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z508,(R (R (R Z4801 u8 8) u22 22) u72 72),Z508,Z508⟩,⟨(R u91 Z1379 91),(R (R Z6907 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2434 u103 103),Z7783,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u128 Z3292 128)⟩,⟨⟨Z715,Z5334,Z715,Z715⟩,⟨(R u27 Z1564 27),Z7119,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2651,Z3475⟩,⟨⟨(R Z908 u22 22),(R (R Z6312 u34 34) u98 98),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1891 101),(R Z7420 u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2856 u103 103),Z3775⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4524,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,(R Z6756 u68 68),Z1193,Z1193⟩,⟨(R u37 Z2287 37),(R (R Z7648 u34 34) u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u44 Z569 44),(R (R Z4852 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u27 Z1398 27),(R (R Z6972 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2470,Z7835,Z2470,Z2470⟩,(R u128 Z3311 128)⟩,⟨⟨Z749,Z5525,Z749,Z749⟩,⟨Z1614,Z7143,Z1614,Z1614⟩,Z2691,Z3539⟩,⟨⟨(R u91 Z964 91),(R (R Z6456 u34 34) u98 98),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1961 37),Z7455,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2889,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,(R (R Z6562 u34 34) u98 98),Z1026,Z1026⟩,⟨(R u121 Z2102 121),Z7504,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z326 u5 5),(R (R Z4743 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1248 u72 72),(R (R (R Z6839 u34 34) u68 68) u98 98),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2372,Z7725,Z2372,Z2372⟩,(R u128 Z3186 128)⟩,⟨⟨Z671,Z5003,Z671,Z671⟩,⟨(R (R Z1494 u77 77) u85 85),Z7012,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,Z2574,Z3375⟩,⟨⟨(R Z798 u8 8),Z6030,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1659,(R (R Z7238 u34 34) u98 98),Z1659,Z1659⟩,(R (R Z2777 u22 22) u38 38),Z3613⟩⟩,⟨⟨⟨Z35,(R (R Z4004 u8 8) u72 72),Z35,Z35⟩,⟨Z1134,Z6620,Z1134,Z1134⟩,⟨(R u44 Z2175 44),(R (R (R Z7568 u34 34) u85 85) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z482,(R (R Z4776 u8 8) u72 72),Z482,Z482⟩,⟨Z1330,(R Z6861 u68 68),Z1330,Z1330⟩,⟨Z2404,(R (R Z7759 u34 34) u98 98),Z2404,Z2404⟩,Z3211⟩,⟨⟨Z687,(R Z5093 u22 22),Z687,Z687⟩,⟨Z1540,Z7073,Z1540,Z1540⟩,Z2627,Z3441⟩,⟨⟨(R u1 Z836 1),Z6136,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u36 Z1828 36),Z7269,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2817,Z3696⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4112,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1152,(R Z6720 u68 68),Z1152,Z1152⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z7607 u85 85),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z6935,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2439,Z7789,Z2439,Z2439⟩,(R u128 Z3296 128)⟩,⟨⟨(R Z719 u77 77),Z5404,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u91 Z1580 91),Z7126,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2656,Z3491⟩,⟨⟨Z921,(R (R Z6362 u34 34) u98 98),Z921,Z921⟩,⟨(R u101 Z1901 101),Z7435,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2862,Z3787⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4640,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1197 u85 85),(R Z6785 u68 68),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2310 101),Z7663,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u44 Z578 44),(R (R Z4885 u8 8) u72 72),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1402 27),Z6987,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u128 Z2477 128),(R u128 Z3316 128)⟩,⟨⟨Z759,(R Z5954 u68 68),Z759,Z759⟩,⟨(R Z1628 u64 64),Z7150,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R Z2698 u100 100),Z3550⟩,⟨⟨(R u91 Z973 91),Z6518,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1971 37),Z7459,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z2893 128),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3976 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u68 68),Z6592,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u44 Z2118 44),(R (R Z7525 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z352 u103 103),(R (R Z4752 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1252 u72 72),(R (R (R Z6844 u34 34) u68 68) u98 98),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2378,(R (R Z7737 u34 34) u98 98),Z2378,Z2378⟩,Z3194⟩,⟨⟨(R u13 Z675 13),Z5026,(R u13 Z675 13),(R u13 Z675 13)⟩,⟨(R (R Z1499 u77 77) u85 85),Z7025,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,(R Z2588 u98 98),Z3382⟩,⟨⟨(R Z803 u8 8),Z6068,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7251 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2781,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4022 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1138,Z6624,Z1138,Z1138⟩,⟨(R Z2217 u108 108),(R (R (R Z7589 u34 34) u85 85) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z489,(R (R Z4782 u8 8) u72 72),Z489,Z489⟩,⟨Z1350,Z6886,Z1350,Z1350⟩,⟨Z2415,(R (R Z7764 u34 34) u98 98),Z2415,Z2415⟩,(R u128 Z3239 128)⟩,⟨⟨Z691,Z5127,Z691,Z691⟩,⟨Z1547,(R (R Z7085 u34 34) u98 98),Z1547,Z1547⟩,Z2641,Z3447⟩,⟨⟨(R u65 Z859 65),Z6154,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z7402,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2829,Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4195 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,(R Z6728 u68 68),Z1164,Z1164⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z7621 u85 85),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4817 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1388 91),Z6940,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2446 44),Z7804,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u128 Z3302 128)⟩,⟨⟨Z724,(R Z5432 u22 22),Z724,Z724⟩,⟨(R u91 Z1590 91),(R (R Z7132 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2662,Z3508⟩,⟨⟨Z931,(R (R (R Z6410 u34 34) u85 85) u98 98),Z931,Z931⟩,⟨(R u101 Z1933 101),(R (R Z7444 u34 34) u98 98),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2869,Z3811⟩⟩,⟨⟨⟨Z293,Z4684,Z293,Z293⟩,⟨Z1201,(R Z6798 u68 68),Z1201,Z1201⟩,⟨Z2329,(R (R Z7691 u34 34) u98 98),Z2329,Z2329⟩,(R u121 Z3142 121)⟩,⟨⟨Z603,(R Z4906 u22 22),Z603,Z603⟩,⟨(R u91 Z1423 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2497 57),Z3325⟩,⟨⟨(R Z771 u77 77),(R (R (R Z5990 u34 34) u68 68) u98 98),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u128 Z1641 128),Z7193,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u37 Z2710 37),Z3566⟩,⟨⟨Z985,(R (R Z6538 u34 34) u98 98),Z985,Z985⟩,⟨Z2011,Z7465,Z2011,Z2011⟩,Z2897,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3984 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u68 68),Z6607,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2150,Z7531,Z2150,Z2150⟩,(R u121 Z2942 121)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z4757 u8 8) u72 72),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6850 u68 68),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2382,(R (R Z7743 u34 34) u98 98),Z2382,Z2382⟩,(R u128 Z3198 128)⟩,⟨⟨(R u13 Z679 13),Z5061,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1507,Z7038,Z1507,Z1507⟩,(R Z2592 u98 98),Z3388⟩,⟨⟨Z810,Z6114,Z810,Z810⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7255 u34 34) u98 98),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2802,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4028 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u85 85),Z6690,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2222,(R (R (R Z7594 u34 34) u85 85) u98 98),Z2222,Z2222⟩,(R u121 Z2976 121)⟩,⟨⟨Z501,(R (R Z4787 u8 8) u72 72),Z501,Z501⟩,⟨Z1357,Z6893,Z1357,Z1357⟩,⟨(R Z2429 u103 103),Z7772,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u128 Z3247 128)⟩,⟨⟨Z711,(R Z5210 u22 22),Z711,Z711⟩,⟨Z1552,(R Z7102 u85 85),Z1552,Z1552⟩,Z2647,Z3470⟩,⟨⟨Z898,(R (R Z6196 u34 34) u98 98),Z898,Z898⟩,⟨(R u37 Z1883 37),Z7409,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2845,Z3752⟩⟩,⟨⟨⟨Z149,(R Z4323 u22 22),Z149,Z149⟩,⟨Z1180,(R Z6750 u68 68),Z1180,Z1180⟩,⟨(R u37 Z2278 37),(R (R Z7643 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u91 Z555 91),(R (R Z4838 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2463,Z7810,Z2463,Z2463⟩,(R u128 Z3306 128)⟩,⟨⟨Z729,(R Z5452 u22 22),Z729,Z729⟩,⟨(R u91 Z1597 91),Z7137,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2675,Z3521⟩,⟨⟨Z935,(R Z6426 u85 85),Z935,Z935⟩,⟨(R u101 Z1940 101),(R (R Z7449 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2878,Z3817⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z4733 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1219,(R (R Z6810 u68 68) u85 85),Z1219,Z1219⟩,⟨(R Z2350 u38 38),(R (R Z7695 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4928,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1427 91),(R (R Z6999 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2537,Z3341⟩,⟨⟨(R Z776 u77 77),(R Z5998 u68 68),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1646,(R (R Z7205 u34 34) u98 98),Z1646,Z1646⟩,(R u101 Z2734 101),Z3575⟩,⟨⟨Z1002,(R (R Z6548 u34 34) u98 98),Z1002,Z1002⟩,⟨(R (R Z2058 u100 100) u103 103),Z7477,(R (R Z2058 u100 100) u103 103),(R (R Z2058 u100 100) u103 103)⟩,Z2901,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27276 ok27276)
