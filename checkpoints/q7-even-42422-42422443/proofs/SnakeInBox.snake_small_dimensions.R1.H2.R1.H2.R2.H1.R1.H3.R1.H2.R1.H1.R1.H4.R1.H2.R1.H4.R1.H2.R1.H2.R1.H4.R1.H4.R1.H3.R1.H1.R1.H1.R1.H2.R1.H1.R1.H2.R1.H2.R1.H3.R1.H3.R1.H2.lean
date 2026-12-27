import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s32204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 86871887822876) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197630113) (lf 1062963873282097232) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859795) (lf 8707755018878469062716) (lf 1859795) (lf 1859795))) (node (node (lf 7305658333200028598407) (lf 16107724912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (node (lf 5436465167) (lf 108860778528776) (lf 5436465167) (lf 5436465167)) (lf 17249050861)) (node (node (lf 7822230218758660702340) (lf 136350985707640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 936847137911209992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1007707) (lf 6493974567954688507918) (lf 1007707) (lf 1007707)) (lf 3514795)) (node (node (lf 10805813397) (lf 1144021520621748288) (lf 10805813397) (lf 10805813397)) (node (lf 68723570810909) (lf 738678307805233184) (lf 68723570810909) (lf 68723570810909)) (node (lf 1941613) (lf 7231862355198526914592) (lf 1941613) (lf 1941613)) (lf 3326257))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 5903588682303826657288) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712114405) (lf 129755660517446) (lf 16712114405) (lf 16712114405))) (node (node (lf 900812294652502150) (lf 83572212629528) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416622121) (lf 6862891440528599253016) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 8707502790911056789516) (lf 5704933395) (lf 5704933395)) (lf 2089151)) (node (node (lf 18143619768341) (lf 1135014320159031342) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466535) (lf 882803942651101196) (lf 1466535) (lf 1466535)) (node (lf 193520556703776) (lf 103363622961166) (lf 193520556703776) (lf 193520556703776)) (lf 3211535)) (node (node (lf 10551816850933027094542) (lf 1135023667417153620) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139100905906333) (lf 936847139790258212) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135039063399415980) (lf 9445615759235775758368) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 11543863363) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 17047060606) (lf 101716168319113) (lf 101716168319113)) (node (lf 98531217821735768159698950) (lf 6051198663690790535176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023639)) (node (node (lf 1216014782356905990) (lf 1080949681804935196) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 132503030833321) (lf 1080966176693944378) (lf 132503030833321) (lf 132503030833321)) (node (lf 2007253) (lf 7305649320498383061004) (lf 2007253) (lf 2007253)) (lf 70926889525313)) (node (node (lf 101715631349909) (lf 1144021519816441908) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825541145) (lf 806234502782550030) (lf 3825541145) (lf 3825541145)) (node (lf 64328745918501) (lf 7305631310497920057364) (lf 64328745918501) (lf 64328745918501)) (lf 3244315)) (node (node (lf 53330676293661) (lf 136352529055840) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 11812134960) (lf 12953575611) (lf 12953575611)) (node (lf 139653682086062) (lf 7305757420083579682852) (lf 139653682086062) (lf 139653682086062)) (lf 3293515))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 97318390243469) (lf 12483035194) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 7231862342004387381256) (lf 114912455614601) (lf 114912455614601)) (lf 17114833147)) (node (node (lf 29138736029715) (lf 1080971124227833896) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466531) (lf 9372081032898448162936) (lf 1466531) (lf 1466531)) (node (lf 14430150857) (lf 114358605185036) (lf 14430150857) (lf 14430150857)) (lf 141303956250817)) (node (node (lf 1270064576834289692) (lf 954868683447631936) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 499771) (lf 806234503185203220) (lf 499771) (lf 499771)) (node (lf 1099004218327990436) (lf 103364025614356) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424553)) (node (node (lf 811043) (lf 1135039056821846128) (lf 811043) (lf 811043)) (node (lf 70922862567473) (lf 1153029268759904324) (lf 70922862567473) (lf 70922862567473)) (node (lf 1153054011597390000) (lf 103365904662576) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3539287)))) (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 109961632350236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595480224) (lf 1153035862407045200) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2007157) (lf 140750105870396) (lf 2007157) (lf 2007157))) (node (node (lf 9740061028098481635332) (lf 16913031292) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154436111) (lf 16643981408) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 8707800026287440527368) (lf 62128917192777) (lf 62128917192777)) (lf 139104664527037)) (node (node (lf 1677910035) (lf 139649520590974) (lf 1677910035) (lf 1677910035)) (node (lf 466967) (lf 16577003528) (lf 466967) (lf 466967)) (node (lf 16913170588) (lf 7674566188674247294990) (lf 16913170588) (lf 16913170588)) (lf 3211529)) (node (node (lf 10537312397) (lf 109964249792584) (lf 10537312397) (lf 10537312397)) (node (lf 11658900736126696718364) (lf 936847139521822752) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1639371844329750628) (lf 9445471644047699640352) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3506485))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 11275075624) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276696404162) (lf 7305541231908302716936) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16980549845) (lf 140751448047696) (lf 16980549845) (lf 16980549845))) (node (node (lf 1155085) (lf 1080947482781679640) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430824) (lf 1144000075715575836) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (lf 70927023841377)) (node (node (lf 31337759285257) (lf 900818890849321012) (lf 31337759285257) (lf 31337759285257)) (node (lf 1368215) (lf 1112497969007476748) (lf 1368215) (lf 1368215)) (node (lf 6913040483) (lf 8707745986390446866446) (lf 6913040483) (lf 6913040483)) (lf 3326223)) (node (node (lf 10805829775) (lf 1035945571368353878) (lf 10805829775) (lf 10805829775)) (node (lf 9298023808194401632412) (lf 11006828580) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17114734827) (lf 9445624766435030515744) (lf 17114734827) (lf 17114734827)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 10470121500) (lf 9463472261) (lf 9463472261)) (node (lf 792726454291169416) (lf 11677728814) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1035937878814244998) (lf 7305577260705321746440) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13872528070710259515448)) (node (node (lf 86871016292486) (lf 900806796221415454) (lf 86871016292486) (lf 86871016292486)) (node (lf 8855301943827497320616) (lf 1144019870012129344) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443416773) (lf 96766418878476) (lf 16443416773) (lf 16443416773)) (lf 70926620958785)) (node (node (lf 101715631349897) (lf 954865384912748602) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622761) (lf 846775145766289422) (lf 12416622761) (lf 12416622761)) (node (lf 13134604257418382426148) (lf 9445453623052120358932) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178785)) (node (node (lf 10625756967207516225564) (lf 139651063988320) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 12616958003) (lf 12819325103) (lf 12819325103)) (node (lf 62129722499121) (lf 107763145932836) (lf 62129722499121) (lf 62129722499121)) (lf 3244369))) (node (node (node (lf 1543626759) (lf 12886040640) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577741) (lf 109964048269376) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 7231916385199915925512) (lf 13490495625) (lf 13490495625)) (lf 16846250171)) (node (node (lf 46732801155093) (lf 107214062059566) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661720085) (lf 806222407751811080) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430052505) (lf 140746884644876) (lf 14430052505) (lf 14430052505)) (lf 1157564758855909568)) (node (node (lf 2214830101) (lf 105562445185088) (lf 2214830101) (lf 2214830101)) (node (lf 1126004373065261234) (lf 1112497969544347668) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1612353544697692198) (lf 8707745989688981749780) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3162411)) (node (node (lf 1351717) (lf 1135043458626453624) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 13288128563) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 811091) (lf 8707746005082144538672) (lf 811091) (lf 811091)) (lf 3490145)))) (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154436131) (lf 98966650126366) (lf 3154436131) (lf 3154436131)) (node (lf 565315) (lf 15838666860) (lf 565315) (lf 565315)) (node (lf 8121131061) (lf 114362363281476) (lf 8121131061) (lf 8121131061))) (node (node (lf 9740205152083657170950) (lf 94568201674776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (node (lf 1513271053890756680) (lf 9445795890026731372552) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2089087)) (node (node (lf 5838659603) (lf 900815592314437678) (lf 5838659603) (lf 5838659603)) (node (lf 974871) (lf 806222408020246540) (lf 974871) (lf 974871)) (node (lf 17114521759) (lf 7231862345302922264590) (lf 17114521759) (lf 17114521759)) (lf 3326217)) (node (node (lf 1302559) (lf 1135017070347386952) (lf 1302559) (lf 1302559)) (node (lf 139100906021021) (lf 16577200160) (lf 139100906021021) (lf 139100906021021)) (node (lf 139104127639781) (lf 8707655924293503942688) (lf 139104127639781) (lf 139104127639781)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920724715757726105608) (lf 12081004596) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026937276495052932) (lf 5460875831733246869512) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16443416757)) (node (node (lf 147336437276676) (lf 94568470110236) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369155863667154984) (lf 6862999530218191224862) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 64327135043605) (lf 8707529812508821061644) (lf 64327135043605) (lf 64327135043605)) (lf 70927023808577)) (node (node (lf 10330428896601853558792) (lf 107214464090164) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 9396215820) (lf 1515577) (lf 1515577)) (node (lf 15772475619) (lf 114358739402766) (lf 15772475619) (lf 15772475619)) (lf 3277077)) (node (node (lf 855771900802154638) (lf 1144031962425442390) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362592315) (lf 891809487940640816) (lf 4362592315) (lf 4362592315)) (node (lf 17114734767) (lf 129753110380576) (lf 17114734767) (lf 17114734767)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 13087522846) (lf 10000375941) (lf 10000375941)) (node (lf 3959808035) (lf 102266661453876) (lf 3959808035) (lf 3959808035)) (node (lf 44535120453701) (lf 6051252706886319079432) (lf 44535120453701) (lf 44535120453701)) (lf 16712114361)) (node (node (lf 1204243) (lf 1116979578335592478) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863656) (lf 8855301948771138011194) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1540295949585891350) (lf 103363488743436) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 141304359002361)) (node (node (lf 6789122479188201341064) (lf 1035930178205564986) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 1112497969141694478) (lf 12953526425) (lf 12953526425)) (node (lf 125909316706469) (lf 90169885884436) (lf 125909316706469) (lf 125909316706469)) (lf 3326241)) (node (node (lf 88521290514584) (lf 1135032463510175844) (lf 88521290514584) (lf 88521290514584)) (node (lf 17114325167) (lf 1062952878165819452) (lf 17114325167) (lf 17114325167)) (node (lf 16175177937) (lf 9445624768634053771300) (lf 16175177937) (lf 16175177937)) (lf 3391829))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884109) (lf 131954281152576) (lf 130304812884109) (lf 130304812884109)) (node (lf 745551) (lf 7231970428395444469768) (lf 745551) (lf 745551)) (lf 70926889492541)) (node (node (lf 83418980840616371454885892) (lf 105564660129856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568007182266614972436) (lf 720650715156185096) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852185) (lf 6493920524759159963662) (lf 16711852185) (lf 16711852185)) (lf 3227907)) (node (node (lf 4093878293) (lf 1035935129564659776) (lf 4093878293) (lf 4093878293)) (node (lf 1548349) (lf 12013699092) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 9445624759837960749076) (lf 1925227) (lf 1925227)) (lf 3309867)) (node (node (lf 10773132748219717271556) (lf 1144052856904466556) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 106115557171377) (lf 1062958375723958342) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007251) (lf 114361021104176) (lf 2007251) (lf 2007251)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 131951999451166) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 17180917879) (lf 1630403) (lf 1630403)) (node (lf 7852564565) (lf 140750642741316) (lf 7852564565) (lf 7852564565))) (node (node (lf 756688309476966532) (lf 864774700667502616) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745419407) (lf 138555109113976) (lf 11745419407) (lf 11745419407)) (node (lf 1966289) (lf 6493893502061884063756) (lf 1966289) (lf 1966289)) (lf 2105599)) (node (node (lf 14429642899) (lf 107214061436974) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 806234502648332300) (lf 1515687) (lf 1515687)) (node (lf 17047404702) (lf 96766553096206) (lf 17047404702) (lf 17047404702)) (lf 3260685)) (node (node (lf 18144022421519) (lf 116561319559252) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472861) (lf 1112485875990003748) (lf 139101174472861) (lf 139101174472861)) (node (lf 139104396091565) (lf 103364830920736) (lf 139104396091565) (lf 139104396091565)) (lf 3195197))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 1409120) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768226848834) (lf 7305550239107557474312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 974935)) (node (node (lf 94568470126730) (lf 837755301926486044) (lf 94568470126730) (lf 94568470126730)) (node (lf 106114751783081) (lf 6641611585233067819048) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916693) (lf 7674566187574735667212) (lf 14295916693) (lf 14295916693)) (lf 70926889590897)) (node (node (lf 88520954929289) (lf 1116999922052169780) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639541) (lf 666610813599121422) (lf 8120639541) (lf 8120639541)) (node (lf 59930162520133) (lf 140747018862606) (lf 59930162520133) (lf 59930162520133)) (lf 3490073)) (node (node (lf 35736342749209) (lf 126456924258400) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341883) (lf 936847140595564592) (lf 8523341883) (lf 8523341883)) (node (lf 139654084772070) (lf 96768029491236) (lf 139654084772070) (lf 139654084772070)) (lf 3227975))) (node (node (node (lf 13221666949) (lf 1597612) (lf 13221666949) (lf 13221666949)) (node (lf 163834346553390) (lf 131953475846196) (lf 163834346553390) (lf 163834346553390)) (node (lf 114912455614661) (lf 7305631303900850290696) (lf 114912455614661) (lf 114912455614661)) (lf 8389615707)) (node (node (lf 14161191059) (lf 864783496760524840) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 9372081002112122585152) (lf 417827) (lf 417827)) (node (lf 14430036119) (lf 7674737324360576057356) (lf 14430036119) (lf 14430036119)) (lf 141304358904001)) (node (node (lf 6107389983) (lf 1135009370007896122) (lf 6107389983) (lf 6107389983)) (node (lf 16711622809) (lf 9530433550) (lf 16711622809) (lf 16711622809)) (node (lf 134705543946405) (lf 8707655917696434176020) (lf 134705543946405) (lf 134705543946405)) (lf 3309861)) (node (node (lf 105563922071704) (lf 1135033559263707238) (lf 105563922071704) (lf 105563922071704)) (node (lf 70922862583869) (lf 13154803780) (lf 70922862583869) (lf 70922862583869)) (node (lf 16174948529) (lf 129753378816036) (lf 16174948529) (lf 16174948529)) (lf 3408215))) (node (node (node (lf 11208351879) (lf 15301959780) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877965025420) (lf 13422559304) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315)) (lf 16980599021)) (node (node (lf 117108525670533) (lf 125355869429860) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460773) (lf 846775145363636232) (lf 134702859460773) (lf 134702859460773)) (node (lf 136353804877976) (lf 81373390077966) (lf 136353804877976) (lf 136353804877976)) (lf 3318163)) (node (node (lf 33537319477261) (lf 1116999922857476160) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 1112518860265586708) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906726115) (lf 129752305074196) (lf 15906726115) (lf 15906726115)) (lf 3178801)) (node (node (lf 99517413531813) (lf 105563317338136) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728417) (lf 13959299123) (lf 141300197728417) (lf 141300197728417)) (node (lf 2023635) (lf 7305793462074738245692) (lf 2023635) (lf 2023635)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 92369446043676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7121298999747529801888) (lf 1112518864292118608) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859763) (lf 9445624781828193304636) (lf 1859763) (lf 1859763))) (node (node (lf 1122313) (lf 16644137080) (lf 1122313) (lf 1122313)) (node (lf 3288719375) (lf 131955757547606) (lf 3288719375) (lf 3288719375)) (node (lf 5302181903) (lf 8707754990291166740488) (lf 5302181903) (lf 5302181903)) (lf 141304224653501)) (node (node (lf 7822230220957683957892) (lf 136352529481848) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 1112503466297262088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980287645) (lf 6936696425724523053070) (lf 16980287645) (lf 16980287645)) (lf 3547567)) (node (node (lf 103914654638221) (lf 954873081494143048) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658630518499585720348) (lf 1112479278651703328) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 62129722712165) (lf 7674584212968361459744) (lf 62129722712165) (lf 62129722712165)) (lf 3375413))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 102265856147496) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868501719538221060) (lf 6051162634893771505672) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712114389) (lf 140750776959046) (lf 16712114389) (lf 16712114389))) (node (node (lf 900812294652502148) (lf 107212585041944) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62125695688745) (lf 774711505085333528) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 9445372553860781031436) (lf 6107619411) (lf 6107619411)) (lf 2105473)) (node (node (lf 13745439023113) (lf 837768496066019380) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466519) (lf 891789696731340812) (lf 1466519) (lf 1466519)) (node (lf 193522637217824) (lf 7305793436785970806798) (lf 193522637217824) (lf 193522637217824)) (lf 3244303)) (node (node (lf 88521357582479) (lf 1144030862913814612) (lf 88521357582479) (lf 88521357582479)) (node (lf 7084401006900703232156) (lf 1112503468176310308) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1135037413930598572) (lf 7674737335355692335136) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 10201686040) (lf 2483200005) (lf 2483200005)) (node (lf 101716705222793) (lf 98967723868206) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 6493920521460625080328) (lf 127008023060679) (lf 127008023060679)) (lf 2039929)) (node (node (lf 1216014783430647814) (lf 1116978478823964700) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132504104607917) (lf 105564659777600) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745045) (lf 7674584201973245181964) (lf 1745045) (lf 1745045)) (lf 70926889394241)) (node (node (lf 10805780629) (lf 864793392365174842) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 792711603165724686) (lf 8120639529) (lf 8120639529)) (node (lf 59930162274341) (lf 7674566191972782178324) (lf 59930162274341) (lf 59930162274341)) (lf 3277083)) (node (node (lf 53330676293657) (lf 138547794247776) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 16577331248) (lf 12953575599) (lf 12953575599)) (node (lf 1974385) (lf 103365099356196) (lf 1974385) (lf 1974385)) (lf 3342667))) (node (node (node (lf 1543577607) (lf 12483387450) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577765) (lf 125356808634426) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 7305649318299359805448) (lf 13490512009) (lf 13490512009)) (lf 16980599019)) (node (node (lf 46730922074131) (lf 1116999921246863400) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466515) (lf 630578718045208584) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 8707800028486463782924) (lf 16711868629) (lf 16711868629)) (lf 1157564759124410608)) (node (node (lf 1270064576834273298) (lf 954870336271843392) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 516155) (lf 806241100255068180) (lf 516155) (lf 516155)) (node (lf 9003074083391570215076) (lf 8707709960891962720276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457321)) (node (node (lf 11208532131) (lf 1135039060579942512) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567457) (lf 1153057307447263300) (lf 70922862567457) (lf 70922862567457)) (node (lf 958547) (lf 9445579739234849751088) (lf 958547) (lf 958547)) (lf 3318163)))) (node (node (node (node (lf 286727) (lf 3342701) (lf 286727) (lf 286727)) (node (lf 2751782947) (lf 10469769244) (lf 2751782947) (lf 2751782947)) (node (lf 9445602264933327044768) (lf 1153057308252569680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8389599349) (lf 9445795918614033694780) (lf 8389599349) (lf 8389599349))) (node (node (lf 9740205143286557491204) (lf 17046790270) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228243471) (lf 16912449632) (lf 4228243471) (lf 4228243471)) (node (lf 1513262256791076936) (lf 9445669789237164769288) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549821)) (node (node (lf 2080579607) (lf 139651064365182) (lf 2080579607) (lf 2080579607)) (node (lf 417815) (lf 1062947927477813256) (lf 417815) (lf 417815)) (node (lf 2064540) (lf 87970459942926) (lf 2064540) (lf 2064540)) (lf 3227913)) (node (node (lf 12684861589) (lf 1035937874786959432) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472891) (lf 10737836064) (lf 139101174472891) (lf 139101174472891)) (node (lf 1639378441600868458) (lf 7231916398394055458848) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3522869))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 31339370061833) (lf 125355600674856) (lf 31339370061833) (lf 31339370061833)) (node (lf 954873085387358340) (lf 7674476113383164837896) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16980549813) (lf 9445795929609149972560) (lf 16980549813) (lf 16980549813))) (node (node (lf 147336437276676) (lf 1134990678310223896) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369155862660497448) (lf 8855464061865049227292) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 963886882651390098) (lf 7305577262904345001996) (lf 963886882651390098) (lf 963886882651390098)) (lf 70927023841345)) (node (node (lf 31338296188937) (lf 954862086377865268) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023591) (lf 936847138179645452) (lf 2023591) (lf 2023591)) (node (lf 6778806307) (lf 108861181181966) (lf 6778806307) (lf 6778806307)) (lf 3178773)) (node (node (lf 12819112095) (lf 1080981567642140758) (lf 12819112095) (lf 12819112095)) (node (lf 9298010295745849426076) (lf 16577232932) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16175161519) (lf 114359947362336) (lf 16175161519) (lf 16175161519)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 131953073193006) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 7674512142180183867400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1693419988264583224)) (node (node (lf 95667109314694) (lf 954849991749959710) (lf 95667109314694) (lf 95667109314694)) (node (lf 1080961229026328744) (lf 1117002670294368328) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295802005) (lf 8707655913298387664908) (lf 14295802005) (lf 14295802005)) (lf 70926084087873)) (node (node (lf 10805780617) (lf 963872584167505978) (lf 10805780617) (lf 10805780617)) (node (lf 12416622745) (lf 882803942785318926) (lf 12416622745) (lf 12416622745)) (node (lf 13134604253569890156580) (lf 6936714443421567451156) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211553)) (node (node (lf 10625756967207516209176) (lf 1080989264223535204) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 12617932860) (lf 12819325087) (lf 12819325087)) (node (lf 70926083956785) (lf 8707745998485074772004) (lf 70926083956785) (lf 70926083956785)) (lf 3293521))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 116561118134336) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 7674638242969750470664) (lf 14027399305) (lf 14027399305)) (lf 1144052860663447738)) (node (node (lf 46732801187861) (lf 98967590363188) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299797) (lf 806225706286743560) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711868569) (lf 9445795892225754628108) (lf 16711868569) (lf 16711868569)) (lf 1157563659344281792)) (node (node (lf 2214830093) (lf 107215269396544) (lf 2214830093) (lf 2214830093)) (node (lf 1126004373065261234) (lf 936847138716516372) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504007367) (lf 7674737328758622568468) (lf 15504007367) (lf 15504007367)) (lf 3195179)) (node (node (lf 55528088969251) (lf 1144050654123114616) (lf 55528088969251) (lf 55528088969251)) (node (lf 96718788228421268019740704) (lf 13289021510) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 111830139851395718072385586) (lf 7674737344151785357360) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 6912532515) (lf 102265185058846) (lf 6912532515) (lf 6912532515)) (node (lf 581699) (lf 16577822828) (lf 581699) (lf 581699)) (node (lf 8389566565) (lf 8707800059272789360708) (lf 8389566565) (lf 8389566565))) (node (node (lf 9740205152083657170948) (lf 783709907374686232) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015240155279) (lf 131956831289446) (lf 105015240155279) (lf 105015240155279)) (node (lf 16107839688) (lf 5460875833932270125068) (lf 16107839688) (lf 16107839688)) (lf 14093889002893577470014)) (node (node (lf 5838725143) (lf 954858787842981934) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 806225706555179020) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 2080982) (lf 90169483231246) (lf 2080982) (lf 2080982)) (lf 3178765)) (node (node (lf 2214846487) (lf 1144024265844047944) (lf 2214846487) (lf 2214846487)) (node (lf 139101174472885) (lf 1062947929088426016) (lf 139101174472885) (lf 139101174472885)) (node (lf 139104127639725) (lf 9445525687243228184608) (lf 139104127639725) (lf 139104127639725)) (lf 3506487))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145800) (lf 12483657786) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 5903597689503081414664) (lf 1630279) (lf 1630279)) (lf 991351)) (node (node (lf 774704907278172292) (lf 94568469520412) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318524526761) (lf 783720904437121064) (lf 97318524526761) (lf 97318524526761)) (node (lf 1531287650685304852) (lf 6936696424625011425292) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 70927023743073)) (node (node (lf 10330428900450345598984) (lf 1026919680415924276) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543157) (lf 16577036300) (lf 4362543157) (lf 4362543157)) (node (lf 15504007331) (lf 8707800029585975410702) (lf 15504007331) (lf 15504007331)) (lf 3375385)) (node (node (lf 1318945) (lf 125353654517856) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 891811144321777712) (lf 4362592303) (lf 4362592303)) (node (lf 17114685671) (lf 140748226822176) (lf 17114685671) (lf 17114685671)) (lf 3342661))) (node (node (node (lf 11074117765) (lf 11275427880) (lf 11074117765) (lf 11074117765)) (node (lf 7181131811) (lf 105565196386356) (lf 7181131811) (lf 7181131811)) (node (lf 40136939708425) (lf 6493974564656153624584) (lf 40136939708425) (lf 40136939708425)) (lf 17249018041)) (node (node (lf 1543675923) (lf 94569275416616) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1026926274868412480) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 9445579719443640451084) (lf 1761491) (lf 1761491)) (lf 141304359002305)) (node (node (lf 3959676957) (lf 1080966174479351866) (lf 3959676957) (lf 3959676957)) (node (lf 16711688377) (lf 936847138313863182) (lf 16711688377) (lf 16711688377)) (node (lf 134706081079493) (lf 7231916391796985692180) (lf 134706081079493) (lf 134706081079493)) (lf 3178789)) (node (node (lf 864779649745649816) (lf 1144039662764933220) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325151) (lf 891820490371940420) (lf 17114325151) (lf 17114325151)) (node (lf 16175177905) (lf 114360215797796) (lf 16175177905) (lf 16175177905)) (lf 3490133))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (node (lf 846773498580074636) (lf 136352327729216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876623) (lf 7305757404690416893960) (lf 876623) (lf 876623)) (lf 114852675792889672658419772)) (node (node (lf 99516339658901) (lf 107215270019136) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 1112477078017802248) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711753881) (lf 6936642382528994508814) (lf 16711753881) (lf 16711753881)) (lf 3252619)) (node (node (lf 4093878285) (lf 1080969473014235200) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 9933086740) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255283307) (lf 114359142055956) (lf 8255283307) (lf 8255283307)) (lf 3326251)) (node (node (lf 10773348921001831055364) (lf 92369177608216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557171361) (lf 1112518863621029958) (lf 106115557171361) (lf 106115557171361)) (node (lf 2007219) (lf 8707800048277673082928) (lf 2007219) (lf 2007219)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 138549069316126) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 17181892736) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 114362497499206) (lf 7852564533) (lf 7852564533))) (node (node (lf 900803497552822404) (lf 900803497686532120) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226767) (lf 139654620758136) (lf 12819226767) (lf 12819226767)) (node (lf 16107839688) (lf 7305550241306580729868) (lf 16107839688) (lf 16107839688)) (lf 17249067199)) (node (node (lf 14429708439) (lf 1035923581135798318) (lf 14429708439) (lf 14429708439)) (node (lf 1515671) (lf 806241099718197260) (lf 1515671) (lf 1515671)) (node (lf 17047404702) (lf 8707655914397899292686) (lf 17047404702) (lf 17047404702)) (lf 3293453)) (node (node (lf 34636831121423) (lf 1035944471856726100) (lf 34636831121423) (lf 34636831121423)) (node (lf 103915996946589) (lf 846775147242684452) (lf 103915996946589) (lf 103915996946589)) (node (lf 139104127590573) (lf 8707709967489032486944) (lf 139104127590573) (lf 139104127590573)) (lf 3277117))) (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 15302230116) (lf 97318121824393) (lf 97318121824393)) (node (lf 98530627489893313900199942) (lf 78074452492296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2040055)) (node (node (lf 1171471) (lf 864776899690758172) (lf 1171471) (lf 1171471)) (node (lf 132503030849705) (lf 6862972514117985091624) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916741) (lf 87970325725196) (lf 14295916741) (lf 14295916741)) (lf 70926889590881)) (node (node (lf 10805780631) (lf 1135006071473012788) (lf 10805780631) (lf 10805780631)) (node (lf 4362543145) (lf 806225706689396750) (lf 4362543145) (lf 4362543145)) (node (lf 59930162520101) (lf 6051252713483388846100) (lf 59930162520101) (lf 59930162520101)) (lf 3522841)) (node (node (lf 53328528793625) (lf 131950724382816) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 936845487502917680) (lf 4228243487) (lf 4228243487)) (node (lf 131957100691630) (lf 8707655926492527198244) (lf 131957100691630) (lf 131957100691630)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 11678081070) (lf 13221798021) (lf 13221798021)) (node (lf 163834346553378) (lf 138550545711156) (lf 163834346553378) (lf 163834346553378)) (node (lf 13490512069) (lf 87970057289736) (lf 13490512069) (lf 13490512069)) (lf 8389615675)) (node (node (lf 14161207443) (lf 878307491728326696) (lf 14161207443) (lf 14161207443)) (node (lf 417811) (lf 8855464093750886432854) (lf 417811) (lf 417811)) (node (lf 14430134471) (lf 108861046964236) (lf 14430134471) (lf 14430134471)) (lf 141304224751857)) (node (node (lf 6107389971) (lf 1144016569262653498) (lf 6107389971) (lf 6107389971)) (node (lf 9150449853405299277976) (lf 16577052686) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1099008066820260036) (lf 9445525680646158417940) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326245)) (node (node (lf 1335331) (lf 1135033563021803622) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 13154312260) (lf 35738356162593) (lf 35738356162593)) (node (lf 141303419347121) (lf 140748495257636) (lf 141303419347121) (lf 141303419347121)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 15302418532) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763625100) (lf 125357748158536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925259) (lf 107761266884616) (lf 1925259) (lf 1925259)) (lf 139105067180221)) (node (node (lf 6641530511650192507012) (lf 125357413204068) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 882803942382665736) (lf 134702322458773) (lf 134702322458773)) (node (lf 136353804779672) (lf 8707529813608332689422) (lf 136353804779672) (lf 136353804779672)) (lf 3326211)) (node (node (lf 33537050976269) (lf 1135012668542779456) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 1153019920830693396) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846266603) (lf 140747421515796) (lf 16846266603) (lf 16846266603)) (lf 3211569)) (node (node (lf 125905692598437) (lf 109961363914776) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288670369) (lf 13960110160) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056419) (lf 107764756545596) (lf 2056419) (lf 2056419)) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 98966515908636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595545776) (lf 1153035862406725683) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1728691) (lf 114361826410556) (lf 1728691) (lf 1728691))) (node (node (lf 22541666164743) (lf 16644595832) (lf 22541666164743) (lf 22541666164743)) (node (lf 26941189316623) (lf 15301640288) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 9445624753240890982408) (lf 1712209) (lf 1712209)) (lf 17249050813)) (node (node (lf 7822230220957885309060) (lf 138550008963196) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857884217955877012) (lf 12013600776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2064596) (lf 7231844330904412749838) (lf 2064596) (lf 2064596)) (lf 3383707)) (node (node (lf 10805813389) (lf 963880280748900424) (lf 10805813389) (lf 10805813389)) (node (lf 11658900736126696767516) (lf 882803943993278496) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 68727060930661) (lf 90170691190816) (lf 68727060930661) (lf 68727060930661)) (lf 3391797))) (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 105564391079976) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940559313576148996) (lf 6936606350433440595976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712114357) (lf 9445795924111591833670) (lf 16712114357) (lf 16712114357))) (node (node (lf 1155211) (lf 1026904287253135384) (lf 1155211) (lf 1155211)) (node (lf 62126769446959) (lf 8855464059666025971736) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586579) (lf 5903624713299868942348) (lf 6107586579) (lf 6107586579)) (lf 70927023841401)) (node (node (lf 18143619768329) (lf 864790093830291508) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564839) (lf 891811141905858572) (lf 1564839) (lf 1564839)) (node (lf 1585337444088807456) (lf 7674728318260832927758) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3260687)) (node (node (lf 10805829783) (lf 117657073090646) (lf 10805829783) (lf 10805829783)) (node (lf 9298023808194401697964) (lf 11006271524) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1135039063399366828) (lf 108862389141536) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (node (lf 6789194545579406164104) (lf 102266258800686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575462789314) (lf 6936642379230459625480) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1693423836756623476)) (node (node (lf 1216014783430770703) (lf 810734803673841694) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 132504104607913) (lf 1080969475228827712) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443416773) (lf 90169349013516) (lf 16443416773) (lf 16443416773)) (lf 70926621089889)) (node (node (lf 10268876937) (lf 878307492936286266) (lf 10268876937) (lf 10268876937)) (node (lf 8120639513) (lf 792711607729127438) (lf 8120639513) (lf 8120639513)) (node (lf 64328208785445) (lf 87970862596116) (lf 64328208785445) (lf 64328208785445)) (lf 3293467)) (node (node (lf 10625612834976808796184) (lf 138551552344160) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575583) (lf 882808893070671932) (lf 12953575583) (lf 12953575583)) (node (lf 70926084186193) (lf 7305793448880598712356) (lf 70926084186193) (lf 70926084186193)) (lf 3178833))) (node (node (node (lf 2617319431) (lf 12482797626) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511117) (lf 131953878499386) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 7674584199774221926408) (lf 14027399365) (lf 14027399365)) (lf 16980598971)) (node (node (lf 29139004497941) (lf 1135014319756378152) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 806221308240166920) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 9445669791436188024844) (lf 14430150809) (lf 14430150809)) (lf 1157564759124410560)) (node (node (lf 1270064576834289682) (lf 963875882702389312) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 1007675) (lf 846775146168942612) (lf 1007675) (lf 1007675)) (node (lf 1099008066820014244) (lf 7305793440084505690132) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506473)) (node (node (lf 15235063971) (lf 1144046256076603504) (lf 15235063971) (lf 15235063971)) (node (lf 70922862469153) (lf 936857586157355078) (lf 70922862469153) (lf 70922862469153)) (node (lf 1007735) (lf 7305793455477668479024) (lf 1007735) (lf 1007735)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 92369580261406) (lf 3154452519) (lf 3154452519)) (node (lf 9445602263833815416992) (lf 15838576691) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121131109) (lf 7674737355146901635140) (lf 8121131109) (lf 8121131109))) (node (node (lf 9740205152082650513412) (lf 17047249022) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142112670088899641358) (lf 17046683744) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1513271052884099144) (lf 129751499767816) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980484285)) (node (node (lf 5838675991) (lf 810743599766863918) (lf 5838675991) (lf 5838675991)) (node (lf 516119) (lf 1153019920025387016) (lf 516119) (lf 516119)) (node (lf 16913170588) (lf 8707583856803861233678) (lf 16913170588) (lf 16913170588)) (lf 3260681)) (node (node (lf 12684861581) (lf 1080973871060746312) (lf 12684861581) (lf 12684861581)) (node (lf 103916399599773) (lf 12013797408) (lf 103916399599773) (lf 103916399599773)) (node (lf 1639378441399517284) (lf 7305703374689027883040) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 138549740404776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1026930679425286276) (lf 76974940848136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547861) (lf 140753327095916) (lf 16443547861) (lf 16443547861))) (node (node (lf 17985282052) (lf 1135014318682636312) (lf 17985282052) (lf 17985282052)) (node (lf 1369155863667154990) (lf 783720903766032414) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1744981) (lf 7674512144379207122956) (lf 1744981) (lf 1744981)) (lf 70927023808625)) (node (node (lf 10330320810210796666888) (lf 963869285632622644) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2023575) (lf 9395658764) (lf 2023575) (lf 2023575)) (node (lf 6913024035) (lf 8707754993589701623822) (lf 6913024035) (lf 6913024035)) (lf 3195157)) (node (node (lf 10671546511) (lf 1135024763170685014) (lf 10671546511) (lf 10671546511)) (node (lf 9298023808193998979228) (lf 1062947929356861476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114734823) (lf 8707800039481580060704) (lf 17114734823) (lf 17114734823)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (node (lf 828759099802173576) (lf 138550143057966) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575395639430) (lf 81372987424776) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1693423836756623416)) (node (node (lf 95668115988618) (lf 86870747512862) (lf 95668115988618) (lf 95668115988618)) (node (lf 1080969475564880044) (lf 7084387489496965791790) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443416725) (lf 7231970430594467725324) (lf 16443416725) (lf 16443416725)) (lf 116061638510497148122693696)) (node (node (lf 12416458905) (lf 102263910301754) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 891811142040076302) (lf 16711622837) (lf 16711622837)) (node (lf 130307497681093) (lf 7231862348601457147924) (lf 130307497681093) (lf 130307497681093)) (lf 3244321)) (node (node (lf 106113677910169) (lf 1080989267981631588) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 12617441340) (lf 17114325179) (lf 17114325179)) (node (lf 1657395039200706608) (lf 108862657576996) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3342673))) (node (node (node (lf 4764917767) (lf 13422911560) (lf 4764917767) (lf 4764917767)) (node (lf 130304812884133) (lf 12885688384) (lf 130304812884133) (lf 130304812884133)) (node (lf 936859236700815496) (lf 96766150443016) (lf 936859236700815496) (lf 936859236700815496)) (lf 2072701)) (node (node (lf 83417800140907063963435012) (lf 107214464712756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 720650710592782344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711852233) (lf 5903624714399380570126) (lf 16711852233) (lf 16711852233)) (lf 3162371)) (node (node (lf 4093911069) (lf 1026926277485690944) (lf 4093911069) (lf 4093911069)) (node (lf 137451571470514) (lf 1112503467102568468) (lf 137451571470514) (lf 137451571470514)) (node (lf 15503777959) (lf 108861583835156) (lf 15503777959) (lf 15503777959)) (lf 3244331)) (node (node (lf 29139809902597) (lf 1144050657881211000) (lf 29139809902597) (lf 29139809902597)) (node (lf 106115691323553) (lf 13288529990) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056437) (lf 108863462883376) (lf 2056437) (lf 2056437)) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 109961766567966) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 17180917811) (lf 680003) (lf 680003)) (node (lf 8389566549) (lf 9445669822222513602628) (lf 8389566549) (lf 8389566549))) (node (node (lf 110512261111943) (lf 810731505138958360) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819243183) (lf 138554572243056) (lf 12819243183) (lf 12819243183)) (node (lf 1712328) (lf 5903597691702104670220) (lf 1712328) (lf 1712328)) (lf 1720445434923499582)) (node (node (lf 10671562903) (lf 963865987097739310) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 666609718650896396) (lf 1515699) (lf 1515699)) (node (lf 1753246) (lf 8707601871202370748430) (lf 1753246) (lf 1753246)) (lf 3195149)) (node (node (lf 2214846479) (lf 963886877818667092) (lf 2214846479) (lf 2214846479)) (node (lf 106115557073053) (lf 1153019921635999776) (lf 106115557073053) (lf 106115557073053)) (node (lf 139104396091621) (lf 7231970441589584003104) (lf 139104396091621) (lf 139104396091621)) (lf 3522871))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 10920724719606218129416) (lf 12886310976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 56630687899719) (lf 6493893499862860808200) (lf 56630687899719) (lf 56630687899719)) (lf 1040503)) (node (node (lf 85771370446980) (lf 107213927710748) (lf 85771370446980) (lf 85771370446980)) (node (lf 106114751783085) (lf 810742502201393192) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 7231844329804901122060) (lf 1745107) (lf 1745107)) (lf 70927023743041)) (node (node (lf 10330428900450345582600) (lf 1035926879670681652) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825639465) (lf 1062947927746248716) (lf 3825639465) (lf 3825639465)) (node (lf 8634112179769926238370) (lf 9445669792535699652622) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408153)) (node (node (lf 18144022470681) (lf 125357412614240) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 891809491229130800) (lf 4362592287) (lf 4362592287)) (node (lf 17114685615) (lf 9445795903220870905888) (lf 17114685615) (lf 17114685615)) (lf 3162439))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (node (lf 163831125229602) (lf 109963242962996) (lf 163831125229602) (lf 163831125229602)) (node (lf 44535120453641) (lf 6936696422425988169736) (lf 44535120453641) (lf 44535120453641)) (lf 1153058410315284664)) (node (node (lf 172051) (lf 107213927809064) (lf 172051) (lf 172051)) (node (lf 434227) (lf 9298276011418640646208) (lf 434227) (lf 434227)) (node (lf 1761479) (lf 107761535320076) (lf 1761479) (lf 1761479)) (lf 141304358969585)) (node (node (lf 6107160605) (lf 1116994971498381370) (lf 6107160605) (lf 6107160605)) (node (lf 12416524441) (lf 9529876494) (lf 12416524441) (lf 12416524441)) (node (lf 134706081079461) (lf 7305703368091958116372) (lf 134706081079461) (lf 134706081079461)) (lf 3195173)) (node (node (lf 105563922088092) (lf 1080990363735162982) (lf 105563922088092) (lf 105563922088092)) (node (lf 1581121) (lf 936856486645727300) (lf 1581121) (lf 1581121)) (node (lf 17248952529) (lf 8707800041680603316260) (lf 17248952529) (lf 17248952529)) (lf 3539285))) (node (node (node (lf 13355786375) (lf 1138784) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877965025444) (lf 138551351017536) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876635) (lf 103363220307976) (lf 876635) (lf 876635)) (lf 14020102025499227619388)) (node (node (lf 117108525703317) (lf 11543863392) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973625493) (lf 806234502379896840) (lf 101716973625493) (lf 101716973625493)) (node (lf 136353804878024) (lf 7231790287708884205582) (lf 136353804878024) (lf 136353804878024)) (lf 3260675)) (node (node (lf 18143888187405) (lf 1080971125838446656) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311931) (lf 16577101844) (lf 68723839311931) (lf 68723839311931)) (node (lf 893035) (lf 8707800032884510294036) (lf 893035) (lf 893035)) (lf 3440943)) (node (node (lf 10773348927598900822020) (lf 95667712540696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557105825) (lf 1153030368271532102) (lf 106115557105825) (lf 106115557105825)) (node (lf 2056439) (lf 129754184122416) (lf 2056439) (lf 2056439)) (lf 3359079)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 15503581351) (lf 11544100904) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 1153051258992459884) (lf 1859779) (lf 1859779)) (node (lf 7852433461) (lf 8707800060372300988486) (lf 7852433461) (lf 7852433461))) (node (node (lf 900812293645844612) (lf 954846693215076376) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780697969049742) (lf 139654889193596) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167571) (lf 7674485122781442850828) (lf 5839167571) (lf 5839167571)) (lf 17249067199)) (node (node (lf 7895918115861830975622) (lf 1080959577409585198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 846775145632071692) (lf 2023609) (lf 2023609)) (node (lf 70925010214945) (lf 7231970431693979353102) (lf 70925010214945) (lf 70925010214945)) (lf 3326221)) (node (node (lf 2080563215) (lf 1080980468130512980) (lf 2080563215) (lf 2080563215)) (node (lf 139100905971885) (lf 882803944261713956) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135039063399416036) (lf 107762877497376) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3309885))) (node (node (node (lf 1409392645) (lf 3211649) (lf 1409392645) (lf 1409392645)) (node (lf 101716705222821) (lf 16107536496) (lf 101716705222821) (lf 101716705222821)) (node (lf 98531217785703672605851654) (lf 8707502788712033533960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2089207)) (node (node (lf 25840603750407) (lf 878307490923020316) (lf 25840603750407) (lf 25840603750407)) (node (lf 132504104607919) (lf 7379508369780556333096) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916693) (lf 9445453618654073847820) (lf 14295916693) (lf 14295916693)) (lf 70926889590849)) (node (node (lf 10268893321) (lf 1135014320561684532) (lf 10268893321) (lf 10268893321)) (node (lf 4362543129) (lf 666610818162524174) (lf 4362543129) (lf 4362543129)) (node (lf 55531981545509) (lf 6936696429023057936404) (lf 55531981545509) (lf 55531981545509)) (lf 3162395)) (node (node (lf 53330676293663) (lf 131954482479200) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341871) (lf 11811577904) (lf 8523341871) (lf 8523341871)) (node (lf 139654084772014) (lf 9445525689442251440164) (lf 139654084772014) (lf 139654084772014)) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 13087653934) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342130966965370914) (lf 105565599039546) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 110514274869385) (lf 8707583853505326350344) (lf 110514274869385) (lf 110514274869385)) (lf 8523833403)) (node (node (lf 945853788350218387) (lf 92368305651752) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1482931) (lf 1144052852273938528) (lf 1482931) (lf 1482931)) (node (lf 14430134423) (lf 8707754992490189996044) (lf 14430134423) (lf 14430134423)) (lf 141304224751809)) (node (node (lf 1270046982769180690) (lf 1144021520219095098) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 1531963) (lf 1062947927880466446) (lf 1531963) (lf 1531963)) (node (lf 1099008066820260004) (lf 7231970434992514236436) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375401)) (node (node (lf 303139) (lf 1117024658312331376) (lf 303139) (lf 303139)) (node (lf 35738222010417) (lf 16577495108) (lf 35738222010417) (lf 35738222010417)) (node (lf 132507057660081) (lf 7231970450385677025328) (lf 132507057660081) (lf 132507057660081)) (lf 3473751))) (node (node (node (lf 13355901063) (lf 15436636262) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 131954818023496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15705063562) (lf 8707745983091911983112) (lf 15705063562) (lf 15705063562)) (lf 16980598973)) (node (node (lf 7822122132367603810436) (lf 126456924831846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 891811141637423112) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136353670561944) (lf 9445399576558056931342) (lf 136353670561944) (lf 136353670561944)) (lf 3416479)) (node (node (lf 88521223348365) (lf 1135014321366990912) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311925) (lf 738678303241830432) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925347) (lf 9445795896623801139220) (lf 1925347) (lf 1925347)) (lf 3244337)) (node (node (lf 125906229469349) (lf 125354526933016) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695665) (lf 13959618640) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056403) (lf 7674737350748855124028) (lf 2056403) (lf 2056403)) (lf 3506535))))) (node (node (node (node (node (lf 548869) (lf 3260781) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 102265050841116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 1153035865829670992) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9224480056518695862450) (lf 129754989428796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 40134926082057) (lf 16912572540) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637904994319) (lf 16107044960) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 114358336749576) (lf 62128917192783) (lf 62128917192783)) (lf 16980549869)) (node (node (lf 1237015) (lf 138551552737404) (lf 1237015) (lf 1237015)) (node (lf 466983) (lf 9127780360) (lf 466983) (lf 466983)) (node (lf 1736860) (lf 7305631307199385174030) (lf 1736860) (lf 1736860)) (lf 3178761)) (node (node (lf 12684894365) (lf 109960491696200) (lf 12684894365) (lf 12684894365)) (node (lf 11658900734477227950108) (lf 891811143248035872) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 13429788193594314408036) (lf 8707601881097975398432) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473717))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 109962437656616) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953940565910645915652) (lf 7231754255613330292744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980549861) (lf 129756331606096) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171595) (lf 1035911486507892760) (lf 1171595) (lf 1171595)) (node (lf 62126769446953) (lf 1116987276057837596) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 6936642381429482881036) (lf 14430150867) (lf 14430150867)) (lf 70927023841393)) (node (node (lf 18143619751945) (lf 878307492533633076) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023615) (lf 891789700019830796) (lf 2023615) (lf 2023615)) (node (lf 1859683) (lf 107761669537806) (lf 1859683) (lf 1859683)) (lf 3293455)) (node (node (lf 105014166282383) (lf 117660831187030) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697948) (lf 12013830180) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16175161575) (lf 8707755003485306273824) (lf 16175161575) (lf 16175161575)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (node (lf 828759099802173604) (lf 105564793733166) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 963880284776317062) (lf 7231790284410349322248) (lf 963880284776317062) (lf 963880284776317062)) (lf 13872528070710259515448)) (node (node (lf 9961593105864873598982) (lf 864777999202385950) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 864788446912544936) (lf 1116998272247857216) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295802005) (lf 7305703363693911605260) (lf 14295802005) (lf 14295802005)) (lf 70926621089857)) (node (node (lf 12416393365) (lf 900822189384204346) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 1112485874513608718) (lf 12953526453) (lf 12953526453)) (node (lf 13134604257418382426180) (lf 8707583860102396117012) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440927)) (node (node (lf 10625756950164884652056) (lf 139647305891936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 891816092325429308) (lf 17114341567) (lf 17114341567)) (node (lf 70926084186161) (lf 7674728330355460833316) (lf 70926084186161) (lf 70926084186161)) (lf 3211601))) (node (node (node (lf 4764803079) (lf 13087752250) (lf 4764803079) (lf 4764803079)) (node (lf 130304812916909) (lf 138550948364346) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 90169080578056) (lf 114912455598217) (lf 114912455598217)) (lf 17114816699)) (node (node (lf 46731190542357) (lf 1144021519011135528) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538930286613) (lf 630578722608611336) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711868617) (lf 129751768203276) (lf 16711868617) (lf 16711868617)) (lf 1157564759124345024)) (node (node (lf 1286173) (lf 963877535526600768) (lf 1286173) (lf 1286173)) (node (lf 104466222637234) (lf 882803943187972116) (lf 104466222637234) (lf 104466222637234)) (node (lf 1892455) (lf 107762072190996) (lf 1892455) (lf 1892455)) (lf 3522857)) (node (node (lf 1017911383462019235) (lf 1144046259834699888) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96716463925156082222497824) (lf 1112503470458011718) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 974931) (lf 107763951239216) (lf 974931) (lf 974931)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 6912548903) (lf 11544018974) (lf 6912548903) (lf 6912548903)) (node (lf 1597507) (lf 15839158380) (lf 1597507) (lf 1597507)) (node (lf 8121131093) (lf 108864805060676) (lf 8121131093) (lf 8121131093))) (node (node (lf 79791760605869319544422404) (lf 711652313336627224) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318524477583) (lf 131956697071716) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756686) (lf 140746616209416) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9445872513900345131196)) (node (node (lf 2080563219) (lf 878307492130979886) (lf 2080563219) (lf 2080563219)) (node (lf 319511) (lf 1153057303420731400) (lf 319511) (lf 319511)) (node (lf 16913170588) (lf 9445453619753585475598) (lf 16913170588) (lf 16913170588)) (lf 3293449)) (node (node (lf 846764701413179532) (lf 1135017066589290568) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 139100906021037) (lf 10738393120) (lf 139100906021037) (lf 139100906021037)) (node (lf 1639378441600868452) (lf 96767761055776) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3408183))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 10920688686960707141640) (lf 11678351406) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8412670170696942895236) (lf 9445363544462503018504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443547829)) (node (node (lf 17985404941) (lf 1143997877564981272) (lf 17985404941) (lf 17985404941)) (node (lf 11216124835161333678120) (lf 837764099294576670) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 46734814781461) (lf 81373255860236) (lf 46734814781461) (lf 46734814781461)) (lf 70927023808609)) (node (node (lf 10330428900450345598996) (lf 98965375418420) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 12013633548) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 9445624756539425865742) (lf 15504023779) (lf 15504023779)) (lf 3227925)) (node (node (lf 12819095695) (lf 1135024766928781398) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 846775148047990832) (lf 1564735) (lf 1564735)) (node (lf 16175128751) (lf 9445669802431304302624) (lf 16175128751) (lf 16175128751)) (lf 3260741))) (node (node (node (lf 13221568645) (lf 10604339230) (lf 13221568645) (lf 13221568645)) (node (lf 828759099802157192) (lf 139649654702126) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1646665) (lf 8707529810309797806088) (lf 1646665) (lf 1646665)) (lf 17249018101)) (node (node (lf 783713206178758790) (lf 107212987695134) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564880040) (lf 8855464075059188760628) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1761367) (lf 7305757406889440149516) (lf 1761367) (lf 1761367)) (lf 116061638510494949099438144)) (node (node (lf 12416393353) (lf 107214866743354) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 891790799531458574) (lf 12953526441) (lf 12953526441)) (node (lf 130307497681061) (lf 7674584206371291693076) (lf 130307497681061) (lf 130307497681061)) (lf 3277089)) (node (node (lf 106113677893785) (lf 1117018065000661092) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 16577429564) (lf 12819226783) (lf 12819226783)) (node (lf 17248952557) (lf 8707755005684329529380) (lf 17248952557) (lf 17248952557)) (lf 3375445))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 125357211287616) (lf 130303739076749) (lf 130303739076749)) (node (lf 647235) (lf 8707655911099364409352) (lf 647235) (lf 647235)) (lf 68727732019261)) (node (node (lf 83418980732527781374738436) (lf 102266125246522) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 806232303356608520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295834777) (lf 6051198666989325418510) (lf 14295834777) (lf 14295834777)) (lf 3195139)) (node (node (lf 1946329101) (lf 1035933476740448320) (lf 1946329101) (lf 1946329101)) (node (lf 137451705688242) (lf 9932529684) (lf 137451705688242) (lf 137451705688242)) (node (lf 1108012517094375590) (lf 8707754996888236507156) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3260715)) (node (node (lf 55528894308389) (lf 1144052853146370172) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197744817) (lf 16577511494) (lf 141300197744817) (lf 141300197744817)) (node (lf 2007267) (lf 9445624775231123537968) (lf 2007267) (lf 2007267)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 125354929586206) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 17181335680) (lf 1614019) (lf 1614019)) (node (lf 8389566517) (lf 129755526299716) (lf 8389566517) (lf 8389566517))) (node (node (lf 110512261243017) (lf 837753102903230488) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702671) (lf 139654083887216) (lf 11879702671) (lf 11879702671)) (node (lf 16107839688) (lf 6051171644292049518604) (lf 16107839688) (lf 16107839688)) (lf 1720444884832141374)) (node (node (lf 10268893319) (lf 95666840535086) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 806232303625043980) (lf 1564857) (lf 1564857)) (node (lf 2080926) (lf 7305703364793423233038) (lf 2080926) (lf 2080926)) (lf 3244301)) (node (node (lf 4228128799) (lf 116557561462868) (lf 4228128799) (lf 4228128799)) (node (lf 139101174472877) (lf 1153057305031344160) (lf 139101174472877) (lf 139101174472877)) (node (lf 132507057823917) (lf 7305757417884556427296) (lf 132507057823917) (lf 132507057823917)) (lf 3178813))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824421) (lf 13423181896) (lf 97318121824421) (lf 97318121824421)) (node (lf 56630687948871) (lf 6936615357632695353352) (lf 56630687948871) (lf 56630687948871)) (lf 974951)) (node (node (lf 94567463469188) (lf 810733704162213916) (lf 94567463469188) (lf 94567463469188)) (node (lf 132503030849709) (lf 900814494748966952) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916741) (lf 7305631306099873546252) (lf 14295916741) (lf 14295916741)) (lf 70927023611969)) (node (node (lf 10268893333) (lf 1080962875944468532) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 1153019920293822476) (lf 3825639449) (lf 3825639449)) (node (lf 1876069) (lf 129751902421006) (lf 1876069) (lf 1876069)) (lf 3424537)) (node (node (lf 53328528793629) (lf 126453166162016) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341807) (lf 936845484885434416) (lf 4228341807) (lf 4228341807)) (node (lf 17114652847) (lf 7305703376888051138596) (lf 17114652847) (lf 17114652847)) (lf 3211591))) (node (node (node (lf 11074183301) (lf 1409163) (lf 11074183301) (lf 11074183301)) (node (lf 163834346455074) (lf 12080382004) (lf 163834346455074) (lf 163834346455074)) (node (lf 44535120437257) (lf 7231844327605877866504) (lf 44535120437257) (lf 44535120437257)) (lf 8523849851)) (node (node (lf 10134659219) (lf 878297596123529256) (lf 10134659219) (lf 10134659219)) (node (lf 483379) (lf 9372062987713613070400) (lf 483379) (lf 483379)) (node (lf 1761431) (lf 8707745985290935238668) (lf 1761431) (lf 1761431)) (lf 141304358969537)) (node (node (lf 6107389981) (lf 1116999922454822970) (lf 6107389981) (lf 6107389981)) (node (lf 16711622825) (lf 12013649934) (lf 16711622825) (lf 16711622825)) (node (lf 130307497435301) (lf 96766955749396) (lf 130307497435301) (lf 130307497435301)) (lf 3227941)) (node (node (lf 105563922088088) (lf 1117019164512288870) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738356260913) (lf 13153894451) (lf 35738356260913) (lf 35738356260913)) (node (lf 17248952497) (lf 9445669804630327558180) (lf 17248952497) (lf 17248952497)) (lf 3359063))) (node (node (node (lf 10134610055) (lf 1597536) (lf 10134610055) (lf 10134610055)) (node (lf 1062946280693858444) (lf 139650862661696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1486246157188972610) (lf 8707709954294892953608) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 17249050875)) (node (node (lf 117110136316053) (lf 13087637600) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 1112485874110955528) (lf 103915996881045) (lf 103915996881045)) (node (lf 117661972889752) (lf 7305577264003856629774) (lf 117661972889752) (lf 117661972889752)) (lf 3293443)) (node (node (lf 33537319477269) (lf 1116998270033264704) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504349) (lf 1062947928283119636) (lf 33539064504349) (lf 33539064504349)) (node (lf 1941739) (lf 9445669795834234535956) (lf 1941739) (lf 1941739)) (lf 3457327)) (node (node (lf 10773348927599102173188) (lf 102264782405656) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 141300197728433) (lf 1153057307581481030) (lf 141300197728433) (lf 141300197728433)) (node (lf 2023651) (lf 140749300564016) (lf 2023651) (lf 2023651)) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 95668786282536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1613893) (lf 5239505895649074839560) (lf 1613893) (lf 1613893)) (node (lf 16980582645) (lf 9445669823322025230406) (lf 16980582645) (lf 16980582645))) (node (node (lf 7379454317793297612932) (lf 963853892469833752) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 5829873772398985314328) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 78074720927756) (lf 6107603027) (lf 6107603027)) (lf 2089211)) (node (node (lf 1253401) (lf 1116999921649516590) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1112492471449255948) (lf 1564851) (lf 1564851)) (node (lf 193522637217872) (lf 7305757407988951777294) (lf 193522637217872) (lf 193522637217872)) (lf 3162383)) (node (node (lf 4228112399) (lf 1135023663659057236) (lf 4228112399) (lf 4228112399)) (node (lf 139100905971869) (lf 891811143516471332) (lf 139100905971869) (lf 139100905971869)) (node (lf 1080994218402152620) (lf 8707745996286051516448) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3309953) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 16912842876) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821732469624815622) (lf 5903624711100845686792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023655)) (node (node (lf 1215997190170861574) (lf 85771235885084) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751766697) (lf 837768498280611892) (lf 106114751766697) (lf 106114751766697)) (node (lf 1745093) (lf 7231862344203410636812) (lf 1745093) (lf 1745093)) (lf 70926889525345)) (node (node (lf 88520954912905) (lf 1144013270727770164) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120705081) (lf 806232303759261710) (lf 8120705081) (lf 8120705081)) (node (lf 64328745918533) (lf 7231844334202947633172) (lf 64328745918533) (lf 64328745918533)) (lf 3195163)) (node (node (lf 53328528777241) (lf 136348770959456) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 12013928496) (lf 8523341855) (lf 8523341855)) (node (lf 139654084739246) (lf 7231970443788607258660) (lf 139654084739246) (lf 139654084739246)) (lf 3260747))) (node (node (node (lf 1105927) (lf 12080734260) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 109963645616186) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 9445453616455050592264) (lf 14027399367) (lf 14027399367)) (lf 8255135803)) (node (node (lf 1220629) (lf 107213658783784) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 9298240002412830916708) (lf 1532083) (lf 1532083)) (node (lf 14430036119) (lf 9445624755439914237964) (lf 14430036119) (lf 14430036119)) (lf 141304224686273)) (node (node (lf 1270064574955225106) (lf 900825487919087680) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 4228358203) (lf 1153019920428040206) (lf 4228358203) (lf 4228358203)) (node (lf 1062975421309026468) (lf 7305757411287486660628) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408169)) (node (node (lf 319523) (lf 1117024662070427760) (lf 319523) (lf 319523)) (node (lf 35738221944865) (lf 1062957276212330564) (lf 35738221944865) (lf 35738221944865)) (node (lf 141303419117745) (lf 7305757426680649449520) (lf 141303419117745) (lf 141303419117745)) (lf 3490135))) (node (node (node (lf 13356032135) (lf 16107266160) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 14227865684) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 7674737322161552801800) (lf 5436465223) (lf 5436465223)) (lf 17249050869)) (node (node (lf 7822230220957885309074) (lf 131952939196528) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 1112497968739041288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 745555) (lf 6051252710184853962766) (lf 745555) (lf 745555)) (lf 3449251)) (node (node (lf 103914654638229) (lf 1144019867797536832) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 806234503990509600) (lf 68723839311901) (lf 68723839311901)) (node (lf 2056427) (lf 6493992592248802672672) (lf 2056427) (lf 2056427)) (lf 3309873)) (node (node (lf 6641602578041397330052) (lf 131951596797976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197695649) (lf 16577593424) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056371) (lf 108864268189756) (lf 2056371) (lf 2056371)) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p32204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd416a895f130e1b0c36586b70386263c4c689930cc20dbc4a385ad0b620ec41b9898b1222083c15083130abe0f9a3d1c4cf003a00a422388991142226c36586b7115222bc2d688a7086a3a8464047a18f461596418878486630c6c18b80a7036606e40d888ca861f083c106899b122616bc2db899d0d6a268a186c7050f1a0c4a185c63b0e6e19542b2830d06160d341ac83530662214c18784ed09ce26544968965113e269430e80e912961b2c35b81c306e626ac4d882ef0f0a1bf42d887a311390c3e31d87370caa1594187830d069a0d641a9833110a6007400a809f0f42138c4968965113e26944c2894b0d961adc0e1808706e626ac4d885b1122a0a841f382330ec31e9441087608f4318ec32a834d06b2009400a81010f4224bc4cb88a1111e261a3d0c63b0caa0d6427b834d06a614143d08925112a1adc085893f0a2223123d0c015004a18ec32a834d06b204041a987a112c222644af888f81d222923d0c015004a18ec32a834d06b20404188830f061a1adc3d0810b1192232c28889a28f431adc365835906620c5c18a863b1d7e22a4457866106de225c2d884d30a22224c303888f06e60a8429381bd07ce15a43d087f5906e1fd2464c10b01d2232445289929193144445288c8922f267c3618960921b24ec36189248e73188c28247378c461bfe30f85048acb214c198835306b21ce42b284ed09c626144b2889f1296269404383b106e61b2c35b81c3135626c409987370dfe16c43d2889d921a24522b2c8530e720d641a98331062e0c542b2889d132a25842738983132e021c36586c30d6e070c4ce899f134604cc330873706de1bfc4a485b10f4a0ec41b98913121b0a841f34739869a0d641a98331062e0c5444a8925125a139c494892f010e1b2c36186b7038624dc49d893f02661984399836f0e0a248c2d885ad0f1a0b5c1d8890d126a083431b83128acb009400a834d06b204042b286371d7e03a45b9456586a6214c4d4873912ca252c2b2820d122a16bc2db89ab0d6a26c239cc8531d7a3afc0748025002a0d341ac810106a60074273809f1d760074273885313520c6431d80290e7217ec73f856e8f131b0c35b87010cca27ba39cc317062a0dbc4298ebd1d7e03a430e8331123a1c044e3894d0d6a15944dd820d0b5e245a380c2d50d6e070c4ad812f06e61ce417787010f11247618b831506de005400e835909ce027c1a686510c76214c01385ad0b6e134c303852f040a3a543658953123a08342b24ebf86b20d4c44c88a7135b228436586b7115216b4457494b862e0c544a5836f0cce19944d886ab135926a60128015069a0d64080801d1d7a229c4d480e909ce027c452898a9d7b009400a834d06b204041a98317062a083c75e85651d823afc44b8ea30cca0dba75fc0e91d7d3b0618b831512960dbc33385129d7f0d6418b8315003a0054273809f114a261c4a386b706de199c4c94ebd86b20d4c00e801512ca226427380e9013e3aee4af88a5810e31322b2c61d05aa0d643288353066200a400a83b106e60c4c3c687050f060bbc17680e903d207bc44f8891114a139c2158ea30b36159275cc12f0626393c3994eb78c3e195275ac3c7039b029c28a8e75039a06c2759c291065d3ac60a5809e9d2b0054014842d1142265c4d9892f130e10840f78e949d5f114457e4ead83621452755ceab0d961afc4bd4eab92d21b044e1497792ee1b2c4df4ea98d8626ea632c7010e713186632845118c10f3616f83cc9d4f0b7c31e86670c0d23e647c81ef11d53a9616e82fe86070b741814ea3914222ac36188989d43021c4214e9f828a027a1e6c66707993a763fa88370e653a6e3fa88370eb93a662ba858a9d2f20dc3eb4c279856309c2288c289d2b021c6304e93828606040ec4e9188463a44077421f83c6087a748c7af0e63203439842fd85ba0bf2747c2df0cca0db2746c5fb0ab93a2e16f83668bdf0ecc1f583130abf393c3d0440d8abe17bc2b24409881a0c5c2044e898302132c2834e87830a015405a4e858c5a156a741c0531cdd3a060be83fd814a014405a43ef87fa0fbc1974e7f89aa111a05bc0a504de014c05b4805900a1eb640c87ac9cfb0d3c1268e7b864a101273cc051031202d23bac05508590a3614683130eea1e464108790889310642244e77814a015405b483b93d626fc35b89768eef098405b424f8c6a0ef434a828d107620443bb424984920c641274e75822a1452739c0a7019539c638a882b0ef538d605380c90196027404d811b079e0d5471a4e6f814a02da736c8290ed11bce05687170de61eb42124e6b8822150c2124e698822150c02384248df31be43b84e678aee11f2732c13f01f5398e2ee84989cc3011c208842503ea397e3d887598fc61d623b5c82b0ed539760618e3d9c7a1daa71cc03f1c7202b272dc047044e114c72cc0670119395e26885eb0fb2395641888148f6b20a43da4e538aea1622728c3130f06393e41b878c9c9b09fc2e182ca9c9708fc04e4e498ed220a43894e4780d6030a722c0c31c8711cc12b4e418e261c7e414871e827304e41974e3f90521cf271ec82b0e4138ee40487e30e3538e60f987578e2e20643ab47e98fd61fa271bc49d09a138d631f8219065d0f361e6836e9c670f34333836a88870864221856e9c6314a42a44e2f8a5215a2322c6330c89) (ReplayFast.packedGroup 6 0x1e2e1ca88568e071c0c3c542ef85aa0bba3e8c8310fa122ee16e8393068e18ac18048b18c7e226a454c8371035229e1a1863311511d8e40887628f1b0c6414e470586261e34382881b0c95227e4bf86c9138d1e963d2881f9042207a44ec10d0216269428888cc9027204c4e386a51385204e35d86af13dd0c164dd86ad138d041e0988025002a041c2838305031606044098100912f21d4357888a9027141431588971122204c47a8969138e1b1c330889d1375225e2048347080e0f1c43a88418d8a1abc4f282c312110c160988643020e13e42828507014a0c140c7884110ea1b1442b80a5114e09e4343889f112d21064488813138e14440eb4813814a009c00a86c90f4623c431586270d0e081413d430587320e8440941ed85ba0c12083c131098612fc26081071082061c39b81ed03b1224635786b112d107b61b881310c660e4c1cb88b111d6224407282d5067218440f6430b85be0c2a457c6610d1d21064208874915308cc32588a58ec6204441148418d8a1aec35787a3113e21040b3850b114a215c453c2c310fd22967478027002a2254330868f112e234c44888ef11fe23ac0ff80e506ee165447c8d4a912f0294013801504e6166c1024895814a279444b89089083210444a489f85ba0d1c18047a3913e1e8a44ac0a5112a140c46088b1112f166413c4895814a009c00a890513c209cc13c8597040921064548503120a0b0c4f04107814a041c0c7850b1d1e225c42086c5113e102445288a7112a22a646082c31161229e44882c31151229647582c3126d2106052818f125e228445f894d01ca0ddc420816b194d225e74780a5031e029c16e8301062e0c6c1a381b1112e227e36286af0d9225fc47889730cc222762cc868e913316543474897917e25340a988cc912b06fc0728841814a32940b98d3c820f12b439b85030d1a041c46e86c911b20e5c469410786e218cc1a18895020e24bc45088bf05aa184407281ed85de1e1437e881d0c95041e1a1866d004e005436286af0d92041c1cb88b11122210447581ff037e039469d8d3f1a8e07b40f785750b162014213410786e2029c49288f112fe226445d82d50c220e3c07281bf12860bbc3c281530dfa231c39a83d30362041c097489587260e74409c8f10d9223d239bc50b0ff60e5439b47fb8f46270c35e89688f471aec364897a8e6f23d435d89048e03045437fc3d30361157e26181028a4f0f140d84359868e101c1e383c50a2d0c2e1e083668263220c4298029003a005431d830b099e04c4198835909da13c431184471252225404f8655125e021c1a9855f124a24d436586b7126e16b449f4359866204c418584cf0c76214c053892f06b2188432a831706360d4c492890d0d961adc49b893f0b2a198434781331d590d66198892f1256133c0148025095618ec23d802712660d642798895021a149c32a831506a6249448686cb0d6e24dc49f86610c0e16b429a45278c72187c49d86bf0d5224dc49f85ad126a38dc1078e2f07cf1f741b7c8110ff50d6631d84f706b21bfc32a43318c7618941a68654826318ec09887370ca90c3e449812e8263214c19a830b0c72133c31d80a7062e0c6c1a9865106b20f9c2768131061e258444c80e9021a145471b81b10fae06cc3828733025d0c3e2678029004a12ac18d8317062a18e4187810d0662265c24e861d01d20dbc2fd8527129a199475389c30d56271a293c61d066a0b5431c837305de1c043c1436f866a0b541b78607129a149c1b982ef0f060d943c4c705102617aa198c10d06360c5c18a83350c72133c36586b706621e244ce85ad13451e260e1810d0c7203a409787330e031c143eb8e3686631adc014802509560cd419885fb0f46187407487011d4e1e223d1c9170cc2268a380c6c303860cd416a861d01d204bc38087330cc21c144ec89590f1a083c44e4331805200742268025095611ec01386070a6a14543618083014e06c444381330d1e15342ca849908d90c3e0148025095611ec05380271d4622844d6830e82630c2c2678029004a0f9c27684ab06b219441a9831b062e0c5442983350c7611ec05380270f46225c0988ea311420c3e36586b7115222bc33086070a6a14542ca81b10d1e04ce0c3850682630c5c18a833505aa18e40868131132e0c3c19889170d6e04cc4d187330cc21c141b7878d129222761d88312912f258444c8131893a1874074810d0262223e39a86fd0fa212ca3d1c3e709da0d6432883530632214c19a82e505aa0c2c31d8027002a1e8c102888f12c222644b6861d01d204340f7813105e2224e2b28734911f009400a82e5020226b4086888f0b5a133c289488f911e265c4d980e903de3542447c33505aa070c3658133133a272c39a861d01d207bc37e878505e11e8e0138015113614bc22d85610ab607fc2cd85971d562784754897287cf0d641a98319062e0c54172830b0c72133c31d88530052009c00e8015013e111c3d1810d07ce021c2af888f12de226c102889312d9223e043801d0052111c18c8897111e144a44dc52f0add225e01480150926225c36589b71902321c2b784510a5e10b463d489785ca009c00a89d50ade14bc10289cb112707bc633488f862e0c5419a82d50b5a26dc0e186c30266276439986610e0a0dbc3c689510b620ec448d820d0625157e21a8c8087cf)) (q (ReplayFast.packedGroup 6 0x1a840b8832f19560534455498d806a25524c5c0a7019a09fc15683e107ca365a4c1c4811a5a380405383e112fe260c4c3c0c9130b004c4b449839c020f84351829f0812369c28e8a6c92ff029c700829f19ba25dc415877b055a0ac413f8221019e004c010806f190600d411380ad1b9e1c6c3f1879d02e625ee1c482e504f207fa4bbc0a712be25ce03780c892df05e4057496d855a09fc0664969814e25960c280b492c311cc2c58da692bf1c5440184730b16320c66e895b806a02b24acc9090f95255623989248a37190431e851a92a7190431e851292a302ac3898715105220ac39e870902be0024046494d830e07624a5c16f11952526260865109f1230e0b788c2928f0b941024943806a023249fc6710b1620243f1871b127705cc05748c182d623e406a88c0926f20343a145098986062c2844935815e24ce389892f90521cf43a3c36102c106862eb85bc821f05840b1810f0e8e0682496c6990a2d24ae34c85128007200440488290fc61cf438d8002924b244c0564923898e03f248ec25f058d246e2c589179c7602ba48ac2e305c200c2489ce3b0b15244611082b0921b0d8451949098fc61dfa482c1a90a29240602088b891ff0164265842a91f300f40ba80aa91eb068c0d3832e91e3083c71748ef807a02c471d858891d71f8c40448d98b5211f2217c04f08d210ba466c2dd01e60d2c180436785be0d9a462c5d509311f0e3e1847691531eac3e3489b8082225e056888b8916221e38e879f0f990d9e1e583669087018439ac0ad0c931c5c04683af90321c2a0e6c1cd110e19241d781b30732210c20446498c920ebc0d9850b0e6a210e1d781b30da6210a39ac8c5109d19263248849036e21d2324c3af039a06cc421888707321b4c20443af839a225c28983af12f6270c39a89ef0d6e23346fb43af91b206cc05388970a26046c0d883cb075e0c9432088a108f60bfc6fb84d510d216f42e086db113621e444588631106183431a865d0d2e0cfc3248835915220d246ec82b10050bfe35182fe9143029c45048d9912e145a39ac73512f5233627586e48a4f029c2934897912e21a2421c0a70a2e144c293c4d70a4d1e2e261818e86370f1c36c840a839b06cc43a88cd11a2073442181bb109e0c6c1e2878b08050736466866d039a139428241cd839a0f1c28948d18cda142a466c8750cda21a43618897038637dc372884309d6144a18dc0a7062f0c6c18b81b0918b029c4624837906e20d2465c0d502bd232645b80ac800702ac001815e8f5720ac3d548c78d1a142a462c3c508160c6c0d848c381aa02ac460c15f1c7e1c4a45cc8b9015522fe26185069173108c45bc71d0f3e1eca455c4c301f922861e7829d065206c244ec7b910321c8a44bc1b3014e225c28883d3036239d443a81c31085225e42781bd10e9204e0748d7a8f0b03a417747359386070c455464d8c66193237ecdf11bda11446f34219843215ba187c3c30df90c1618782ee85ff041c17f83050caa225a37ec21705720a72182c2ff060a041a359c01d002a15960a5809a860b0d3c43f83050a5f18ec75b43059026220a17fc2ff0d1a0bfc359839307320e2c08382c5069e0c141b8847b0bc2121429781b31132092412681e9042e08642e08507092a13bc2b288b912460b5437e456585ae159442f86fd8672184417687850dfa1cd43f2852111422274072812e8acb22fc45b85210672184417685650fc9226623584948a5f041c35982c50bc20bfc1c98397069e11ec0148027002a102c19283c70786091c12685c1040e11ac313852f0ab612fc215484189aa145241dc4e109291cde27484948d671cdc1824359896a181a182c1070caa220a17fc30506620d64083883b06b20c1408382dd069218ac17f81f906023a3c35982c5081210141e281811212226442086af11e922664aa86af12992106468815311850d66083830505ba0d2431583010986141c0c0833106b2225a182c107060a195631d83571d6d0f461e885ba860b220c0838655112e0d3c18283c7080a0afc4204897912e26ec4ee86c912e5225e4bb88970d8a25a2420c6551082240244bc6c70d9226ea448c6271131195632a810710771e4439b88828f230d3c1e382c50809195632a8107004e0054359834f058a102420283250a0e073c27e8e7d048e11ac2f085950b32081a359c891107519562818654860b0c1436286af13c919563148e8f020e1e4435988830c7a1952359c1070d6620ec44ac63b0cab0d5c32a46b3820e0d3c35987a38c761952359c34f137e255446189eb0d6627741628405078a054c4684791820e18a43d180a50f22198433c8895138e1ab44dd82c504f223d244ac0a50d8a1abc4f282c504f224223c8c6290f46041c34788970f221b1435789e5058a22523c8c9c70d5a1e4244bc107069e0f1c20285d3057e210647f88138d8a21d23d1c8910cc21a3c3d189690d8e1e464dd859911e904c607b8506820f04c408387378f2221d2083c13110ea225c39b810710261abc420839712111f5e45487d690270d441e388130732101a420c3510812101c1e38840913f08b41898e4f0eb9225e43a8131112e1e4636488688e8f0c4c3c887469123224444f481390263ad244bc1070262230475a88969183041c0e7881389ca141a39bc1310ff6204c1e3810706a2142c0e78737080d) (ReplayFast.packedGroup 6 0x1f9e40f87e693671cf445ec8290f511f6e41087da9157119c33688ab1366387433888bc936302940c289b08e93049c4d581c50e7a20a43a448bd9c3e14142858185117a24b434c8ad0917b387c2858185125a06440d788bc936722ac233866d1366061428549b1936225a2667c7cd0ea31e7c3a849b38902119c33689b31a5a19c46978c85925a1a642828ad18a26046c0d883c5199d26ce45584670cda11c44d98191035e22f43388da70a3a05b4568874b10561cfc3a348bd814a0a7c70184091b522fd45fb83df02da32146b881890a1a22f426684bd1a9737f423e4c8593561cf441487790e920ac40e28221023e049c6a58c849c071a6428285130c82129c27184c10dca100c18a8dfd08fa10743038e8b0cd537f62bf857d0c0d352e0378049013126ce4558d4b07c226ca6a5c92d1b520f7c4d9c0a5136603326a0c1a9125933de05380cc95a30f7c0e448ab88ce22ac5684cb78986143a4ecc36102c522ae33684710a1614140b38181095a22ac66c8cb71ad522ae24088ab1a5a326c67b8671015e34bc389892d105206444ec48ab88e222ac3388cdd1ade32de057803d01aa1c4c38b882910321cf43978d3a915706a44c58471196e22ac05780350e261c5c41488190e7a1cbc4968d7101aa34ee0b1837901e1341e00980211949333e27186e4996f24b466f4ca584f2080a568c4670cda1e2e285878b0a0927be13c8a3493ab16c44cdc2791589119e2338dfe92db03540764961925a22bc28b483d8302141a233c96108ce029414f818513a9119e41e896d1132119a4bbc6a10a2d257e2d5847c88cf119c4af882b0ef625dc41e899b12d925de156828312ed27ae34c85bc92ef34b464d898d187125b666c817312ed25864b6816d12c10da6332836893cb11f44f0c41d0c0d277602480b492db2584233896d050634aa4b6c3df12d92586233883d1b46341c4b0880310561dec4628da907c20a0c15649d98e7a26aa4d4c9ab1c7e20023ccc82b0f3126161a8840292db0d844978385126b1da44148796800711c4001492f88e625b248bce6d1001119e6ff8467014e0a7c4ec883d08ce245c239892f032226a474089350b1635bc4d5873d10521de44c288c51c4924d648b8467107a24bc0c889a91d02200c415877b126a261605383e1055a09fc4c280ca926b2004414873d126a26ae23888ca926b12642ea8d70925f119c4c3891688cf245c41e892f1c02333c6fe898d12aa31cc0198041007a01bc6fc8d5f08ce04fc04d492f925e05cc66d492f88e611c449781911356162c49a8cdc925f20f44bb892f1316266e1f084990baa266c64249d982ce275605a89b18172014c13a49a988e626c470e497f80de39ca4bbc4731c3a246c66c492f814e11cc4bb882b0ef625fa48bc917125e059c4d48d9707fa05a46af49ad82da368a4d4c92f02da3692497cdff135206bc49783df053e26b24e5c44f092926b6745836114ba299453386df081124be4d4819108e224bc4b049a99b4a0f7c05380cd04fe0ab43bd882b0f32267a48bc9171352365c0b58cce935305cc0b68cb6922f11cc48b8e011236333a48bc0a708e611c448b83df135206444e58cdd0b1620044018807105220ac406873d0e961dec3cd815f038a0ab4158838901a2035413f82e5195626b44ea8c28935b047c11389ad1981272e48b83df014e11cc23880af0e361c4c38a87e3105220ac404877f0f3a1cf43a5858b055a0ac41c481c504fe0b940af88c101a235bc4e58c8313ab01bc06549cb823e089c6e789ad80ae26b24e3c807070a270e406879a9353029c239897710561dec48b83df12ff0ab413f80cf00de25fc614891b190525fe239897f19ba26764d4858a92ff26344bf491792c2245c65b493b8f3e1c7241ec473090220f44ce8d2d1a3e162c40487e30e362004414873d090224ec64d80a5138605c473c8cf6938706442388746937f12fc283499d907a06a4053883d032211cc4ce8e011b2e162c40088290e7a26fc63989c7199e01244e181670169271e238816b000526fe239858b100220a439e898d199e270c0b489be938711c40af80d5137f357c4ddc189117d1d3e406874e936f24bc2c549b384fe260c156876910521de24d8c9ab0b1526b62618100935711c4497c92f100126a6403880d0f36267a4cec83d08e626742c58e20933b20044038829101a1e6c4ce89a587be268e0b6899f86c20e124cec73d032211c41b0816502c203540b388bf1a81265e009802112f520f62408d2b107a265c4968e02932f20f44c588ab107a265c4c3892d133738944c68cde930f029c4c349979b4a0f7c41e80a7053e11cc4968e250812162c401882b0ef60ab413f80cf004611f42bf851717ea1a8446c836906c22b424c1c47304fe25b61b08258915724b4642483d88e6260c2c586a3090222ac4b68d1f07c220f44c98d06907b200c415883d0a3a1b344cac6910a2d264e0c285170a0e142c34f898f8c521a3a4b9c0a512e525b66ff84731306162c401882b115602943bd83e112d922ae23989830b1620243f1871b090222ac64d893b1a3d22ae23989830b1620243f1871b1156262c614893b18e5262e05389729157029c23989830b16201c406879b100620ac3bd829f1316263466783e105620ab4110822704fe3304067801f0026008403c807712f6059c5948b250a2e))) (q (q (ReplayFast.packedGroup 6 0x259c21b89708f37029428b886b11b11e5e3cb810f0006119c24184731a1a1e6c68783e10ce226723cdc473125a1a642ea81910a26124c27089bb0a0a33b433689a90b151e5e0878003014a0a7c73c8499092a1754204877d03221e6c3cb83df100e25fc065802308fa23642bf851309c21414347861f1006203653b8a6d0d5e29ca401cc910e9235f23cbc0a509321df40c885d5092a39e46a38db507c222ac4d580cb0e7a008c41488d90f2e144c27083610a0a19b41c2479b800602940878499053e1754204849508e61e6c1ef88070196004c01080231cde11f446c857f0a2609d427085050cda1a3c448858b0c560814401822110561dec15848078b5621ac23e479b800602940878499053e1754204849508e636cc1f086710b16200c403882b101a1dec3cd838905ca22ac06580130042008c737847d11b209d42bf851309c214144488911040922ae2d885ab0a2611f44b589810d5e139c4bc477d81920334011895e80070a7c0878003118a10241ef80f9853e27ba001c0f90322043c001846709060a7c68681af0efa36d41f0878b0cda24fa3becb930efa175433b836b04f20d8456040f98006119c241829f125a145c20488ab07be34dc14f80f891570a7c2048d0d1b6a0f8407c4003821e119c2418473000623144554003821e000c1ef829f08e6029c462840913361e2c336858b10121f8c38d80af04f22b0c479847d11b215fc564868f0c3e2b1c3578ce8915722ac2c588090fc61c6c0578c9e915719c469c43dd8986141207cc0a713aa033c01188d91335000e0878467090611cc1ee8003192a03e4619891b0ce2343c2ea878188d6124a07ccc95131a19c424c85d51a1d000e0c8829f08e61e0407c858b092a11ac0018c2081f319b4338877d0a16141462f88ab031e03e407a806f089e026a3c0c29f08e611c44db80a70cda19c43be8b970f010f762418473125a145c28d897b192a0f74687497b88e6262c4bd8c2107ba317a4bdc0a7053e10243c0898d197a0f8413c88f311b22b123c0c66d0ce232f45ca8e750f023682455c66d0ce2142c2828cbd031e132c4558da092df047c17281009043000c2c547f987be0ab23c0c4531155043e233847f021e38123a3c69f0a25043e233810f0e8d1dfe1f083848e8f11fc2418d308e3b24b44c9410f8e8e043c14f89b087af20843fc410f8e8e06a4233847f1316043c1eb817318550f5e1eb8781125a146c4bb877f0e391e060b98ce28eff11cc338858b131a202c3bf879f0f0107560ea81d106a210123bfcb2b014e0a7c15682b104fe088411380cf1986004c010807900ee0cbc13c817103fe0bd4656471d82e633921ebc98b07c20f5c1bf83e1125a33944c68e2a821f262c233847f021e30ac644898b08e624b464583dd8ce2246a087c467021e0f72237c163001a096a1eec47f014e0a7c237892d0a360f746008ce3006a02bc38d871d0fc61e7c3bf879d0f660ab4158827f0442089c0678dd5002600844bd866d1cea384c22984250a6e32921eec47f014e0a7c23983dd131a162c4018807105620343bd879b055a0ac413f8221044e033c4cb8cc287bb019c23f80a7053e11bc336867119ca301c01a80af1cea1c6c38a8e150fc620ac229877f0e121bcc04682ad1cb614dc110827f1bae341c067410f8e8e262c23380a707c211fc08783d7925a322a087c06707ae0f741f081b3090611fc238892d0a3638ac6728c09180a301c4c68035015e19b41ba87130e2a39d4414882b1c2a1cf43848453011a0894087474788ce11fc3a38e04902b20542f5493f86c224ce238896e925f0084101474788ce120c23f84730e8e24bc6998d091a6a19c41f089a2925f24cc14f840908fe24bc6d683df08e224fc0c8816d0ee219b41b0896f870a058471f87968ee305b423f8c031802029428585051cea06242568e131aea26ac06a87451d221f8c6448771130625fa49fc0a50a2e3a8c2d885b512ea11f2497c93308e624fc3a1858b100e20343cd89a48e87029423f866d0ce2142c2828c0b180e059c0c484ad1cea35dc70a80d51d22322c4b9897f032209fc4d58743125e20343b7493f88fe36aa499c48308fe11cc4998c9d1a66342469a8671122625ba499c47f127e0f7c4cf8ce312de1c6c3f1877f055a09fc67b81911265267e1ef847f08e6267c0c88c850ce2268e2c58807101a1e6c4d14c85926633924cfc3df053e33dc28b840913a924fe2398dad1b5e24fc65c474788ce120c23f829f0e8e34cc6d6892d07be06440b6893319c626ec3be8d750cda26ac39e88290f2e267a499c16d08e224cc4b7474788ce32143a384730b16201c406879b100220a439e89a51d413a8e05280cc9d4311fc49681911376350c0b889aa8e8f119c2398c850b162004414873d08fe11c449681911d4205b43a34ea1997205cc0014c858cda3214336829f0ef93a46022846f024e114c7484e038d32380a73ec80310561f1a701c6e70dc60d4c20181af0a2d1df6053892d035e380a233c4671bfd1cb6384870b90561cb2049c77d10321c2c048c0930002024273ac4171cea141245cc4c9097637f2455c04108de142c2828167095a22e2233ce2108ce39f44554e95897e141273ec671118a388a73ac4c90976352a727c5d50d32124c27085129ae31b9c3718353080534b640c872e95a31d0440fc0d502c5) (ReplayFast.packedGroup 6 0x132c2184c07852e39ca602c0610181300e4ea8098972f0a5c67b49b180c2030a4cec07b019d23c605680010185230e2ba883f85060962418c009018120be11d8243065d20ae03d80c890530184389871f0185208606188198016095a40bc21104160aaa40ac0351339201e0378e348beb17d4403474982d21d22379c0410de5204601e88c28fe311fc41040a388fe028a3f5c41113611e9e31b88f08eef02943bb479f8c6e38ba2b4c6370ad1108e2088422884f1044213442588221092268c63909a11a5631c8e368c8f18cc323464b8c66192a31ac6350d291a5e31a86968d2718d434944418826110221cc413087110fe209843e887b104c21e42ed85aa0bb2178c2d505e110ee209843a86d30b7c1b447678f4e1d9a39dc7a70e751bee3cf86fa8ee71e7c3b9475b8f3e1d6a394c79f0e511eee41587ba8ddf20ac377475590561d523efc7eb0fbd1f4e3f587d28fdf20443f847e3906220523e0c831105d1efe41887ee8f7b1f8c41f479d8fc61e72378c8190de11ee640c87b88f1f20a43c746ed90521bb22f5c8170bd511de3df84768f771ef423b47938f8211da3c7c7bb08ed0c4e3c983128deb1e3c18940118dea0042377c6ef00211bee37d80108def1bdc00846f18de20042376c6ed00212e562418e46885f105c21742198c7e08623c8c6d90f21113620c844c888b106422240cf814e033a1b6c2df06d912ae20d84aa8173029405c40b3814a02ca06ec2e301b90c0616e83008adf18fc2b7444b8832112a223c419088d14d620e85348853105c2144431882e10c2216c4170859079e17081e68887190422140c9814e032205ac0a501692b0620b8ac091ff105c47f46db8db61952083c6a3020d1dd620b8774963f12b42834ac980ea04fc0258ac588c6026a0a0c32f02820bd407d4ac38f561c22560c05b09921564218428f8832116c47f421f851e087a4eec28f065d276620b84bf086110ae0278417097e11a4215497b827e25ea4eac3fb133d26de03584130e121c843db808b011a0304061843b021a0eec106899c936301042a186f2935b1c24390808b0182047c0c881d0933f01c44cf49a987da0a54167499f80e60cba4bdc97b01f925960528964933b250c045889f8682227a4cdc66d0a0925ee00f809892933a6c116493f900a1622455c0a5030a27723a1c45100821d0c2464821806a2082388c79f0e2120863a180a28ee3029474347438f8e1c5405540a388aa1232050c0a10026028a39bc6270d1d1a9e20b84bf00b610aa233c0671285000e23380031c09082618985eb1caa1e3a001c00308fe172470042018412006410040cb814e01e414c80ca8b6b2524303446788ce03360d480a7019a032401185170b6a11f2233c0030e6e119c23f88ab02da000c39b846708fe1a9c3b888ab07be1d0c28b477188fe22ac1ef88210e87064449f46a780061cdc233847f11560a7c204874308fe0f7c053886b14ee11f4353857f180e0d841b68a5c8e8711fc45583df053e1024410819113de19b43a187709043029c06680c90b6a008c23e4737814e000c2e1829f12f61a6470185130cfe1cdc0b38821130602d400d847c930705b40b98cb88e6f24b40c8829f0006170c701866d0e6e06bc4c1893f08e60a941ef83611d42265e12c87458df21d124c1ce8b053e09e4486479586261e9c3ca473792f6000c2e1829f125a380c0c8866d135a1cda4bdc003090e24b40d78e8b12370d84530473f90561cfa45ec02b020122ae6d685c71b5d208632081670a0e129c6fe816d17111cde6d183df127d119e2338e1d0b963892233c5c70b92387a21bc4170855000e21b800308ce120c69044378e6e10da39ec7090e2b20ac38a4437821e10dc053800312f639e424c8495118a24440c888090a261384282866d08d61cf46cd8c771c16358c1f287488e7b11cc2c5880110521cf4410483b883611f2410c9ab1ac1202605388d90b62008c065478b882e016c216477d87ca382221bc0a70006043c233829f12f6231424c849508121df4404878b1b36382c1f284370a26139c4064809814e043c24c877d053e25ec4628409092a000c2338cb3163e334c1f288ab086e032c289807909c2201c282868f0c3e20323c5c10f12f611cc3c5866d1235000e001873782ce20ec087472f85be38ca0eac96b13021abc4bc4003821e000c0ea8499092a02940c280b50a0e006c27088d90a25075645e8467090634dc4cb84670906043c00188bd03aa064439787371306328a39bc47311a22082397c19108e61cbc65186710b162004414873d13560604649472f83021cba0eac29f101207440ea86a10e6e1462404c4831011265e462810e901311cc23881810e5e328c649867101aa162c40088290e7a2762397c47308e202bc38d87130e2e1f8c414881910121cf4397858b0cda19c42828cfd095a035401e8d3a932739c4158498387c219c449f4951806a254245ec10f12f6000a3b4c8bd0ed125ee05381a90efa12624b3c06f00960262499c69b053616f2488c0a70ef90dae16f83cb06d5000e087800302ce20ee28585070c52393c347869f100720ec289478d87861e34201479b87be1e5e1b08a5c80071e5c1ef810f00060294233829f118a102424c879b086e144c0c8810f07be200a403c5fb0afe15bc2e0480386c224cc336883b0a0910de28888d90b5a)) (q (ReplayFast.packedGroup 6 0x1d7e116875f0a913db60338eb50076104438487b70f8e022c21d848b024a06fc05589010e2e3c1c3d6861908493dae0d481d69d3b04bc74e87a68ebf1efc3af43ef80ee0fba7b4c051031202ca774c0371dd13d9e4b7848a9ecb06147714f63829a04ec1974f619a761c1a7afc76b0e2a15d43dd80af015a055c002825a9da316942cf86631da139760ee8e5c9eaf1bc438b4d9783520322069c0d31376365a6efcd3b0f891ca639487cc9b2f11b40698055089e37fc6f08c751ac2104c03380370ee2366477487090eee370c699c1dd01aa1bba5e6c0d51a652f260ca80c08eb71d6c405496f8e221f32070c6990a31034e236844f1c0a25bc009803300b2016c6688c751bfe37846b08dc3082611fc03381dd015a1c6c38987170eb21c7c3da86ed075e10f406984670116083c11480e103ea2f345e4879f180e1ffc6908795051626c24b7c46d089e377c6cb84c7086214dc7038cd11bfe31d42ab841300ce00d46e181dd015a1c6c38987170eb21bb41d781f501a225bc0454d97889e3d5c6cb4eb5806a3ad27a9c6810a09365e6ef846d089e38146cb8bcf1c0e33445e58dff1bc231d46b08413006a019c7a88f530e26170c2628dc303ba035437644c58aae098c21884c50b3d365e2408d9683e707740f94f5d8f721f226efc46d089e377c26384310a6e334463a80350aea02b438d88eb133616327adc7cb09193c0e01a85891c7738ec0564ec5910e02b26efce051eae33446ff8de118ea35846cc847f1e063d4c7a88d210b8a1c5c70483af052e3b1463b4d9788fe365c6ef8d1f1eb306a45cb4f5799a237fc63a8d611eab00f47a880670e2e0ebc7744f53891a1f1c38a8f529e0738142408cd1179237fc5e68c750826019c01a895b0aea1c4c38b87150e3e1ed43c783af136e2e54060843b08ce0a2c1448113094608a47814f5392b631147a8c03d01593c0e78184d09e9f1c7c3bc4f4d80163cba3b4c0470ed239aa7a5c71f01893d2638f8f349e8f007c04f4f458906230a7a1c5770b793d0621287b10f661d6438881f31e7f002c0464f3d8322071272dc4530076396a79dc4c70201397e72f81f2876f0edc1464f39835a032272dce5b0a862b0a79bc0470a86109a79ac06b09060302799c5750f753cc60d789729e5f15d412b4f2d80ea112440384469e5701d420c84631cfd3ca619c86469e4f142c28386290cc6181a2d9c4d5089a16cc2894f25895a108a2f5c7e90bd53c8e1ea82ce9e4309a47374f1f8a9a154c3034f1d80c23bea78dc03700c23ba438487070e7e1c7c77d4f19832a301278bc4bf08b610da699c41300d606543778d3283cf086c29981e69e2b1eb42114e39844214dc71c4ed3844207c209ec14f027a0cba4f2c6791da62792789c6270ab9137606484dd1ce53c461a583009e1f00ac068820505ca03b24eec1ad035e0cba26ec3cf13b912ae26e84aa9d6b05d475a8ee89e1b01dc03c832e9e1713fc28084b30fa617aa784c20f12921e9a783c49d09a212cc3e887d89e0b302420b84c3014e11f428286630ab2051e06c8ef4826f051c09b832e9e071e543f04f018832399a77fc74f0e493a7e0258e9e9dfb01fc1974efb832a3be64d580c09def03540774ef589a612aa779c06b090606540b58e419c820302266c687099a1432778c5571c653bbe2ab8c089ddb01840454eeb9db202aa774c1270115391614181dd1c893b9e02480b486c71be437b420986c60d941044ee584de014c0594ee384d202e276bced717293b861a782469d9f00847674edf8352262a76ec0cb11ea262a76dc0ad1db322dc2124ed78e423b5638a80ac9da715ec768c5790c0d3b3e0ff82030aaa0c02766c43d04fe159c2dd4ecb8a6e1092764c41708f93b1e110808c924701644914ec58442119a3c5c5570f153aae1138eab08cd041621e889d172903fe082801701fd3b0e1138ec192b61cf44a14ebf801638e275bc5550a9e3ada75ec067006a1c4c38b87b5075e1eb421e8467084a108c294820f0ad218643fb87bf0a913aee34386791076181a75bc50b0a0e19e41ac4ea99d5202aa75ac73d015538ce2bb82631c653ab672d8eab8e7a256a754c717075e022a751c7131d431c7c72749d980b6155c4ec4e9b81d22952748c6810b39208638d87130df21c7c4104e878016030a601c263180539e67278e718e421c540574e5d8dda380a72ac2691ced390672080b09c9f0a0c5ca4e479c8626c271bc0c900ee0cba71ac5771c67174c2cf4e2f8822019c22986fb0f66108a705c14b013113162bd8579096f12dc2628606980701342e9823f059626a41688291180604e60a481389c071c4c05547418de21d040ae4e018b46140c2184db5801602fa6d7c0510205366e0298261016535f62a181dd0b1a245c12b4d6388b61dd269dc71f018134ce39080c0818f031c71e82569a1f01544ec4d07803e026a67ec1dd04ad18b6316855c99db01d40184cd389aa1112007c283001e1c84061400f8ed615d414187bb001e095a3e1c57503ba1bec3e14ac395861092461c2831cba230a65ec453084532ce0a580a0994b267c04c4ca38ee61f0a649c0550169322e20081d6990b1f8c3fb44418ace133c2204c778802175c16745598aa215643034c2b8d321b9a0a0c0570281117603a845d01393086026823f013127561f689d4981700d40554c0980b2) (q (ReplayFast.packedGroup 6 0x109285fc22700c200e485f808ca1931dac7974f9788a63e5a863c055097e10da862c45f2187135427b50c188ca23fa765cecb0b3d42fe383871f0e121dac7224e438506390c82850bd80de301a788c4d70a2918c632d867481ef18c407b8f10a17713c407d50b9821a04ba85bc347216b18ac75250b3822a06c23d0c23f04050fa63d083e8a163120469dcd3b181542be1c78e8ea15b195c38188330ce942ae7368e3f04b2095423a800d02c51d5e3ab81f48f4b19e482646938c161e9232ec65d0d2540162e99004a1530d2431781fd0605429e29b8eeaa13b42740af50a5878a101a723c7130e3e1c6c37c8e46a1470d3418050a1869a1894752479389061e4a4e1c17306c202c41c389c30e31427e2ec8498a13b11c4060509b84fe0b3a73ece7d0b1542661e48e8aa12f1a342d05095830e231a849c87710ea00c2848c45f09351a7634e81ab0a2d423e1aa832ea11b0e54204508b818a3d3c1565089809a0bcc12081fea10f0aac19d82aca10b1a2c303430d80c60c32841c07b00614206828871f1fc93bfe0b8819507be049c77f507f850641f68288f4f055541ee285867d0d16141c25a90798c0e37f420e847c9dff1d240e28eff180941de029826b1cdd41d623c85c0a0e70354385879901de0e144cdc4ad1335416e033845520b6028a838c6df03b141be0d4898686970d2c17e506d85561dec484876b0f96095c239848ca0d71354289506986c2096a833c78508d9419606a870b0e7e1e64076815d03720e0a75cc9b1041a018406080350116042c1dd8eb8a0c7059c0575061852e1e1282fc3cb065d01a6034819901813d867b0808a925f004c497505d89020184246905b92de023282cc3b30519415e0248e6e929b0fd44a650558df2096a059c1830165414e17b81fea0a30a0c061504f847e0b42826c5550a9e181a7b6c47f1ed9412e19c82f08337066c6024ecd890640ea3c9c06b0e3e1ed476680c288ef15d41b084770f2624dc37c8163001a3e4a05cc271017141261ef82b0a08f17242ba848f208b39f42c450438076115c2114f9f92fe3cc47cf50418082108a81fc4bf085140f62948573190a1e7a81dc7b50e3e01ac7cb80c11f6b133c7da4f779eee1e7a81cc45f092940de033843c8b0f19b42c3503582ce2c7a819ce51067939fe20c845b1cfd40c603d8f7f883239fa1dbc6830b490c261db825a826b0cdc7bf411382261a52096c135061204b277ec07d1df940be713902d88a23882815c45700c2120438987170e3e0ebc06180c1011a3fe408583bb041a3ae61a08eb8a0530154218502780c212047b3cf6701154096033845301150c36032830c917b015c45e8206914b08b4452864aa04712742595021911602aa80fc41908f91c161128704a03b05ac78e435186a2101a80dc4570915406602b81010056081280bc4831f2d405603386eca0271204245501182f602aa53fc6870cfe38b253cca7914fe1084542500f830a02e2806c68d0d16156a805c18b01fd40266898d270a8634da803c18d0165378e2e485c51bc515662ac805b086140161318f08a0070b74171855e9fb3035401e8fd902c53fa616f82dd1fd10ea60c383a8a0032ffc7ffc45117dd3ff639785bc958700ec5618ff89ff70604265805902053fe622b803b01153fde02080ac9feb12040614ff3960a115c5ec4ff180c2019c5a64fef9682018457a4daf85ba0b8c6d74fed830e3fae342850e9fd3061c1fc8685074d3f9e0b3850e9fcb1f142464fe38e2a1f1c2464fe18b9e3c227efc06100d630a2775c0411dd53f763d684249fb715ac2264fd9926e1c640584fd7998a150c6734fd5902233e205fc061017d1f063e0883884670ecc150820d046517be150820d0bdd3f4e24080c49fa312042464fcf915212327e6c04508453f2e6268d6708ae35ca794c6111e513f2602088c908453f1e23f848c9f8b120468b4fc38c7e18f42dc4fc180c202327dfc05701f51bce20886f29f7b17247bc4f5b855a043c4848f5a933f267c04f411d802e004c08e4fbb8baa124a7dcc5c9091d34ee0308d3b0e25068634c81a09f6f0e1c1c2833305e13ed60c885149f67160c3c74fb18092026a7d7c1a910553eae22b84511f553eb67958dcc9f5737347d4cf2b18cd3e9e2408c049f4b01ac21e4fa389aa24aa6dac283055a1dec3bc876b0e3e36d47974f1b82d23c6a7d0c16b015d3e7e04d809d042e04f27cec0491e413e6e0c6826501713e6671f815c9227244c0584f9780d610ea7cac71b0e4e02b400080c09f2715d412d4f9180ce10ea7c7c8a908453c7602080aa8e57049c0b480d501de1cac38f8e3f1e3908ce19d82329f1b118c04f84eb088d1d8619881fe87d7085c123423384661d841f546638cc611f27c5c3bd0d253e2614d81a719ed3e1e228848a9f0b06142834f838822115c3794f818c22192a3c2c07b1ce5185632b8692867b185419e837d0f0923361cf88cc9eff03a409747a58d7a0cfc32387a507d13df623987c909193dee2e480a29ef31204246872901853c262bb85a09cd71c5c38a87ad1cd63c24212480f807e02b23edc6990b7d1dde7ae80a28b9b014c3bb43d78b9a203c1eb87db0bd315a42f484d09eef077c10a82569eeb07747b9c1e103be1d7a784c0670e121edc045808d087a0d047844f71990a1e9a7b7c33503de0bb411687630f0d) (ReplayFast.packedGroup 6 0x1eac3da8423084a40dc798c6190fdb38c43cf87f50fd9053e4a9814f1e6245a28c7d18f1cd11da63b4913aa31f458c3d84f3192e606b479880cb009201bc20f8bfb231e46068bd9180a3070e6c102516999c2053e2258f2b22d2053c8c1519b8aea394c49f9199900200147368f2ea32f0f141ca8402a32b150c6c2518d8aea35f24cbc99702b9462616e82e1040925662778504829f25644bf918d029e465410b9189048d46568c7897f1e620124037841f053246028c6c04900de02641108bbf231a36e40ee91938a86397a8c4cbbf231925662e4897f231209fc8c982211dce06340018958a32725fc024806f013213a427785c9014e45242828513000619b42d8848d11021f1c23e88dd0ae2162a8c1d1690896460a8c7c049230f3b9c7379185831a09d28c1d187230a107c6fa897f042e088413f8f391e6201bc0539183048e0d5c1a7918f0b86172c71691918d321ba28c7c7b112120aaa8c2c97f1e62012403782992309461e8c3897292b312344ac82aaa31b3cc479c917aa30f461c6fa518b937635e28c3c97f04fe3cc4065806f014e3ce48c35189809201bc0538f9f10de24528c3c049083e460c8c28221048e0d5c1a783551bb2011c21184ad03ba448c83685c30b961ba471651858132303c09e5183809246048bd82df122a219c83b836117a1460604c813d22ff0b7417085f30c06156c102517d8b96440a8b4d16919cd45ee1208239065d45e629b9177840608148bac2f704f13d6e1ef8f5aa2e70454197517185ae0dc432c8191162a13fc0ab8789039220b41f28630a2d345a4664516f8316141a8b6c045084945a67958cdb08fe172412e87c50f6a1f1c2259168a2d7133c3f184390fee3dda8b4cb2d16621eac3b588dd082215d472987bb0b16196429c853f22ca108c000843b087a459e2518c851eed459632c849f00db1f8c3fb87d91eee10f421c806d09a144ee2ba8cfc9efb39a402385430f5a3df449f500b8b8a37da7ffc3611b312c0e17b900a95ff06bc14d899c889744ec225912915fe2c0c2298be695ff115c2288afe889744ec5ff86410c7e113c037844b1ffd458e2a1915d91d615d48ae8e52a2c303541b0815ca2bf00ec113854303e5232e0b488caa2bb1be43ac81f3054633f28adc45119b544ee89d8bfb083e11447f98beb00de029c20c891500922cba8acc57503e6455e3ad858ca2ab26ec6b5816920ee38141ef857506c2271c8398e1f0e9607148a9c1911259271e2e38671138e162a8a8ce1d08a632228a7c29b035e033a8a6c29b053204f28a2c5752289452e1748388a29306342835145a28a245c67e5147831a142a566c3df06c22b328a2c5430b11450e793847ca2773cb489d5141878a100a89fc191133944ee227913b19c23e7c89ece1b08a6321a89dc44f08ae11446408cdb1f3f01bc0248f9e9e5b01ec88a480780f611242238f2d100e0134662513982f205ec6a15137814e01bc0268914a26b0a4c67b83c5059944ce16e82e1040d44c611e82f504013b1e02f8ec7125d3ce603b8f38a25f1064236886ea25b0fd41d644dd80f21372895c29319ed44a631f864100f6113245bc0b1116e108a4b3c13f12cd444e1339112a24f0104892cec50919448e28884f8a24318fc226511f88a2369288ec267212d176e2ed829713d715dc4f548bd85ee22f4100811f0442024288dc44f190e114c8188e1aa233049c774800901d9443611e910c82cb0b7416f83aa817b059405e425d88a2123212ac4511f8d059616d82d705b2010420880ad0e361c4c37c8e3f0dda017c12e825508ea09fc16d82d7019e06440b248c99192109a88bc1bb091d097616b82d90082097288ac44f1efd444e34685a4a22306a467b510f803600bc0ff510d85e608022fdc5ed0bf6158271bc8f51c6d442e320811b065d43e60b7815c82c7010422881631f8d02f605e8b54a15b0bdc1004e5f808e397a2f7c6a921590cee19d85ee9cbb00fc72e4bcd89062f3277dc1691df538be01d8e2e900f012440348f1890223c2561c45715853e3603a8f8c9fb305bc7ec4f4580d63d12808c03721f13e5e2418f969f4b0114808472b806e1caa32ec4831f490ee61dc865ca09718448254f8186723e0249fc93f084942de1c990b6a213015421b48cd8c562332883c6211129441634682670ba6168254eca9b14ee1af454e4e4982c6123245fc3f505a122a63768707011909760568e4904b5058e4548424817b02f40b78b6f02ce22fa05ec41105b60b5c16c8f571e3a1c6c38986f91c7e05740b180bd08ea0972769c7591da5440e1f282aca20318bc2ad4f5785b60b640208f571e390f461e885b88f4301343d050ff8296253287ec4631d3d414e02b9052a06b410481a8f1ca1f7104448046fb8902104416d82d900c2115c01d848d0df61f3287cc2db05aa43de09380eca1eb019c7fc50f388fe115481b50f184e239ba877c13f1841392e0268e4a9d6301d4758456580de1592876c075158943ae0b489aaa1d3114473450e78f8a1c7c3e3876b05063d3482850e58e7a02424d6c0611359438e2568fc8a1c31e244168674a1bf11f44f0c41b13c143760c880c8a1b7049c86cc1691ded435e82280a2a1ab00e4113905aa1a7116424b50d188ca1dd2867c07b1cfd43362ec8496a1971ea43d987ad0e3e1c443e480c3011a0a8c2464e5f9cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x69c0d1804d16662cbc8c0414f8896053c140874d061925b60b6812705d225b23a6c74d1be1201621288050b19251e0ed89469ab7171c74c474d9b56321c7138d7f13761d346ad8d4e9aff00ec7348543044e1ecc72f87111e7d356e0938d5b0f661c4404882271ba5356e7348dd296d31f7c089474d9ae600ec09390771c0a05b41ef8b691dd21d343844b69814e017c03385b322a912e6045808d023e088480c41478972051a571c4c316050c366708281829e112c140830c92933f3c73447d39e661f1a243c7a7041e04ac4a4428195c61f4c1408b6915ce121a4d9c27f0b7d121e2438d8d1afe11fc73487a90f5a1ed43e48f91099e028c2e2892b1b25121e6de80a71376356c4968191090e11fc6db8d551cd226cc87544879eee170c24684871bd93dde49584d30c821a643c18bbf1bdf19dc33f90789b7b171428e84910f8e121c3d58e691b6d356e6de8def1ab6150c033812715852da65738b689ee31354495900a96d32b8c3e9828116d2363a787c69507ce3dda5b4cb691bc711fc6f64b699376355c6f69077024e2da424690f50e121c1c39f87ab0f6a410c7c884ad099e141c495851502ce378c653c19122c12da609387c9075e43d46f64ae3850231b24cdc4d30c0d19a6334836c8fa70a046fa47838a0a138c371444d8ada1132140c99b0fa60a0457387831ef636923c1c03b0f8e1eac2128b8b171e36942f2c7830bc91f4e6d882818502304c3b78bab13360a0460985c9225241dc001848d0f8e1eac82184ad0fa6329c5718b68890f00ec3e387ab084a410c3e483af0f8a1ed423f905b21ea3e4481b81250d2a0f9c3d34281890e266c14085c90ede3c3c7bd848d0922147457380031ba206348244f0f85023c3c4cd4281890e266c0538f7120460a048c550498d0a142a140c03b024e4124384870f0e0e1c343aa87ab12121ed43a79043084a12b430c906d20e6432400181270076381c1ef81770552071413f8191019e017c14081dd05d207c2140c2811b9d43262569148a0e712348a48002a0db089c1128dcf0fda11fc81b5049a1ea02441138dcea0471f1c3d59043095a408c6bc8f6904ea3da40c687c9075e4044048811f01fe0e7428750238f920ebc09380912023089c6ec4fe78b92412279ec50b095a19b482188051d31121e243899b20ee17240538f0f20212b8e46e8e990cda2b8a3e9c47f00ce1f4a787c7c70f56410c25688dd0b9238962828d4b8cda3a623c1c0670f05329e3e387ab208612b43e687510f920ebc3b588dd0b92049c77480910016017c2ba8f2f0b1609fc150866d019e06447f381c4990b0884102474b89a624aa243c99b190a462c83b8ca71c0e05dc1ef81270b96014c01d80a70e9607140e58191090e389479e87b70e9b0d84839474b824e00ec3a5874d0e161eac1d79043084a024488c84ad0a6e088417285051e1e081453f8ef5005e0b846a54e25925a145426a8e249e7b3e4487a84cf0e1a14543a78f3ca02312340018f7180f616ce20c85b2990b1f243e683af0ea232147b8918a9efb11fc0339037011a08943f64f71a0ee049c774809100be0a9c703817721ba0712642d07723161f343a887c9075e1f2c48481271dd2017c70383df02ee07140c880cf04fe0ab2251c4a31909271e1f089c69337266c646876f18cd32ae03d84d50899266e64685c91336329e246907700062b9e03d8419014e16ca4cdcc8d133600143e3876b1f260d8483b8c748cd71a7c3354ae3831214324cdc7c70aea1eac21185c911ba266c2c54833895a14122d9c5b308f9208e07186ec8f0711fc01d87c70f8a1f243d587b5075e410c21290371f22023430c820f093a40f2186ccc9061a1e0c67347bb86de208a3c1c44b198a1dbe2e48f7c861b0c3465d45e58a7214fc01d85c908223dec23f905b0f8e1f1446e87ab0f761ed42c59043093e19647b89036861b053c0f48ce70b92112c571827f185a00ec573882b0322329c246849108e211cc2f2919b00ae14fc8b2830c8bcb1724248848d08e611c40c8803b03d2466c29f9165061a179400580091e5e1dbc73689370ef2408c15645e58b92466c29b803b1ff202340e18221055a45dc3bd81db21910c3628e85c91956002c797906d0eda39b41158d2d10021de42c587f9055a0f6c0e08caf2022446417687830e060c3441985e50ce94596384870f0e7e1dac4848f2f055a0034811c1c102bd329e3e387c90ed60ebc65380571e9a32ae7748cae994f00ec3e387ab084a14dc2e487cb12121f241d7876b1e5e0aac00581db04423ba48bb8cae95cf2b9c7bd8cda95cf00ec2e484110f8e1f2c3e487cd11ba1dac3d58909075e1d4482184250ff2186429c85751e5e09642c582ad00163ba47fc81c315ce004c02b80c9194e32ac8b8847f0f752c5617b901895cf00ec3e387ab084a14e429b90430c321f241d787c50f6a1f2c484876b11ba172420885751e5e162c155800b03b60b641108ee9204645dc58a847f22ca1eea571c14f19ce112c3c28e7300be2b8c5738cdaa0473ba40468cab044245da573c5c908fe1f4a571c5c908222b9c5718c2908fe09742ba87c70f8a1e3c46e876b0f6a394c2c5843b087a14fc29c865922cd1f4e01d80a320b61f1c3e287c9044a1eac3da83af0846109481b8f911dd218643cf90230fa61ff2140c03b05460a0404687090e0e) (ReplayFast.packedGroup 6 0x22c11582250246082228fce5f0535135e411808a897303841f98c8687b7080c1028279073a364a14dc14f034603841f9829b05eb44f4179c1ad0de50a6e1f980e1029e01040568717075e02a420f913d08da1bcc7e48a371c36321c14c8537095a019c6b9917509710a6670d8dab1eaa321a0d1c0e107e6053c8a88c891c3a3ab46ea8067008210440568fc90e261c5c25687b5075e1eb4233808b084a3af41108225023e14dc30c80030fda10fc24e810d09a21f743f785490a561bb407186e281c3053c58a841f07e603840d1840d035a0a620d1c06f1316068c7c4814b009a02645fd8bff22f5038679580e0853302a413b8a3a81c30fcc0708daa83c70b7408041ad8a86374a090c5c72205038658a83f302422ffc5fd8cf705360a6409e827f029e010405687170f5a1c6c37c890900de0fcc054829b053244ec7978dd303b60134070809f089e109429b91771ae605d40d640e197f62ffc110917b0556135c2e380e11c5106b60268bfb17fe02a404f844f1dd614dc10282031e2209e4179832e8243053c0208b15015a1c4c71f83f3032206b408f81451c3635cc87588cb0a0213fc02080ad0e321d3c0ba81c507ca38a41ef8e050d0a11d41ea87171a5a1c6c475812110221a642e186e6835b2c540a783f303c60104056871b17fe2fec0d681af22f60f6a0f1c14f008202b438b87ad00de0fcc05484110a3e2ffc5fd8d73035a06bc0258e9f089e05ac73489011dd6374c256853720320bd419781e322ed147e0c88041015a1c4c71f871b00de386c87588cb09fe1404090844f013e01341edd1631ba504865fc8bfd02ea010405687190e9e1c4c3da871b121210444808eeb096214e43f1878910721fdc3ec87e5105a04841ef83db07ca381431a8e290cea147c342869915b904860e481c50a3e04842e384d105621e9c21c411d89ae047258ac3f31c4d1b8e58a8d7487e70fcc22b86e3177a31b2408c041102216225decf2b0dc60fcc2288dec8dc70fcc22b86e30b9232347958bbc9e4b189c2b14bbd8dc617245de46e387e63cb40a783f308ae113c22886e31902052c050822100de0104056871b12120aac13f8e728dc70fcc79686e307e63bde228845719011b8e79586e29bc7051457148ef828a130c27e481188423bda371c14f00821b8c056871b07e6114440891631b9920462288041015a447c5f78beb00de1c5c696871b1212113c026881119ee09fc1558221229a027a408c04d17de2fac037844f008206440d681af22f605ac74f809f1ada047c06a881101de11d421088ee977b40b41f946e387e6114422b8c8d0bcb3cac71043f3829e0fcc3718bbd1bea3dc46368f251bc617948054f25808202b47358f249ee3053c3718bbd0082069c792cfaf1bd92ef637183f3029e2ef46fa8f711e493dde23f8e6a9e4b37b402080ad08fe39ac6364bbd977a010405687151b1e1f1c248851d1f4637da5dec041015a1c543e38fc71bd91b8e0a786e30b92010405687150f8e3f242468955095a2ef47d7866d0006364e0c3850e977b053c37185c9008202b438a87c7092212344aa8fc70e2638fc5738d928dc7053c1f986e3177a01046468dd92022203c38d87171f921d641d784ad12860244005811f03e20b940748d791d8b060407f4bbd8dc63ebc0a783f3191a07a402080ad1f921c4c38b87b5075e1eb421286191efa3882371c14f07e62ef43718c8d1bb23ab47104bbd87e6053c5de86e39d8a3e8c3714ec58f0a09fc02080ad0e3624241568db107ca13544958e2c977b053c0f480411c4211fc6468ebd01590fce76f8f2b029e0fcc6fa8ded008211fc2088d8f177a2f040b580ab1dd61d0c38d87130a7e14e42c1900b0df21ed43c7850109fe45ac49543f3829e01041f985c9015a1c4c38a8e3f0f8e3f1c246849112aa364e001866d1b4a14740b585091c4624b46b68191135535f628e84908dc7172c71643f3829e38840378e7304fe03241e783f30b96170c0658041182638b46d88c0f1e7202b434c816b065e1c4c855865306c21b8c3428e0687e701040d3cec51f8d02ce02980b2829f069c6f8814f1b263ddc0098e7304fe00cc79281a71c4e06141f985430aea35f48ae866d0f62143c2568f369e4b053c6c9805312d11596026856497471ea479243f397462e841f94f77829e25a46c94f3f828605f60be80fa9cbf06a40674dbd844245e26c9cce1034f053c83781a6965309d4807480789de07621f9c0cb1f120fca3a6c40d151d02ce13580b287e738dc7b18969201e061402981d907e609d20d3c1a719ce332422b84510b92113c66d8c2d165e1e14403827f2289069e0d38cc881fb060407e45e583521d320d3c1a7029e339c6c9807700f201ec2f2847f00062ca45928187035225dc1978f631b79179603d803b0b9212343e387ab084a2cc459685e519b5364e6c9847f0352241428d80cf09aa135c4bb829900062c947b1832f030e36f61f981d29b27172424687c50f6a241426784d51f22336a6c6c5b70a311d3634c84d50a31069e0d38c2c861b0f0c20241a7834e0c3413e841f081a3f5c51d444b8c7613ea186c14f0296061c0ec83f9034e339c2e4841f081a17847eb8a8e834f053c0d3804d083e2ccc14085f30c06156c13c9132850301bc0a5804d0132090476e41a780de053c0a5804d013208e420f818703a2)) (q (ReplayFast.packedGroup 6 0xbcc70282011c510a4669c8cf91a62348474382018aea329a09cd09f0bd62e9412f807102760a7c2c08041083e04e43d08187040104e612f83f5047e413c16385c305220a5417982cd17fe2fec09c47a1990e36f4647420b9ae636f46bd420183d20104208806112b629e43798fc90e261c5c38a85370a7e0ebc3e3808d04420d0410083310f42039c26b8aa7041622923d0cd731d3a35ea2f5d09f027634c47438041224e3f244aa82f9895a12e209cc13900423082166c04d047e1e840ff82dd05f217ac026823f059925ee5848b05065d01c65d2813b1e2201c4379897b213e38a24bdc5390a7e15d460c8c1501be01042088481015a3f243898f0b0f1d01c676d80411b7a01c40a0c671213e3812038c181008236f476d80571e463c5409f823f014243bc4bd801f00e601c42568fbf08460b743d888eb1d32170c4d4814108d62ffa791c04112b629e47e4871b023e12b447580ff05ca3a642e184991386381278ad09f190d3c4609d8d391e2234842ba8041093634e42e185c5093234c2788cba51db701041fa825f02fe0bdc89683a30cda0d7402b8575100a14dc103802b03b6040c12d84ad1e2a1db274ec5c51fa12e9609d8e6b1d3a2e943794ebf9c0a3af60bd8d72975338240bd8d7a974b0a7c0208543035a2ea45d28fc9015a12b438987150f6a40e46e68483136e405c63384cf029611ac27b4eb380c23d82756c63d0b7d3a7602087eb1b7a376a743c5c51a7139ae2c0841f20121bca71dc12310290f660bd812301d2135c1c481df07b22052645c0411915380e0c0897a9b7b17141794ca78ce205ec489438581621c6c3ce881106c209fc7918384994b0d8436583849917120c7354a7992b61cf477648cb84be42b224dc67102e6244a119c5371db504ee119813b1196052c200844f093620ac02080a104420764645816701621c6c38987590e3e3cac0c88041177a29e40f98dd294f3114453c8dcc977b150c0d68ad388a2373253cc4811d7e0302465c5d70b02107c09d82331056402420688cb089e052c05082b31475232e20082cf044220ac20080411a26052c0ec816701621c6c45bc75903e520ae22787dd847e32ca3ecc63b0c7a1ba2119c233027611ac24d45eb8bee156a179c48122490b3684488ca8467175c11982cd0d460bcc0d98041082202b424087130e2a1fac3798fc911361f1c5d48ba50a7e14e445b849f0a0217ac29142cd846601042c0841f201210943d886f90eb22ef468942338276100411f82cf04660b34200904f04be381411f82cf04fe010440842cd84fe010458a4233880204ec11f82cf04fe413c12f8ca48277175c166823302751a6e0208e3a82771004020869b089e126c643895b0e261c5c38f8e3f075e01845fd8bff1d2635cc3ec811f027605340448221059e26a475947d983b2075c0b381911df11a6e24c84010082321c4ad80610e261c5c38f83af0116023408f82211055126e2ef849a859b08cc4628d3084670b346de80410b02107c20684010d4606cc34d845718ce150c056871b0eb223ac2ba8b1503e61624119848915a51a6e2eb8041015a1c5424084010fd61f7463342cd859a36f2278c06122a60302166c041015a1c4c71f871b11d6175c2428401083e380c22784571fe62c2458a8e9304fe3f2c63b82cd046e07ec12f8c7502f6329c7b1869b0dd216f427887d9091229e2701c041015a1c543898e3f0bae12042008fc90fba12b45848b051fda2c5463a827f18ee08dc7498c4d02f6329c7b1869b0dd213ac4954ca7994e075a6decdbd0f6624ec7fb4dbd9b7a100414f804108462d545ac8c3b095a15d47f680ad1a421c6c38b86f9075e3a4c67c8e0304420234048800b00c6019409483091e5d380e63b827f102136f622b8c3a994b01044088d2099131a143734bbd8aea33f40f9827f044231da410c82101592c562408add815a1c6c38986f90e3e3a1c797498b9f1e1232465c139194922de2408fb31fa120e614a869b0b7d20ae0eb82cf032209fc05f482380823dda408c36102e642ac70147e58e2a1eac81a47dd80c21c2439089431362088484d47d98ae215f42bf858b0dc719b433ac50506b313041ac451f8082141428584ad02ce22da287c16f015512e63368d92853712b414d43f3844e439440743db84420b94100429983163faa0a7c27f2275000e1f980031be1038626180fe8007000c7d783f301c2321c0a783f301c2000c7138041015a1c5c1d7871b0df21d643c2827f105606446d5857522be095c6e9800b001a076c14c8d732236147a14cc041015a1c643a787171a5a0ebc38d88eb024e05d414c8089038a0a9c729438b87160da217ac88f025d0a6e0c0850e8533010409381751d6a108407741a3853235ca001c003029e068c07083f305e9000e25c829b07b6050c0d983f30006386a28fc05701521bcc6de89428007053c02080ad0e2e0ebc38987b500ae037c054841108a6019c2a486f31f92022c110822b0a6e12b480c917705ee076c00186ed087a042474e40fd8286130c07e43db81c20fcc28f8c87029e0104056871700be008400983af053603841f980a9227a1bcc7e489430a6e12b411083da8a93114c233451f81c20fcc89e83f31ae6147c13f814f03463f2437985390a7e010425c83f3095e02b438b83af0e361be470d8bfd17f2019c233857504b2) (ReplayFast.packedGroup 6 0x53485e814d053e1184026823f04be0f6441186f30a6e24bc10181db07ee17ac02080ad0e261ed438f871b0df21bcc29f8fc9010615d479784430512386c2318ab71f1a229c56543f788c2053411f825f10460104056871305e636f424085c3114a0fdc164827f16292296795903b1c45208e230825f029a08fc3798537125e208c2f58d309047010405687150f8e0f641668d390d32175c41143d988c2097c0a6823f00421bcc29b892f07b217ac6d543d980420534230804d047e1bcc29b8041015a1c6c37c825f0406076c797827f114a0bcc6de85c307b236ca452c0211a15208e1fb8c8888c305344528041104639ac3f585d9092e11847798dcc914b01043f58d131ba636f46ed86850a3d208e01091950de5204e16e82e103fd17ae2358e4a8bbf064479a44438906197480b80691e1d0f6e0ca83fa86bf1be40a742c78bbe126212cc66d0711068e0868f06829b427c0a68c87029a008414f80411b562ff45fc87eb0de602b429b87170e320ebc696874f058e34c42ba8259052e0d7c0d18d73133a05d40938eb52232064404881c500c6019419a905886bf01040108dab0fd61bcc29b8dd3015a1c5c1d7857504b21c4c71f871b0df23f242568bf917fa0a7c1af8e05088e0d841dd81931f26002c0ef881486bf097c45e4259815a1c5c1d7871b0df2374c5fc8bfd053e096412b800b03be3ad44a1808b1ae6088409288cb102a0d7c70243a9824e0f6a163c0211b5601040568717075e1c6c3ce8fc9095a1bcc29b87eb1ba60a7c0308a7919163ad44a1811f1c3635cc110901909aa232c1728e0502f20ea44958e28829b0b1c2218021008202a462d86f31f9202b425687130e2a1f1c1668c8f0bd630ec0a685070a3e1a6e342818e829b1a642eb82970b7a15f42df8041015a1c4c71f871b0df214dc5848b05029a1e8463a414d829a232c11b821913ba26722f5c2cd191e24ac76684d51901110e16387eb18cd0b1e1638443053e010405688230e2a1f1c34d82cd102617ac4ce892d1c4517ae2f58041015a1c4c71f871b0df20a7c4118191088e097c3c28dfe90270104056869b0bd61c5c1d787131c7e1c6c37c829f10463f242568f830a6e3b1c26c80cf0322229440984471ac1204e02b9131226606442238dff179e204a452c14d117a2dc45ba8d6d1027087c4ee469b808202b414f882300421e146d2421f80f608dc2b6821e88870b1c2f58041015a1c543e387131c7e1c6c37c829f10461a6c16684e51a7234ac2eb86990b7e15ac221825f102520a66f7851e902734843d0d153088d110e2eb86990b7e28dc165844312551a6e02080ad0e261c7c0108d0b090236f42788db2858f17ac0208f830a6e1fac010827f058e0a5c0568717075e1c6c37c829f16aa2d64685857504b2095c00581df1d6a1cd40458cf904420494465881506be34822f5c041015a1c543e3829f10463e0c3f58021232a37341668fa31bb5139605687150f8e1c4c38f848114f230140dd90128057015c17b88cb20a600ac0f28e85020513660208175024e23e477587170a6e0ebc69683db81220f6c88c44b98f6a1c4a223c17307f70d847c9800d02b90f661fb82c8836b12043e387c50f921c5438f83af181630140da8eec875319c41c2c3e307110b362e28d7c858f0104240882901590a4e348880d0d621adc544420b97f611445f541f788020fec60b8c1b11e900867ac8020829b097c8864079a2220a4c0d4851b1b2e01e40a641ad868622920a6cf631c6e0fec7b541418a862012038c3f512390086038844f219a008209dcc8f0273114c71140bf8a86376a010c13b027238a409c81ad00e2113c3ee8c87035a01c409c844f0fba008411e814c804301c42278139035a1f7489e8d3112b61c6c4758575027607dc2e180bf0282163429b8021029b2fec5ff913d089e3dfc26a85130d423bf2010d13d089e05347bf84d50026008427d82018662081205fc95b0e261c7c22787dd227a0fd412f82c904fe02fc66984d5032236320fbcbfb17fe15d42c48e990a6e19b40a084b907ea097c0c383a9125e4434223844909ca13642b6905f03a504e60d68071089e04ec22b81390fba323a09cc07108ae06b4227813b008217143ee8139015a12042ba871b0e2a23ac3e385891d32123c29b866d0ce21aec3618c7507ea097c6c984c1158e44343d141ad827607dc714820103ee06b4020820b058e3814338822122b10b1e0fb8dd28417080411081f7035a01046e9820b1e6e22dc3d8420b895a07dc1008dd3044206b402084b922b10806038844f040232cc0fb8c86840307dc0d6813b1ba638a434d895b0e2e1eb479b84ad04160504100420b897208062ba858c83ef01c4227813b0b02107c2288457081a07dc5de8c811c46052c2e28a3b01420b0454741f7808202b438b87ad0e361d644758581083e10340388457089e04ec7d485431e6e12b4100814b159228ec05089fd0582088454781f70b8a204a100cc8f0b8a163c33686711b2631d209cc457105630ea038d09f027201c45d281e902760a7c0208291041608042e182c7182a30645d48e291c1202c458a87170de60a2414583af0b0a0b340308e3b14f10b1e020820b0402170c0f4829f082236f40a08e0517fa2fe475f80b10e361c4c38b879d075e1eb421182c7059b1e8411f8384858f01841ec8a788403))) (q (q (ReplayFast.packedGroup 6 0x374a2f5c74502b917765bc8b77065d164e0268812899b456c67043d999a205b465d43ad8cf21a1c2c990de8753190427c43858d1a147a188c6810dcd0bd606a90f8846f1a0428f42338cfa42120b0c15d02c200340bcc47504b504260308ee881db08f411b832e817b130c14c409f817a03b42f5809f008204242e98179015a1c6c38b879d0f5a109429b9113046638d413185770b3a19b434087811b560f647028dd3070a38a2119ce631ae505e604f85eb01da02f408484811f92226c3ea84ad0a0a1a040bc851d1e56388a0bccf2b1b49042602081090ba60eb4056871b0e2e1e743d684250a6e08cc0bc817b05ea098c2bb909f0b3a374c33686870d020ba40f68e290712295c3658a588467174c02080ad0e361e740848fc9095a0eb424082f3113614143368681046605ec17a826307520c446ed43a98cda3292188c2e913850bd602080ad0e2e1eb421285371c6908ce33c86810d0e2f3c5e583a91c1105e63c08e0482131f547958d6c817b027c2f580ed029a0a7c05e909f190e04246b940bd817a0534020829f090205e42e182f5046602b41888fc911361c6c38b8c75095a1e743d6817b084a14dc2828e330cda1a0463384cd191d0bd605e82f5189905e602082f281db027c67c87891a1605d407685eb082223e44808715095a1f1c0bc8f2b1ea634ac2ee8d38875b061c1fa82670d1a0eb488990a9117d05e60bc8d308f132d6c5ab809f19f217ac20887891a4205ec48084ad0a0a1a1c34086791a720ea64f082ff1ccd03b604f8cf90bd6010461d80ed1a1605d409388f91dd61c5c29b83af1a5a024488c81ef1a26098c1d440ed9876027c67c85eb008210443c48d211f4a05ec38d87130e2e3bac4808759075e34b429b8e3301da344a3c4d0950bd7027c0a68d37029a17ac7138789113232323c4c14d1af20a7c08445eb829a35e414f85eb191a1e2439087b7104636c43ea8fc91c4212b403a84630296392c4a684fd13f6428474d4823882205d4775890108c217923c4c14d0e2a23e47d28db121fe381a2f5cc0d0621177628e84d788fe3e1a1c2c2e9070904260208411015a3f2438b81091fb91336365914a8623010405687170f5a10947e4841102120bd2076c1dd05d2135c0f88009010a03b2084c619015a1c5c1d781090e2508ce88985eb118d03160ca80c4821329e40308fc106823dd426b409f8082042441183110466027c0bcc5dd0f01027e26685d322260104056871b0e261be438f8e3f013e36ac70281791061027e7e484ad009612043ea889b0a0a1a1c3408145013e369428e8e22813f01d4231809f112a13f2266c5d321c60604889813f03d603fc11f8243099a3a92188c0410466208c08480bd062620f42ee911321220c440208c811de6316a188c041015a1c5c1d787130f6a38fc38f871b0df23f2453c83111b4a1e246ff483d8626042441180bd01be01040568fc90e361c4c38b86f90e3e38fc3d684250c32174c8898e3504c620f45838c5b18ea319c1b08179032a14f47858160907b0bd46d58e050f1305e478c85e786c211ba189c4c310790c460208fc10682120c7cb90371e6a2e5431c810d041e0eec5b4831285eb01042728fc9008202b438b87ad084a18641d78a791f821e241a083110bce0bd2418c361032a11bc418815c88df11c4239846e9053077483448238212398c69888231a16010405681090ba61c5c3d684250a6e3f2425691131a423d4c28f83611a723a3c28e8a6090473f24256883c9033147444d48158a3a246a3d0cb4d16a2181a084c10900961e840a2814d0faa43b471047d5808202b438b87ad084a1c4c3da871f08c23f223e7c71f0f6a11821e0c3c1059d1e860a68d3683d7012c7014109829a0104208829f03d607a46068c111a6e323453c895b00c21c4c38b8fc9075e1eb47e08425068218647b986ed1c8e0424144828b102907ae06f814d008210446068c111a6e37646468a7912b6018408f87130e2e3f2438f83af0f5a12b47e08425068207ac30c86ed02121e2471387a1025e3c6424190c51c411e86250888e8f13256c02084e52055197e0a68e068bd7059c85343f78d1a168a1edc0611f8212047e880c3044239320a6c14d1132076a148c0411de5076e0a690bd03b601043c482911c0a05e4058871b0e261be471f83db1a610a463c4814d00821fac05686f31f921c6c38985370df21c7c71f87b50f9e08fc02691890cbe05e41ed814d0f12010405687130f6a0fdc795871b0df2076c1488d2b0aea175c34c847f0bd6144a1fbc14d0fd61bcc7e48041015a1c4c38f87b50e2a1f1c3e7823f059a38fc38d86f90a6e037c02591890cbe1f543d0848108c20fda3d0c7a11a711f560a687eb0de63f2402080ad0e261c7c3da87cf047e01d487e465f808202b438a87c7059a1c4c3da871f1f921bcc0ed8bcf1a42382458a85d704fe118432f8dfe8f9f344c2308fac8f1300846d58021008202b43798fc91a162e345c8871305e636f458a871f0f6a170c6d9827f08c2369432fc6990a2616f426d847b105117ae267843b087220642c1c5671365118632e90171e6a2e5410a879f07ce044a221c3c70b790fde3798041015a05e43898e3f0e361e7437c85390a7e3f2420891250b0616143c7849f09661f3c3ea87031f6e0b5c32f878907b62d3a1ecd1391c09078e17181e283b7) (ReplayFast.packedGroup 6 0x283c5008a170582063c50c83a1142a161450d4a0d8c0617cc4fd804d0ac6113c16e8a11142e28340f78a12942b3dfc5f84a139efe2e7a4fdc851109e24524fbc19502ae05ac38984810e3e030402f8f350e2a1f1c858831f064606c457e91150902122c04f8a1508b62dd24a8c451013d071e13081c683eb077402181f4926f01245834157863e0c8c0d8819505be2cbc0ab8a1306c23e6c5e8459180a216420abcf9b014a065416f8157009226ec50985cd160e0d845cd8bc716ca176e0ee80431799055e0ca84810bb60d8457c8061180a1c8439183af02ae24dc0c48b65024e3c6c7fc844f218e2f1249bcaf9032a0c5419189bb16ca05440938a9e82af0d840b4815716ca3ccc565841109962f122edc195162902ae5c680f5177e176c0558b11032a0c7c19181b105be284c1b089f7163902ae18f832303622aa40558ae9126e11544208b4c926f05ac0558ae918161c5438b83af006a180c2ff85f30c0a21043d08ff11eaa3db40458b3b1696047c02c89fa815705ac4808b41007e02ac38d87190e2a1f1c37c893712a22afc28e8b5f046e2aba55fc48b092211bc2e183610aee44745a44951957e254258ac2df14252afe2288aaf88562d2a554c16b063e0c8c0d88481032a2aa45578267015e1c4c38f8e3f1e6a0304004815d06c23cac5e34aaf832a283a554c16b032a42c418f832303620b7c509836115f227de1338a0e92a33cac5a6490184c6071a445cf490e25204e17082dd0aae081a2edc0f5171a2efc1348f9d0bb6222c480831506460b7c40980df024e054478d816516920d844fb4813863e0c8c0d88f6905be2cec0ca816510262d92480cae905be0b740b28f6915f22bac4a8890115e925467b48aeb008a059457c817705c20b7402982070a6e10940ca80d506c23e643d4488b8bb6107c445490185d20d8455f481386c22aba2edc5db1f3a029419083231116105c02a881291173e747f945db9f3a09a42ed8b4b15f612040308195180a1c8c1d78f691dd22d9a409c9151e2e02022edcf9d06420c8c02a80a5082e2454040859380aa3c5a2c8c1892005093e22b809e838f08fc2c940f5971a2efc07a81c7219e093c5aa845517d5093e20b80a70bfe17cc16e82e3049e01642638101020623fc604818b0a0a11f4274859112561a3a26cc05905ba0b8c01a84c70202040c08f81671d51093e5f5824f00ce13645898ee9052e1c1c1d787b50f922d6c87980a30b8a159c2e187db166d136623f90bd1eaa12fc282850702ce063c44586850a3a2dea127d0bd15ca2bac57e817508fe2c5428e8b0d097e26fc34d8504838f03d45df90bd049e071c12884d91202204c572814d0bb62c2a480c9011649204e4d48b2e89b3094457d8b2116ce3d545e9425183b62bec22a8bd283b7115c75741c7a17a09440ed8afb16422d9c5ba88f902ea049c38c874f038e0a5c89f41dba17a106405382e105c601ec018805d090a211426c81db165d136685e8323062a054416f8b3516162ddc0ba84d9024e097c0c7881317a1094685e8ff2849f03d45df90bd04a22bec590816b18161c4c38a87b50f8e2da45e9807b222a01ec5ba8419014e0b84171803100ae2e7485e8afb02d6302c38a87c70e2638fc38d86f90176122c23882971e0226745ef819107f60b3489d8951178a2f84106824f03161a645544b758a3a3e8c5f04b69a17a2bec23f806708aa10ec24584cf0a3a24ac5f0425184a22cbc480d0bd16ea2da420885db08ae26a40b58c0b1dd6240438d87130e2a14dc25686f91c7e1f1c5d2901b0922170c88985e7178d2e9628e85050d022fd25bcc71512b5176e85e8afd0bb611fc228881916192dd62428ac71d5e076a5b4cbf113522c2a128c0a7165e09447808c0e908b029c7804251a17a12147f981da81eb2efc603801304a203d479086030be60c8418f831506460b7c4dd8b670bba3e6c5b285cd06c2158c4228b6081eb09445df8c0700262efc64985cd1e420b741718b711e76180c2f980f516d127ee16e82e31e7509465df82970f0a42f418a832301be054412885cd1cee099416f89f5024e27dc1b08485178e034c22a89fa93eb0b7c16e8af515f2231e174836114a1094685e8323062a037c0a88c0700263c8402f82970f0a180c2f982df04a22bec5858f9b15f217341b0856315ea21162a18a6284a30b7c01b8127108a27dc4fa8b7517a6035422a8251118d2dd6093848508ae11b44fd4b698aba10c25adcb25166a43cc2b38b59852e15dc2e985ba96ab42f45a7c321063e0c54191897a962b00f4810488b95d62c4c4458c0a960f0b84171841919d92b4e20c82e105c6012c6764acb831236ba564c06f1149078e025814503c518c630b863082cb0634346827102c92b1e22b814c8b0f12fc282858708512a9e02d8f16954306441fd4a8f82b61bb24f2c4c3028e141434389e49513113c8638c7a94af3e4c0ad86ee93fb019c051896f1dd1270e22790c69367113c35349a98082114476a8f6c8b0f14dc2c3494d81aa3972497c5051dea08ca48ec4551ea9246e22a8e109197114c7aa48c78dda1c1c77448bd999e071a45bc53703e5229620b804f1229223e0b9803f016120f628e848e906323b40f788fa904717f434741f585d207d2409c36115411e263c48ca9008632fa3c4c03f007a35323abc17b05d21d5c058474595a6)) (q (ReplayFast.packedGroup 6 0x21c0558c1d16be0a9624090e7091d072e05582ad010e055c0558b8d181e2cbc5ab85750902208487380050002123c0de80c6818b17bc17640878b021e5c1b882a513d6021c35186830b9e0b7c16e8a6514b2292c54a865b0c2e19cc41688371f161a6454b408786c61e5c5c680ab053e0c7c18a82df05ba102c34683a702ce02bc389871f010e072c5af8481050603120e5c9eb06c602ac14f831f062a102c16f82dd0f2e1a341d38167015e021c0c58b7b0e2638fc2bb82a5014e33dc7648f0103222f845fa89ab0e85021e1b180af0e2a1f1c38c874f0e3624244f582a5171a02ac28e83e50922123c15881c90396113c24082210322047c0438cf701422ba24f5c0ab0b96305c2e182a513d528860b58e78854b1e5c34682a50b9e305c152879705be0b74055829f063e0c542e7840b074e059c13f8b8d02ae45f43bd8715015e2cba152c27f0f2e2e34055829f063e0c5416f82dd06c60a94351917d08161dec1d3871520c50a965c68fa114420c843cb80ab053e0c7c2bb829d014e1c6c38a87590f8e28945f5841900f6245401982a5083e283a152c2a517b12896219879b1f8d28863cb832101560a7c18f85770b86172c14e80a71d92283e30185f3182e1a0c84b859d04da1582152c321053e0c7c2bb829d014e0c5419182a5114a16745d3897b126f14dc11381f28f37029c2428321063e0c54191820b17d62f6422a8ac912f51e5e0558b8d17960f7c3cb459b80c241421b1c157165d0a9602d826d1025055e152893706c602ac14f84850b361e6c0ab8b7f170a2e1c59f847f1c9e1c7c05b87c51726172412e415782ae05940ab80ab053e0c8418f848506c60a942cd879b053a0c542018a0f05062d041379056941f02dc5128b9a82af1214055829f06c60a942cd879b126e012418f8315141e055c2018a6b08fe28845ef8bc5169617241ef8283032a422a535c29f06420c7c14e82df169a2f1c1418acc94430b8416e847f14422d745a485c904ba1f1c3e588dd1212394c7f385371909288623f8e4f0e3e1f1412e8a118b92303a507cb9d173e2eb45a087a188a201ac51041578092180c2f982e105ba09ac0ab479b8092029418a82df05ba01bc48a8ee71cde219c4308973232e21ac1b9879b00062e7483b8bc48f3702dc8788b9a8b370a9402480a501560a7c18f831505be0b743cd859b00de2454878886710c2100c43583731795166e5c680ab053e0c8418f829d0f360c5453584030b360a0c52383df1795166e055829f063e0c543cd8363054a28445358403126e012405286030bfe17cc170860505ba0b8c3d08b4908a20f7c82b886b142e29a4018859b012a283c5374a6b854a294e02490f094230a7c190831f06462e145088b4b053a0a0c0ca8a5304e206c45564a53970a0a7c18f831508062f14512c3df148d28465c28049014a0a7c18f831500de24548788403178a28361ef886a8f3707a4152804901560a7c8c342a586c602ac14f8485054a28343cd827114222bd457d8b0b000617245748a1985064512508c0ab06c60a94506879b04e20a7c2428a11173a2eb422b8003144928461b182a5015628343cd8271062a0c8414f824517b20774113829f090a0c8418f84570006464c14e8a1116b91e6e5068315064202ac14f82a5048a0d8c30185f305ba1e6c57a8a1d146207bc51d81650ac51e6e5068315064202ac14f82a5048a0d8c50c8b9d08ae05943cd8bad144b2d047f78a218b92286e1418f789433089c50e4a0d979602ac1b182a5141a0c54190829f048a0b7c16e8a1907be2dfc1138a2106e6288a50cc0ab0f2f0a7c18f831508060b7c3cb4a0d853e0c7c18a84030642091430185f305ba2bbc57a8af907be28d45078a1714de166c2b1479b862a0c84055829f054a09141b180a5090a0b8419182e300062e145ef8b9d15f61724113803911aa416c5e9807b006201440a88b67024e2a8a152c0ab053e0c7c18a8a2508060d8c16f82a5170a1e6c5e242a5816e02ac14f848506420c7c001829d014a014c152891501560a7c05b84850006017c18f8315144a100c506845715de2be457483df14312836055829f090a000c18f83150806283416f82dd14862914523837317a23ef45a442a581560a7c18f8315144a100c1b183210832008c1288a1b04de294c14e8a6b08320b7c16e886710c221ac42e837305420a9457c8bc70076416a535cb4b17a62f7c57d848121ce3dea529c0ab053e12140018e73170a2f7c5e2827f0b923d6a50dc05305c202ac14f8321062a0b7450d4a2580a602ac14f8321062a0b8416e826b143709340ff436386c6063464949f3824e27ca4fec45513f927e622a8ee886c72f2c0558b8d053e0c7c18a840306460b741ef842b1926294c50b850306c629ac0a889f901d22dc250cc283148d285e16f82dd142b294c52e837914e9284e57e8227173d28461418a1e8997132c5d34a0f944a07bc5294a0d85062d5a500c24d0409132e02a826f10250d8e2658aca82af156c10340f586c63e4a055cbbf01ea2e34055815693f7150c53d4937814a24da0abc15716ad27de052841700aa24520abc31f064606c40ab816b032a02bc389871f1e6a27dc4fd809f085621045e949fb82ae05ac05789f709020654389871f0182017c79a831f064606c405489fb009e27ec026804b089e180c2f98563141a) (q (ReplayFast.packedGroup 6 0x9fc1b1849116ad0d8e04383a306c62bf472f805f1d8112460d4899c88cf021c22ec2dd05c6014479f43f585c20b7402b820487e70b8416e805304de07fa05cc1830171076e0bf8c0f03b6059459743ab977e2d5c24080612101059605b816516e22e9c0ab8bca87472bf41b1905d16990b4625887ec83b70e8c0ed8041015a44940d3871b0e261be471f838505a10e8e0208b4f08ae0bcc5ab8faf010d0dbe7e480e907e50cee05382e105c61064841417f981e12140bf803306762d5c1b782a9090244941d18f2b0faa2eca1d1c5cb0faa3cac11b8bf486df094c597433b9dbe021a0bfcc0f02fe0cec1908315048e2d5c043806f1c150cee16f8b57226e219c42c826d05a70d845e542d1978e05cc2f3417f84a6021c16e82e305a204fc07d817f177e2cbc0208bcb05062042168c095181e094c1688b2f05a60c8418a82470676010417985c3015a1c6c37c8ba7177e0a0c67e85cb0ae2283a19dc087090a113c758820a85a7021c13682a485a3094c7958b2f16e20b445e58fa50e261c7c5ca8bea85a30a0c5df42a99e56082a129c8ab010d094685e800282230b7c16e83f504be0e8a062c2df05ba09941284095981e0314088809504a639545a782d100722cbc05681dd1c8e09fc2bb85d31e2e180c190836e84a70b440f48b4f00c212041908315048a0aa4129895b0e261c7c8288bbe84a70c8405d831f053a2c6c141825285530c8405d831505a207a4122831f053a2d3c5df806109020b7c16e8283044e41445598abb15721c9c138890917960dcc15442d1974e0706190831510260cec131824c812b044406281c101760c8418f8ba712021e2c19d829d177e0254141885b11490706062808705a62cbc0e081dd0aee174c16883ab17950b461fa826705a238e42cf43ab807e180c19082df02ae0d844088b7110c609fc569836f8ade16ea169d0f11d022f2c0ab8b7083832efc190831503d2091c08880c5101e1c4c38f8e4f08ba2faa088c11116ae031420b82e105c6029c0e5803100be01ec60782d3169e1e6c7608221067607041b1ca131765070622a8035015a1c5c1d781c086770b8416e855704090b4e16984cb05a60b840e58321062a0b7458c855714010b4e0e5841705c20b8c053803100f6017c04382dd05a62b945928b1b08aa00e41138413011a1c246998ffb16250b4e18a832103d2091404382df21e23a0419d8363044e0b4c5118361178d0b4e209845505a50d8e4fa8aea86772ebc0ab8b6285a700e416f8a23011a1c241b08d3316c904460628b57181e105c17082e3014e00c403d8603064215bc5ac40c5818a04445ab4253844e287a128c3f507450446062811104a2303c02d804f04a609fc1418bbf06420c54125808704ce0fd42e982c884a71204027803306420c7c18a832305be0b4c14e8a45015a20841298e4712f50b4e027832100b60c5412580870ba6099c45f411184a2044402d8ba6822303145ab8033015a1c6c3ce875906c6016402d8055010e06cc16982dd181e2dc45e582e902f60dbc0ee875703e215dc2e985370b3a19b41c4811117d6116c81f411189021c4c38f89b10e2a1f1c3da871700c2104c22a87f121e61bc480990170c6e0444365833a86df09cc51840c5818a0d8e0278b4e854b0b7c16e868d030e0eaa062c0c504a30154597415785be0b7446340c580b600cc0568717075e02ac0ab80c503832fac5df8ba7044e119a062c45b0189055e22780c580b602ac01980ad0e361d6425f8429177e24dc5d340ab8026301a043c48506420c7c18a832301560a7c04381c1014e000c0628b9317be105c0e58b0b02ae245402d8059175a09142ee8151044e27ca0abc087018a0704055829f090a000c5ef81cb16162e4c1b1805f00f62fc422a8f5509b22dda062c0ab053e021c24281c10006172415280c503962e7489b841917a6055c38a87c71449055e0e080c501560a7c04384850006072c5c28fa106c503160558363053e021c24281c100060b7417180c50f8e1c540578f5112b602b40b38aeb15f600cc2638102818b02ac15283630b9207040ab84911f8e1234062825115fa26343368e94818b11cc053841900f61e1448a827f006602b44aa871b11d624242c49087055a0aac30980c512be0b7c16e8a6514b22a4c1b982ed0f4e0d7e1b78786818b0b7c16e85af0b6e299452c8a9706e603120abc15701560a7c2e480870382029c227835f083201ec3c28449122a16bc51e8ff300b609da1afcbeb0156172451281c0854b02ac2e483630382029c407871b0e2a23ac3e382a506be1e1412885ef089e161c2b88ec88bdf0a940e0815701560a7c1af8785062a07a4190824506c6203c38a87c70b92021c7e38a13074f09dc50e425181560a7c04384850382000c1288fc717a50d7e055829f010e12140e0800303962f62152c363101e0d7c38d41cb814e2b220e0cb5701560a0c05580871422055c055829f010e0c8418f829d145e09e452581cb054a1a8c524837101560a7c51782df148a0b7452183150382291c1cb831b149a293c31887c1077107062f787790e3e1dec38a8157038206f40578fd316210a960e585ef0ef61c54055829f06420c7c14e83150816291c1d382a48bdf1de438f877b0e2a055c58b88f1167d0e9e0ab80ab07ca07040578b36854b021c05583a707ca2e4c1528b3e874f) (ReplayFast.packedGroup 6 0x36121d5c1a902ce142c0b98dc30d1a37642538dc91d1205bc6a841a986d636e40d4909f1ba506a61d58cc5014a0dac6dc81a91bb23c8400d8e6683530eac66281a90b8617146ed80a517562e9c0e4c92b0d32134c6f7878283530eac66280a506d636e40d48ddb0bae22047cd847d1b8619a41b08a64835306a46e68581075633141b58db91f36370c33883f30f961f143e687bd0e3e1d4424d8d8507c6147436681c90d22064428b449b86d636e47cd8f590e3a177c68943f3890a028c1f98c67115636120d4c48507563314052836b1b7206a420c8f9b08fa370c2b886710b1623ac3e5848d07e6113c6c2896500263dfa1d5c49b1bb2129c6e483ab099739fc0098f168757126c6ec84a71b920eac2658dd28757373424d8dd9094e37241d580af06d636e40d487130e2a1ed43e3848d0b8a376c4958ecd099e344c21d850980be301a1d5c4550755132e1b58db90953119486644a786d636e40a6844f219a374c3a28ac71f51126e1b58db90aee174c24d85a104ce370c1b084a710c642647fe44a786d636e42bb85d3093616745d58ba7094e399c76485fb13c1129e1b58db90aee174c2d082671b860d842f6836d094d126e1d6836b1b72099c6e1849b06c23a3c253c8671ccd126e85783f586c2218a1d6c85710b2399a1b5c3f51b0a126c14f81a917562e9c1b5818520de22ac807850b1a26319c33683ad050601846ec827501861a143908ddb11ba356a1b5c3f51b0a126c14f8cc5094e370c139885908fa399c2b8857f1bb212a46ed892d06d62432254cdc30d4619c42e38a3f124a28f4020803d112237246048d50894f0fd46c2849b053e2eac5d381870a16141c34686850cfa1a2c6ec82771bb627842e38a3d08fa23642be8f27094e144a24dc29f014a215c13b8473a12a09ca1fac29f07ea113c24d8dc90952344c26588c50932376c1f2850f08e61422287c5d11bb2170c2d48517032236d2284c8c503662eac5d3847d203e106c20e886b1b9a10243ea8233228e3312265c4a91a260fd422781a91ba6132c6ec85c909b3439c24644cb9ba612a4689849b1b920fd42278bab174e15dc2658419005237344f28d5110ee3b34022851d0f52108c0b28dda899711cc23e44a9893637241fa844f053e2eac5d380a7019612a40018e670046006c89780c9229e04f44ee8847013221dc1a781c310d512a624d8dc907ea113c0d9829f118a12646ed85c30ba20f946ec84a9198a202428984e109ce4524204880c89530104056871b0a3e23ac6a5449b88e60fd423284171cce37645d58ba71ba617241f987c711ba124674c866d1ce911ce0d9829f014e344c141819510b6228442743f583522eac5d3849507ea15dc2488dc911fe3b242398d51014e331401e850f1a26065438982831e9512466e984911f5621b2248ce671e0212421fac4951ba60a7c0d48bab174e37642e483f30f8e1c541fa8cc508e6372400190e71a2512463a2886e88e70294884846791723b221fac0ad11f201046a888ff1b910fce6e981a9091e123428e8ddb125613546e6874508aa37241d5c42b18cd0e8e3418fe083530e8c0d48d13090212546e943a38352344c2418dcd0902117c6e941a9835201ec1d183ab180e000c73f8dc8875740e40d4cdcd08fe374c1d585d91b7217546ed81a91b0a0f942e183a31bb211cc48881911132319c3a48d51137633144c68035093619b42848dc283530eac0d489108757373423f84991ba50e8e4228dcd08fe374c178c5d10931086e10d85330add045e0ca8f3481d30cdc07482f0822b045408b80c886df1a9453a436385262a32169c5790a6904663408fe081bb12a408c80dc8553021c5ea417f8eee43ca088c0e10222021c028815580422f62088c11100b60c8418f8315064625ec22a8f1717d5044622787dd010d0386070817f0222055402885c5182d055602884811fa2054e12287c68223021c028802105ba0b8c5a5857516be2d042e28111169219c40a9817b1ff62cea0a9c0511d32202c3b98913000a0d847c94111810e061c0884007890209143908575015a02bc0028001000e03040a9815519463e4a122c715015a001c7af417f810e01440108bd900a2021c16e82e31ff63fa45b88bcb02f63d4438d87130df238fc550892c81c30144043803f01c21714056871b0df2305c2ba81dd04b63fa416940e1807e0bcc5ab40958302050c0704051812a01445ec416380963992028cc0f00a205fc5e582a9012a303c028824502c6010424282df013e0d844088a5f04fe419a154c095181e01441228163054b42f404f4245890a0aa47f9417f82fe021a0edc2630ac105fe13382a482c72cbc7b2808680a3303c04a817f00a2058c1908315049a0fcc597416382fe0c8418f8315064625ec6078163177e172c22b8237182d05962568f5280a32d3c0b280870286014459780870286115c16e8fc9095a3b120b2cb4f0076115c18a8321048a12145b88bbf174e076c2368bbf174e089c0b2805d165e0cec39a806116ad076e11382dd157a0ba455b836f179609c4597417d8d1a364a028c2dd05c601440be416382fe303c04a86030be6076c1b1856106c614dc190831f062a0c8c02b8ff312f609341d583f306762cbc0b18bea86c70c8418a8363049a0fd21b1cba7008e119c7f98087165e44940d382f3015a11cc38d86f919fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec48a8beb0f36017c23f8735224a08842e28297172e07dc16740e197f62efc0ab811101c2113c02885810c0617cc190831f062a0c8c4bd855d08aa2fac7bf80130859055e1d38157165611941d38157219a2caa0abc157038f016424c41578ee201543a88157217a39dc58085cd1e4209945d087491c0a077401c83611f261db4696896d0b222daa0abc15713ee0c841918081038e2e8473b82651c0a2d4c3a8831f06460b7c16e81b1032a0d84558859105d22daa0abc0591cee098413290d3174238142c8815716d50e9e0438771165d0e960ee87c3136e1bc4390876d018205647c942e180c22842129c035015a1cf42a4416388ae41720aac2dd05c6058a02cc2e1181e094c2ec83a5062a17cc12985d702aa016430185ff064203142e6868f0496157416e8c17179606a43388a2d14b607bc548425382aa01642e18321062a09341298bbf17f6021c1d3845980a625921d3cb050c0617cc509855d035228ac01c854320b62f646b18bea84a70e9c02c85d5062a0c840aa824d0c0617cc5df8beb04a641dc509855d035228ac2a18bd908b21dd2129c5ff0be6094a1d3c5d502aa01645df83a716091f9e72d81a8874f17fc2f983a720ee094a1d3c6030be615740d48e5b21a22f621d2c08717f5094e347829f062a0c7c2028c1713ca2f2a0aac05904a622645fd405980b22d5c1d38155165e2fec1418051090215d41d580050002095c71e8ff482ab2efc0aa83a7074a016459787e717f63fcc07047e78c0617cc5fd80e102221574227903e82ab0e9c1d28bbf165e0e9c3a487e717f6055404347e7874e01640278bfb0c0617cc0708111089e157421643a7913217542e880590b86303c5ab8b4f00c22cbc4ad871b0e2623ac2ba8e3f0e3e162c3368c170ce22f2c285818703162e3477d8b7080b301641d385d9177d0e9e02c8bfb177e3d6404343a58b02174c0288bb880b30164170c5810ba20aa60288bfa83971dac67e4059853e170c60782e1000601640e58edf0551016618a8321053e093400182df05ba2c145978bfb17b200d44ad85750e2a24943e3866d1ef62fac19d805b00b2284c13b81a916e21f9c55a82e907aa0e945e542e1853e0c8418a82e112be24dc126917f074d24de4af82e10be60c542ea87a3053e029c2e1806f12fe24542d88859111a221413b917f182e2cbc5ec82210d6224da4afc01b0026029c4af8e7285c30c5414f832103960934170805b074d0b860e58c0f05c215d450b42e1862a0c8414f824d05c20b7410283a794260e9a50bc1cb0b8614dc5828f03165d284e3c28b4e94231c7c7fa4a0f89020eaa500c035034d27d61418b5293d7296c1b98a6693cb0f8450b44e580c2120405684e511523b024dbc76b03ba295c799415b82b63e4a4d8c4570bf526ae35d864c9193010446442bd87860af42054935878a0f0c49a49938a8637d22fdc4810bf526360018de89307133466a497782ea359a26ec32b09b925be23c85a2926f01043f3c99301591856035845114350efe1df86148a471f9c29145258fce149249ac06f019d0ee635783b8906b381463884551bf10ee632288350771113603f844c923742f464f82a51a4d06b610681ac922f260c70243d987b205cc0b58d9891e31ddc478891b1c1d243604f8d2691e31ddc63d48c78b42156a45cc053016922a638b83af0e261c7c75c407580ea052c562482f829601d42318fb0836b00d40da46ff8afe11f2356c09f19a118d601d8ed912b5041603584830209045603780cb013602748a78115211d112e7028dfb1bfe090c66843bd8d5a0ef432388350c690fb62ba9054848711440a6423b814e399a0ebc4d51efe210428981a580fa1bfa08ec14b1966090c11d811d03560694885844b105d0476659814b0a36075c4ea83ed01360474417408980720222452c73f0ed60fea1c3c935070d17b62f68e8c914315d40ee858d122e096a1e4d1951b610506023814087833a2c1e483c0912307bc0d4486d86c238223adce811b6507ce0f9875b1ca51fc687d87f11dd51ca679a872909ad216e0d281ab22f5213e2bb8ec8812b06040a180950eae3a4c0e88393068e0f1420248458e2a3d422f7c0670bdd20b66fe8ec890271eac4d64811821a395a404c14b03a11fc63e78712827b1304282407381420274039813c817f38b405f8e188a1f085c28747cd8826019c22a88a88f831c2404647978072089c72c4785844e06a23c1c5430351070602d81c08ef7172480547779dee44f20f2c54f03c903160c180c481d318740744773835625da3abc181196d1d460438b888e9301446004705890626da319c6330e090b5e29f903c84130b5c104471d82ee4192366c18f0a0d1a2e24080611bbe406a341c06b0d3204162de85b904fe159c082467d88a21f52339c04108a2069a318c0b704a1180601c8227011907960f282d38ad60b4a2fdc48d12de3bb2272c03509c90fbe60380cb07dd17be23f84551ecd179e300855c87a30f4414e45df8aa212da2eec03514f116de22890408b0f005c68345799c2e379c2e38e188a67227480b4203a306080a287c3cf22150fae15c834f06190aee15d83ea894f119424a449b9d26060404a90b7196d0ff625f8f5287e70a5c63b43ab85062b721b5c909055906a61b58db90352059c1d58cc507fa3e6c6a881711b850eae0d483ab02d6) (ReplayFast.packedGroup 6 0x9742048df71c1228343f840bf817e37dc0c48881082e0b0470c808f0276027c674413b8036008c20c844f027502fe12e80bf1b6504ee04e813a8313220401182b68193023c67440bf9c12097414f8802811f0324714825d0312023c0dc801b1cde02d4790908c811f062405f866704ba103c20c826b04d209bc1388df71c120f7c6d48c5f057e3624033803b08a6089c17481dd03e21d4c3ac86ed0e1e1ec404780e3084509ae00d8e6e8373006c7378189017e09a41378df70492236c3c28c8e831309ac0c4825d003639bc0dc80b484d7062400d8e6f10d60b0c24c41b9a11a21aa0c4c189037241dc70441b98b9a37dc12e83df1b65062605f8667003610640dc8e6f04ca382409d8188837310646fb8c8f1c461f9c71640bf8036415c0dc8e0921e209ac20b840d017e21ea0dcc25d1b663b9c12e9057037242345068df6857f1d6c6a441b9a0ae199c00d85cd1e4206e41608497089e06220dcc023003611ac04e41899c5a053c0d440c98f8637dc2e687c31bee032412e801b1cde099470481b903120e0443541b984ba1f0c6fb87f1003639bc1328e09016a00bc011802d10a20afc43381b910d6424c0dd884706a20f1c28b41b983720dcc41142bf8f8637dc3f882bf103e21aa411c84701e6218215fc01b1cde099416182bf0781207e428802f0036008c01681bd212506261b3886706ea0dcc4448861062e42d2064c01b004603247398e6f016a173415a898504ca21ac4338e0906ea0dcc44488610c5606240f647c384ba1f0c6d94803881228323e1c7c3053e12142f0825d053e200c00d90f08f8722042e48e2d0f861fc612e8db28f87097414f80870fe21f0c401c409141a38223f8c4791f851f3622887f11e3919ee0ee82270f9915ee20b84190f5d09762bd84170832097433d87af91e244ba33dc8ab19d1097620b8e190af6105c20c825d010604e4897425d8af610647148c8f1c4611fc228867b0b8609743f287c68cf7107420c801b0046382c10c8e23008211e42dd827f0cf63b5c69c467b8046365a2bdc6670cf61254227857b0046106443887e50e421edc71186f308c2365c69c46ff8f0624fa2bdc57b0cf7006c4b28ce88af712b420b8e19005a006c07e857b1c1205cc44c8419008202c438b87ad027641022bdc1870a1619ec44c841d083610642bd823317ee2c3c2298fc88af7061c285867b11322c345bd816f0af519ee20e841708362f845f182328ccf105c70c457b883204e487d400d801a002c71f871f13c912d605386fe884f17243c2905a86bb17c441140ef96662cbc29b85570a9e284450b80ef209a403425a850481df03bc33d8a1e81df19ec2bd826d195e0d7433390970b86286c65d88330a0a200c0b480d519aa011467084270f521ebc3d68e3f0e621f2440f815d01de11c488b4a1b830e19e42854a178a9e15546688a11195e155c29b80d502e20d8450b85fd0cf2286c3d48e3f02ba064428b8ea71445286e66a8a1b195d288e50b8679143f15ec3354a1b808a20cc2134a179666153c2aa8b2f209a2cbc59989e10da200947334a138b9633a2508cb2f16661e9626181470f4a14124f2c1952139248612b88b10b71247e368904c921b05ec6b346d186b23bd230bc90d1a3114c62b785310d4216f21c0c31721490bb61aa82ec866f198430f86d10d1d0c6e1a782c506350c1649086bd123d039619b80e50c2e0e0418249b78dba1572074c10d01d10f2e1e58368930b0e341b3473b869e0afc20241cf839e2612399c34f057e100a323cfe3015d178e1a286af021a42e4399873b1d2e209c26885e30c8d263e311855c819f3c34067412f98ca04ba4bdc81d1f010eae18b914084af16e410e85bc8437086c2b7841d0061000614183ab0aea001400082571c7a41424afc2831bcd24de2bb8fc313c208ea0ebd03103ad0bb610b82ec910f02b44438fb8922b142c28384b5046512ee25d9142888b190431f84449127174c78442ef81d60bba3ebc347069e08123e1c47904e21684344c67b0d12278226cc5c9090213623cdc45700763d02180c62b06011db6331898e81e703cc1a54751841a0a84116469387661a4a1edc7ad0f921ecc38887a90e3e0f6a39ec4ad1f090ade15b8e728e6b010c06a83a48bbf115475544bd80c2120401d845721950bde2288ecd0f51036606c805703160bdc25e810288931dd42ef910880ff01fc2b684488c4b1fb487946038a0639d22c8c57722090b2e298856e80ef39cc03b82cb226a03b21dac2d5076a394409a41138c1e044c3eb86468abb0d4c3d142ed879e45ca09ac61706fa0bb2074c0e9112604d21c9c6d30726101222ec62521450c0e312834d06050fb61c986dd08090e9e30c80e90723152c3f7878686d30e441b443799cee4614649433b880230aa0fbc0e1018a2f620edc1db0b39055e2299036818b03140e382a8818b016424c8bfb177e021c0108b2f177e021c22e80c50b9a0b7c0ab8b9b16c20d840b88185140d055e5df8087018a2f2c07081111fe6053e0ee85430aea39a40a08e610f620de41f64111829e04445df88ab165e055c01082a882af03845ec414f810e2fec088cbbf08d64332070c42b01c2119402c849281c32efc0ab8321063e0c5419180e117f601444bd81110352203c38d86f9029e4444043411182ae00d40438051014e105c02c832100b6)) (q (ReplayFast.packedGroup 6 0x14ac46f81ef054206b2295c5b11232016431e866113c2182420e8419043226e410a852a8be70f846f3452b883a106410c89b90666192c40d87f50f3d0cde19b89c90d62270219bc6c90d6e27b2117c8df0d92238a10ec52f03b6023c10e861f045e14ac19b889511be1adc473454b8a5e023c32a88e10d96237a295c63b083a106c138c5f3046508be10e861f109a110c29b852f03b6023c20b822f0bfe2e7434783a1106108be30f863b083a105c20d823313c20cdc332827103de36fc1b9894f0d6e257210ec4430a6e08bc286821c881f13b4282422f8c22023c0ed84171c2e19c4221852f109a21843098417081e10640f78dc51b7e04d40c3818b031a1e1c6c08d4d0f1232fc3f7876307ca0354058854b045e1c4c29590148c2314bc04786c30a1a237a275c2c110b1110e29781db011e184420e841708863c944da86c9139d110e20e841b0c7613ac4da86cb0d6e273422189d28c2321ec0ed84eb110a15e604785638a5e157635e88888a5f09ac435450d8e722252186c023061913ae20e84170a190e060ed841d082e0e041d3c6210ab50e060f4802f00360cc4102841d082e106444a82190c46276c1d384f309d60e044c843a793a214a44d0893d074e22b2286c6210ac5110e02c8233066d0f5623c83958786110a15bc2c3081109ae047826b056e0e5442c83970a150e561ca83991206241c35d88f6856f0d4c297826b10b20e542ae86230a1909ae13582b70586216215bc1db056e0e3613c8858856f102400d896484d7023c0ed8417110208d484f81db082e15e444042359c2e1714708421d91ca2744448893c83b7105c5ec8bdd04d6087411081db011e08d42e8861108121a2435c82b6846b09ac10e822103b6105c00d8023083208d41c68408846b08d404784171c22172c13586bf07862f645ee821d0442076c3448889110216c444686a5110a0d4c1ea840a8d7f076c20b80231ce61f0c42e461185e20f5620b801b004610641c6ce0b0f5d09ae135886a846b076c20b8de6845f08d4183822e84d7076c20b826b1bcd0aee30889f10d6e2712135c08f043a0a841c683d504d60aec3ad85b104b916de2a389e90d92271215dc26b082e023c1f08dfb043a0a841c683310d7216dc36182ba8d7311e420e84170b4216741368560857716c448c426b811e0f8420b8dfb043a0a9c1c6826b05760af419885b70c231b0c35589c88b6f241c49e859704da22444e8438d83b6023c20b8bdd17b2379c34483e11bf50aee35882bb12150af64f686ab13d10aee35e86b113e216644f342af855e37741f28d94855f0f841f18d8a843b023c157821d057a0e341ea8353069e0aec35c88e4871b023c12e876111c2236c36088e4857b105c5ec8bdd0b6d0aee470834f12e908760ed84171bce2f645ee808f0576087434485991bf60f84479421d857608744b782bd0637441c35f42bd811e22242a388f2843b0aec157821d0b02023c2cb82bd06ae0d241c687e713d2274449e86110a520c6a3f3c2af05760af41ab808f0a8e25e4333c6bb12d5151e35e86c313810c6e2a387bf12f50c362d88e72857b023c46d88e50d86237a15dc2af069e2152157c21d03b6105c6f38bd917ba023c15786891bf60f8415d859911aa0c6c47942bb811e076c20b8de717b22f743448dfb07c214bc15d897512f21b144b542bb83b611e418685ba855f023c1578667056d0abe10e841717b22f740ed85c310aa174470882bb057a0abc10b824d1dba1f9a157c3d5082e1064707847f1bce1fc4693806b12be41447a782ae8577174415d85b1082e076c6f384191c1e384423f85c30fe2349c035895f20f91fc60118e728577105c42a85d11c22170c10e81db1bce2f645ee808f20ea0aec10b824d0fce0a046ce83e510d51f9e13f84170832383c23f8de71a4e01ac83e47c392be349a35cc6b911c5087620e8419043215bc10e88d7082e076c011895f1ce6349a3d1c3191cf51d861ab866687d718f433089e0826b0ccc09a431b87d61e4483a42bd88f20c6c1a782bd0b811d6e182890e8ea7125c47246bf883a105c017801b0ec2158631085608d6b13cc04c41db811e11e420b85d31f86076c5ec85b7056d076e23c85d31f86107420b8419066217cc333831906ae19442b789e10d6a16e433081da8d6b107420b841b221e1584768466788f214bc3d186210b3917ce18a85f30f4516de23c841d00523aea1c6c38d13b5125e46d86bd11c50e364eb86bd12e10e064d784351c1d0afe01a845512b61c54382425d84ba278c4ef86bd12e90ade15b89c1138a1ae44de42b7856e278c36289e8856f1afc35d89de84e324c435b894084d709ac35a86c113e109ae4f386ab13c5097612e897d0d7225e212ec6c70d8227a20f8c6c71381023e0478858837301041418ed68313120c000413b822e0654064c8a50e4102fe1b08160811f023c674813b0986199c7fb87170f5a04ec2569041089e03242db87f102d634b402080bf005e006c011802d109a0e544359093092a070c86c8d7682771fc40b580bf109a0e8428240c9817e107420d841917ea2fdc119850b019202fc20e841b08322fd45fb823308f20e343358358819302fc20e841917ea2fdc016892e817f03240c480bf0b86105c70c81b9052e0acc09d809e8373105c70c8479083a008c20c8e730b76027c10c813a8313) (ReplayFast.packedGroup 6 0x40c1f5412d911a1abc43b409b90aa026c1ea812d069e025c23c841d00461064369840b1b2e0c3c0de412d88f2107420c82c5057206f2081c0970c56189c20e841904321e442d8837107320e5c47e88ed11d222d447d8339042a0b541af879e813b0c7c2014097812e006c011809d025a222408185d50af504b604b801b00460c3404ec09912b2027204dc479003600a4011802d0832095c10d85b8812f025c444809b025a21640fd81c2825b04d4096821705663b8209ac09b1112025c09a8205038504d604b88890dd6040a04dc1351112040c04b809b06ae1baa04dc12d042e0acc04d8246826b04b410b82b31dc2026e04d81fb10b1026e4448271035a07a4435887b10fa184c71887f30e0604d404d427183d2222404b887b035a184c0818479005e006c011802d0b7221f436b8e31110a424c3f687bf060e20744d541c390f6161444041bd843216ea096c09708f206b42dd4097812e222204dc86103f2216204bc1030baa026c09680970d22040c20786e48137025c20e84190432016434884790036008c43e886f0af6026c0de899505da17020dec4190c8221cc21a8bee825b025c32b869102061a8c02c802f0036008c016834f0dc22214849860b0c8a206c41b82711f16214442e850f0a25025e08182b50586025c446812d10d606cc017801b004600b484981bd0e022142096c02f0036008c01681c2812f2234081841708321b542d882c708da025c041802f0036008c016888510d6424c42e8847067e1a4c4d5837106fa209442c886118ca07e41a482fd01be04b2163c5b102061b5400d80230af6026c442886b10ba1a4c1b8837f06fa2164426886103f203ca161c0231ce616c444641c390d6424c0e18846856b1b64446420588f2107420b82050c4207ec46342b3856a106420e821909d60b0c1598858858711e42dd42b59112040c15a888505860b1c2bd42c38036008c16142b591120ad408186430bae1baa15ac10306360ad4442431b8036008c37084990af60b0e35a809c856b215414f860b10b20b0c15a885d041a229c041830d893215ea102c41d082e15820e0c1c104090c162298f6c801b05ac00642ef8076409216ac61d05dd0b061e38392857b0d341f642bb8bae0cea157d0bd18e909f6020842484e31aa41df41c192020702135c61f136d040e336810284bb00d4382422f845618ca10ec4830d05081e2088f56840b016c262420188fe1d0a0f8c03721ed076e01c896c83ab240460141ad883a106410c4103811e040c017801b004600b444286bb2125040e081898f0a09040e4358889011e040c15d85b103a9040e08181db011e1b0c075841d08320aec48c85110766269c31c81ad220e0cc444a8219136a24c431189b905aa0ccc4cc82150842262427988a3021a40ca0d6c08f035a07520edc103011e1b0c0ea8919119e076c0d6c1f1136a06b418d41f18a6e237c017801b06620814448893083b70ecc04786c301d6107420c91070662225410c89b51262188c4dc82d50666266431b82150842262427988a3067a042c72841ad8b2e0e02072c10d01c9040e2a3808e81d703ac0d681670a1503ae075863b083a106c1388103035a059c20b801b016a076c0b781711999076e6ae81731951040e0ed80eb035a059c00d802d2176040a0edc33101d5075613e89e30d962712075c88501d607c4075855d011d03ae135808f12f203ac333897c81d709ac4bc81d503b6023c10083eb0c5603aa0eac08f04d60cdc0ea40eb835a059c00d802d0abe03aa101c63d0cc201644f040eb84d607c4493808f03b609ac0d6820101d62604357896a8403105c02c8bdf12ea171c0fb40eb8cc218f420e8417083608cc4f0862912c603ac6ae83770e5e25120f8c08f083a1b2436381f1066e26f431e866100b20d620f8c1ad02ce141a0d6c1f1040206b40f4852f04d6076c047841d082e080c2ad862704ba081c49c89e9057a0ccc09a85b10f0e0c143b187510ea607ec481420783b6105c0478203083a156c3138562840707c410081ad0a5e2134047802f0036081410382030b6e1b1c3648417074226f416085f31bf5080e0f881ad005e006c1038205040214bc42681db011e105c10185030742270411782c1055e3e1413c4203883a10640d6801b03e200bc10282190402275c4e785291272186c0f4852f13d20e4409a41f1835a21340ed808f082e00bc00d8e1703e20874338830d040637ea186c41d082e440210ec20103b6213410e852e83e3076c0478201109a14bc0f881ad03f2241c35e8902840306b40ed802f00360c341008381883a105c1d3430d811e0e0429782210a960c321c0c6db0a190c360d6838104fb1b0c36089bc835b21340d6827d2142062c181427d835a14bc42681db011e221435e821d911207c6047839f0c5622bc19b41ad8a5e213413581db011e105c221821d035a097470b852b13d224e415e867112060c340f88dbf03de09f43a941f1882e10640c3818b031a1e240f8849703de37146c08cbf1de63442295c1ad0af107c61608276835b0874297808f035a08bc0f889bc845f1b2c36489de835b023c297821d109a0cdc31e844303b6107420b841b00b208cc0d686c9127214ac0f7822f120609f6160827d030a0aba295c337082e36fc1b9872f12ad06b602c808f066e18f433089e10c1216c449889c11232))) (q (q (ReplayFast.packedGroup 6 0x367c1028d9081e703cc52a4269814a09a462e8aed15e62bc404382890b8617140e48c5e84d311441348e351ed20bdc29b916d187d0a26228857500d611fc20982551ef21f1c3e2828911ba3ccc3da85890b16197480b85390a7e1e7c33784a281e707b485080f3098213f2102c2050c290bb617b90e885bf14dc72942db9b2a1e8470342d981ea342a16ac4511b390b1e2bb85cf043903d60e082c7217a316460384130026017c7908c5d13763e6c2e68c3f18aa31441b080d503ba010c07a42c7857a0b1a11dc01b04750b1e242828b12e625fc0c8827f13763b9c0b3818d0406000c6cf8d951a7e15d41b080d5132d0af6215828b8382316a125c01b014e10b421b85510c0612ea0e8d15703e907066d2806708fe11540e881c100720a2c1258cbb101e4494760871b0e261c5c2e185c5044608a437c87b5075e36cc7c8808b021a0b1c685869905790b1e5c58b8f053e02ec10b424b9b4a07041458b8b171e11fc22a824b1a16070c2e282c51b65092e6d281c105162e440f481d108aa020c0438485052e032c2ba82d51cee09946cc82c71b66175c1f782cf04960d5c8c842d58b0207a4206846d13f63672163c5c50ce239f405142c580ce24b4162892a85870b0c68142c58322133c060889d1f210b0e0a78d04858318fc75642bf84ca401a145cdb1051607446d28455057e32ec2bb85d31a16256c3c98712857f0a2c0e88da519762d642b380de851736c4101c01b014a399a0e0c1d11b4a0a2c0e0829f08fe11540438cbb171e2e445c58035224a0afc2e185c51a1636cc05381c8838306a410181d10582170c5c881c11b610b061458da508aa280465d42bd80ce1c7c3da8ff50b0643ca101cd9d0516074410182b999762b1c6d842038516080c0e8829f1b4a160413581a904c6170c101829f08aa021c71988930a6e155433c8425126e0f6c30b8c94856f11ec0e442b588fe115420980a302fe39244c5905b0f8e1f143e487a71e661ed41d787fd093e3e4417787df021a1342067c9dd019d0a2e14581d08567254c0e442618b8a36242e18b83014a021c0e4407784c20a5c03b428b8b9a06a2135c47f08aa39244c5825502fe416c29486190f92083c1d7875f06820bba0e8cd8f03a208146d290d51b4a0a2c1358cba85171154500426b835241dc6d2845508fe028c3e287b51f221f1c3b588dd02fe18dc0e88413171636c46cc85751d32394c79986130cde14a48b341d19b1e09ac6d281d1044e00e482d85cb07fa36ca135c1d11b4a044c38487ab0eaa089c01c845520b6170c2e5826b1b4215dc45b8e9084d7108c2568f531b6507466c78da503a209ac138c9d9035109ae22a8203197636742bb81a70c6a170c2e582478a6e3a446d9421b9c923cc44c5421783ba15d4184913a840b17246d84203806a00ec65a41fb844a18920e8c0b70351070e0308481007241742fd848d1ef2088c11487c70f8a23743b5871f0182042c1dd86f503ba15d47c9858b0b12196c309853b0fc6105437784a51e65056e03084810f8a1f2438f83af018603047e08eed05160a24085889e826b0b6416d86ec826315d40ee8e690f621ea437c878f02b61bb2096c6ab0d622a62089c4550f2d040e738811681ef0e6c22e40eb87f21baa06fd0f3013b12e44ad409b806a1924605409788aa309a047c47f005f3b347f2402d88fe135c7ae843c805300ec4d8402380823b5a00dc02910d6025c017801b004600b4849809d011e1a0404d409d812e027436481c28137025c06f850310e2107420d808f0cfe19dc07588610666026c1b9886705be0f2c30388510c8218ec43981131109026e04b86770cfe1a1420b809a81bf025c20b884d0a0e18a406f808f0d0a19dc34080eb10c20dec04dc09b178a381c02c80c5093222042e48e0481d7025c33b867f0d0a107420d82dd0c0e0c7418080eb098618ec1d440eb919a04c206fc877013b00a443580970d961adc44082031119026e20e841b12a6181a014c0eb0136025c017801b004600b4438809d036604d401480f711760d1c160884701be223408182bd080a221435186df068a220484985e310e6138443784890a4a1932081c029026a026c43880f7013a040c1e281d0805304d404b810301d6006c05a8479083a00bc0148023005a424c09681fb064e0c7c75d838c825b00bc016801b00460274849886103661a8c291812c83f704d404b809b10e218a4075808f080a0c541a983eb110a1abc4464135826a025a04ec097013621c431480eb026a107420d84090cee06b43038315013906b618e8327080503ae04d809708f2107420d829f01d61b7c0fb88710c5219dc7e1860681d70a7c04b80eb018a06b431483eb111a21dc14f80eb018a025c0d6862907d6023c357888509c6144a0dec6df056d06b604d8870825b025c0478f290dba2212081c0970136140c438409b8136025c20e802f0036106c011802d0206023c096863d0cc20f1c84981bd110206b436286070387187c44241bd812e198431e841d083601642d6860710fa189c30f862b10f6221443087a70f763e020d6c0eb012e0c54062829f080a04d61cb8858825b22340818877011e025c357826b1109040e04d8097005e006c011802d0dbe1b4c36e8881111a424c44283430c1e0ef41dc885d10ce0f0c1c5409b90aa025c04d80590dbe1b6c0478885025a) (ReplayFast.packedGroup 6 0xe3414f8485070202dc19643818702080c69b43818866077c00881170e421dac39f80a5015200b483b81610512381a0efc47f03be06142e4848d0f8e23744688e9883bf1dc40c280a50702014c83b8ee512d2381c0ef8d291c9e38f41c941df874e06141c08ee500a625a406a81df1a6d0e061d380d511560a7c24283bb070225a4001803318fa19ec6e5438187760e9c06a88ab078e31f41c08d28878f01141e3867b071634521e3c1df18790eee1d381851156121421980b9053e11b40d482491412289c0b8822718e90e9e0c288ab13760eec0f480531dca25a462783a71ad10eee14f89bb090a0eec1e380031ad10f1e1dd89bb090a10cc05c88ab130e3584236836706790eee4dd8cf9115626ec7278723075e0eec626811307150ef603583c682ff00dc033857508fe104c7bd85c9077a1f1c3e287c902fe435c28084ff11ba1ed409a83af0c6e14a474c8f910116184c40843c7873e0f0e37b847520a90efe3179028877b17243e9848c877735340898c46877301ac23f841307490ece3fa8e970bd10ea62bb82f71d950e9e1c58cfa873f05c406a81dd06c21bc4568439b8e421edc23042d19376355a0efc04500d6104c72787210e461eac37787b91f9a10940ee81df05a219721c9c361107e0e462b88246871b10cc0794161832a0d840b68160871700ec25e8e4f208610943918619075e1ee40fd8fc0870f31b426c8c8c870342fc6e5437f986a000c634421b807605fc82d822704350dee20480a114d10dde0338037024e0c244fc435f986e27f4679434f9aba27f4638434d8bae1f6a15ac03b056901b62e482550f8a1ed43e3876b11ba11fc20985751e663a6472984ff0a02184c29c806c869315fc123432d8006385a184c72d21b1086e01d845508fe416c107821a835b06b43ec4069865a0c9c0d8851a805b0044079802d08fe0c242c081a9068611541a48c9f00d217141628ce8869300b466a8b33010e0c4605384bf0a0a3b244df857d1e2630242188017125e063a184c02d19ce335425f808d85123d4c28282ff19d100b620f8087005a1604046851d19d206a47eb840d061221e42e182b2811b160422884d70f8e1f143d587b521d2023464b87291f6a405a0d1c4cf0a29023626b87c9075e1f143da87c70f561214128800318460a7c046402d810e339c0d4802d0a3a33a434c892d0b9e24ac1598527062100b6242802d0346327c6168345814e0a24128434399aa10ac61641cb8396393a0d3c48d034e1f1a19bc73f0ed605820a0c5771d2104ee0b6813a81e703cc0a080870352160405282471376254c2b8857d0afe0d648a485050a0e19b40b38f132052359c6fd836103ba0ba41c3825a8283114404381a9014a091c4a985710afa15fc1ac85050cda05020edc51d150d03ce00880f31376080c6bc85db035103ce07981db066e0cee11d830c83b700440d489bb08aa019c19d82031af23ba47cd870903b6381a19dc06708aa06a4079847f040637d430087070f6a3e442678e1700aa12fc21885ed06734524282892b0e6d03ce00881a9082612144dd80f30672080c19d8d36867b0d8452f433b808e09446038b971f36313c02f81911c0e07740bb80d506c21d0219cc48504060c7e0018d3681e7114420f848501060ce4101831f180e3e6c0098d7908da381c05a82e901e50ce60528289090a000c18fc31f19f500b6228806b008e1ca426b802d03321f1c3e287ab0e3e1ed42118425172a405c29e8215842a1a541f3856883b71c2c0ed4337991a10ac70b431f88a2019c77487090e161eac82184ad2292076c70340a1814237dc1f18de086370294123430f926a1cca0d1c1a309ad0c3661d842b1a4d04f6343813c80d301a405141cb8506072c390430988fe11444a44307826a085a180c2970581066e31b8639087101a622a806b007211fc20987c50f921c7c3da8135075e2e54034819b21e63e447e08637042a08a43ca87ff0fc217a2046c45100ce00ec2f790f3011a121c21242db802e3d1a16cc7c50e3e045a0d1c03b00ce114423f87c70f8a1f243d587b5075e410c2128f9121ea3ba42a281a281430f7c3be401180223692027c469009e028216ac191125a36ca161c0ad057b3b3438940a1898e051421780a10b0e07f4080401b803612d2145c01b0ed90a2600d8e6684d3006c331426180362362123c01b08f900c600d803080230af400841a791ba029c248415388d21e2a008c1a70022054c1218d9c82a7069c00882471b160b542e4847f02a63f1a123c581090a000c339867d0b9234020e0c5c92249069e6ce8011038236c46c78577008211440d385cb0de6170c12342058b960f8453841d184e6167a0e0c451054a0a2a008c011197503d62ba81d0802303d40e08205002209842158c5884c3015479085cd137610ac23f8413186630fc6288c5d00d61cd2008c20501ea07046d28f9b0b9a26ec209847f04d23b9c7ce816700220b0c03582d908a20b6c0a78b7d1702098414442db9a7a1cd40d442d99a7e1cd46c042c39a0a33fc22882c28023104c6cf8d0d1c0e351c6c3845100d6077402282e901aa004473086ef0e621c843db846101e109a66198c5704d23152102c2050856081407a81c11866314c4e1820309b23172102cda50516081416c8ee7031a160416d83611e8a363a16dc2db1bc1081607a8d0b0406)) (q (ReplayFast.packedGroup 6 0x1b6036847f0866084414681a91bce349c01f85df101e029c63d871b00de242417380110512385c2e48887038214742278e19125a064417e8d6709860a64196ce9f1bf608847f342fd9c2e203c3898e3f0e3623ac01f8bdb17ae252c17a84750a0213fc49285890a7615041b090e085d7029c5ec82b285cf3b7c63d42d18b8a20f2146c21100da06a4215828d1a3231b405382d1051237d2168c06708aa2f0401f847f0826203c38d87130e2e037c76086f90f6a0ebc10782291f22022c0868306851b10ac23f85df061a029c146828919190a36407871b097e00fc0e0844f085214dc8ae426f84423b020c9c47f08aa00d40e0406d8352084403681931bcd01b610881a908fe10ac124806d032631b46fa8455058a0a24109c1071bed01b621581a9042211fc40787150f8e01b46368455091a0b143bd4211835200141a18cc919aa00e421384bf011a339a061c06b0e3e1ed40618f3504fe06442dd84410a29064e751880e8277001461640f3935a0042036c47f0001001603685cd015210cc00280a9086606140164005805a01b477380f3137612142198f9b000a11546308451106a09bc623406d890a10cc002806d0dfa03ce4e1800480db0014228844f014a01b44558087085604ec14480f282772f747cf40f3800a01b4455842b08a2385c2288d270b92021c0528247069215f4727872111ba3a6403486e280db001422884551511014e46e8e9880671c9c141836a800b00cc19680050066014c036834b20ee3784168816d00ce11fc20980d513f20ddc01b87090e0e04d4377870b0f6a07c47c890f305d618e424e82130a5a15a43fb87e30a0211da002c005065a00ca002c033036610cc002907701e500161c0806d1bc200cc02982fd02d2035409d81b3010e1604052847f090a0ce42ba8361000a25fc4b9827f0322265a002c1b3010e2d145a38b43000a0b342468df70b860722002c3610aea05a43e387c50ed62294855825b032e064c1088005051a0b9c38e433995ee0dfc5608338870300cc1a5c1b307190bf609d80530b0201b44dd8485188633c4001842b1aa504ee01981b300a601b40548433005a17340d98433015200b483b813b1bc109be0b882e9140a0d2c17e834703b100ce0298433002200cc7cd818500da07dc2c080a51f0a142c4a9828b0263175c0e44033806610cc008806d03ee02947c2906f048e0d245a380b98afa0d62019c0b908660044029858108fe00cc83b826e806702e401984330022061403681f700a60294098803701aa0ee45cc907a86bf15f448a4131817210cc00880530b0211fc13740b98866004445580530b020e1a019c433002202e40c288ab00a6160403689bb08fe121420983811f3625943b88d9b002600cc1af8067180e33d40988cee870333c43b880031aa502e62198011030a22ac0298581137611fc05c8f9b0ee2366c1af826f830a0294137435f988a311c0a78c4084df3e1416281df8516142a029c053036602a4219802d0b9a077c02981b3086602a4016806d04de37d20efc05303be0cb621981b30152173401641df80a606cc21980a9005a01b424281df016e0d3a0efc06d00a606cc21980a9005a41dc6f089bb022e1c8439f819502da45846ab4053886600443b88052817301b416840538866004405c818500da26ec0298d9b1dca25a46ac8de91a363e1425682f71f9902e6219801100da077c1968de101720354455806d212a31bc6dd8de903ba1cf471740b980da0cb46f089bb01723562196cf9b1eca381a0efc43300220cb40ef434f931a346a196c171030a22ac242843308da28220efc4330022077c4dd806d1aae25947b28013180e33ea0efc9bb00da10cc008832d137601b4219801103be00ec0c2847f1f0a12b44099042865b35a47b28d5283bf22ac6218f65189d01b619685c903be0d3c036847f091a1f2c48487c70f321dac46e842b086602a401690770b9200444fe8c75086602a4016801102d2172402a83ba869f01b423f832d0b9212343e589090f8e077c3cc876b11ba10cc4dd80a9005a41dc6b08433002202a401680550b920d7a036c47f065a172424687c50e3e1f2c48487c70f321dac46e81df070201b4041907700a617242198011053e26ec08b834f06bf0f7c7f3816d074d01b603681df065a11fc2e4848d0f8e23743b587990f9624243e2871f07020d7c83b87ab08660044242811707060e4c3188dfa872741dc2e48d1d1f9a12b4712438388fe0cb42e4848d0f8a1c7c21981df0022045c3e3806d02d223743b587990f9624241c0835f0f560f7c7f387f9044209fc4bf8d2700a601141c1842480db077c196847f0b9212343e388dd0ed61e643e589090f8a1c7c1c0835f1376121403686311acd01b6196843303be00444dd847f0b9212343e2871f022e2ce459e806d19e90d7e2c0843300220a7c4dd8485072641dc2e4843300220a7c4dd8169022e0f1c1a7c581090a0d3c001835e878f014c2e483bb87be3f9c1d3c2211ca60e0e1b085371f26251c1c14393988e045c0018c30865b10cc0ef801107260cb41c0907704de381c1ef90771c0e019c219801108fe462c09389f902ee1c1c38687b50e9e3e447da81c487270cb41c0826f07250ce668780a508ce0d2441684d306710e4e2158c8c84df0154772855704de15dc70043818866077c079432d83be) (q (ReplayFast.packedGroup 6 0x23c01689b3000a050402d802f08fe05f467482d905a1016e00280ab19ce327c01781b3010e00b40028b33011e016c125844f014e2b0423f882d01c6332485e80ef01a233a406c85c502c9038e2e481a6811f00142428433130602ac07e817d04360014071808f01f9086e017800519ae33ac28e817f09ad03f60a0800501fa327c0178005014e086c2e185c50366021c1598ce8843742f40028cd5056a30b20b2ccaf13fa30b207ec005193e02ac002848501f9050605582e681df2b040538467105a051c36640d192561a143208e74815700bc0d98005005a03bc7198577015604ec050840910d20a22055c26d07ed028e34f85f4811b09b4055402f805e0344002808d01460504017845502fd02360a0802f08aa0232051c0a301c71714674409781962e5c2eb84010fb20fcc11e88f4805f001401684330022038c04b80d108fe0594215891b011a086c2e2802e82ff3b343e24165800a00b4219801101c6025c068817f02fa05940474097889e1a9c3ee8096843b1d1c25b421b800a33a2046c0e3053e07dc21980110bae10043ec808c82ff3d6460f41658b8a30ba068c0e3053e10cc008802d03d20014209814100d60594228817f007609ac2e1821b05ee410c21286191d9a1c1c87a8fc107360d04068421b807611440168263075105fe0028ce701c610cc008802d000a4014131811902fe254c0ea417f985e0bfc1444165800a00b40b2828d19ad0596071802d000a3bc466a408d8bae02320a0c0e3086600440028f59193d038e0028cc9086605fc00284851306038c26c800519ce038c01681e9028211541c5817f000a33520a0c1650282086c3e24141805a001412a80ef0281086e75080e381c616040bf8005090a099a071c21d01c61214002817f04de00b466a80ef04360506509813b8b9e0502071c13b00a2038a0bfc2c3053210cc0088455000a3324744817f195d0b0e20f8164853300b4002828d93b2339a137c28d19ad099e64f80fd80063352071c005193e00b42198011000a2ccc14040d19eea1bbc06880e31962015c07e4097890a10cc04b421d800a33220fac28905fe14120bec92d1256064426785331e6902ae2e783b6811b100434c821d0dd215fc2be864f00db266c495402d886602ac01681a902fa1154041806d053e07dc002848500f2327c0468cd508da0bb46739095027a0c4c35681ed195e0ba44948288811b02ac002806d053e10cc01681f700f2327c5968b31035205f422a847f097e0b140468ce919ce17140e1417d835210cc055802d00da00140be841f08a230b485e891b000a0bb46738451212a1ab42e98577051204141e683f482fb02ac0b2c00506850526228847f0e261c5c3da83af0f5a40dc2a490f5208209f410783410a5218643af40ab815605244d480ab02923fdc03680ab08a2090c15287170e2a1eb43e3827d09ae095429b851d0b8632340a08c8e829310cc008806d0156114414f80c500f2027a055c0ab0351047611683b30eb9044e4968e18815710cc0558011022600fc7794113815601b4089833b00ce11542c08433002200fc14f847f015a3b0444b91250e261c5c111851d0f6a0ebc81b8f91011604941eb411380da02ac0898087000a047460983111a6d047603680ab022600fc23f8413101e1c6c38986f903ba15d47c9878f023a019c547411d8856021c002830d16120c42089c433002211fc2428d27217a23c401f8897224a14742e182eb1c3102ae08e803f058600fc0568717075e1c4c08e847f224a044c055806d0292019c760808b0442088c3da847f1f22043481b8581053e15dc1eb81071d91052614f81f700f20c3208ec113089e1154055803f015a1c6c3ac88ff085612fc626817d085231d429b81f4822702ac01f806d022611fc89285c3058600142428433123611b463d8a3700ce3b0413382211bf60f0419e411380da0a7c0fb84850866113c08e88f0815701b4055814900da0594033803f015a1c5c1d7808b08fe1c4c3da843b021a133c21e8637082604d438d86f91d82088c114829f0226085c0e8c9051a6d059601f82c308563d6461d4149807e001423f8485224a08d470c82c31a4e246c60383f318f6017c13740ab80da113c22a814908fe104c055806b11fe10ac6468735189902ae18684bf015610da0a4c29f03ee047463d411380d600fc20980ad0e261ed409a865d0c6e13940b7894c813b041c144406d800a044c66481a900da052433e809c82930524089806d0866074204ec16500da1144089841f08fe185c636809d1f22133c482416580da19f40b241d988a20e120b2c149022601b4219816503a30044228847f0a3e1a0440c8df682cb044c0368451083e3b7c30b414980da11443f58113083e121433e834e822706a40e8806d08a2001402382990b9605240ec8c2d19d2044c38487ab02c90766228876f05cd052614c85cb00da11443b7843303a200b400282e719d205241638c9e82cb0594211414996661dbc0288edd02920ffc08c81d9030e09ca173c00519cd0a6603684510ede0744002821b185a01b412a87c50e3e393c21981d1005a001476f8c9e851b000c65041fb9fee1c5c1d787130f6a11447e486f30c3211fc02081c103f615220e8c47f00da114402081c1000a449433e86f30b8614dc146851f0d1a15dc0e8428d890a0c7a108c03d0381) (ReplayFast.packedGroup 6 0x4474045802b0aee091c05380070ba60014702829f03ee10cc0b9831301b2001405887131a621c7c00281171b5502c67fb80b1007e371a045c577048e029c0028e05000e174c0458413198632b464e804301aa0d840ee83bc8117091c05380051c0a05cc06180b10e26022c69840c3807e00f46a7408b8906030a003c007000a15dc12380a519c1001e077808b01a200142158e110372001a077c0ef1dbe0342077c0d101de00142158e1081df022c00280fd01de03f40208ef3000d03f61a280d081e709cc08c40ef83723422068c0051be2001464380d103d215dc113824910a6091a068c005190e001421980d101de107c229846d1b56232c6b9816b1dd6282429b818b02760dea068c0ef062608ec06880f302de3c72079c453000a1c4c38b87ad208209f43e78d3081df09c40028e1081c722a412940df895e12c43f140d9981215dc7e189210d3e051c78f40d1800a35ca047c1831dc5022e0028df0806700cc828404f9162013a038c85310fe0a9c434404f87a216ea017cc870f0a37c2016c785199100ae0028ce0800f34c4002c02d005e00140038193006a019c22a81e908fe256c76080df0e261c5c10787b5075e3e440458341011d001e002802f000e03644ad40078056001c027802d00a234dc6098f04805701c4003c02f000a1154027802d08fe10cc003891d0022256c38987b51f22133c4ec81d0800f27646bc4005805a013c4d9802b000a00bc00382bd000900ae016804f01c63bc4002802b08fe10cc077848b01a2313c74480110a3a05f464840d1805e0344422872081a3001479a819101a21edc0d1901681df05fc00240d18e2a3d440174071809e3bbc0164005805630ec027807101c60a7c070802d0056001407987c71f8e171464780971612029c07780d1191d03ce03881a7005d038e01580e30e2a1f1c7e380f300e300ac0388c8c81e7172463640e3809e00bc0578167137d01c602789d90059013e027802f12b600bc0278071032600d40338455005a07a423f87130e2e1ed41d78f91206e250c0458341041e023e086811c80e3013c038808f01b300bc01a806708aa00b40f4847f08261c4c38b87150e3e1ed409a83af0f8e2e540cd8943091a0a8c12e407180e2385c038823b1a4d023e027895b005d01c6017867d005e01c412180fe80e300bc03887cd02ce013c01a845508fe10cc047830501e501c60278455005e00b40f4847f00e20a7c06c808f0e121edc182854921ea3e4481b8341041e0434116816f01c5023e07e802e80e301c4027802f011e03f638a8ff6811f1154017802d03d211fc38487b7060a152487a8f91206e04341a0820f011e37840a4822d1f4a038e0978764811f00bc01681e903f501c6047802f12a2013c0168433052e038c3d987ab0e220c142a48011044201c2071c02f009e0a7c06c816708aa2c7c820408f805e0764027802d03d212140fd834e809f013c017867d005e1144015847f01c6023c055c14d1919023e02084850156023a071c0e308a200bc28f86870cf21604028802b0ba624dc61d40e38056038c11d8c3481c71144017851f0d0200ac33985cb191d0366017802d03d2052478e40ab83820dfa047c0031879013e63d802b8856013c017808f005a08fc2c08005090a10cc05580d902ce00ac0b9844a8057097c01540ab805e023c0278243000a121421980ab01b203f4071890d089503f606c802f011e013c121817a81b302ac027829f022200bc0478243005a08fc026847f086603640088e0b015e1c4c38f8b9504fe2f744ea82cf0b8620ac32340e3809e01ac016823f04be22fc03885c304fe20ac7bc40d9815600bc047804f048611fc05787130e2a1c7c3e38f3505a2064408940ab81fa013e055802d009e040a055c0e301b202ac6f340e381b2023c2c084851bce000c68c40d9805e023c23f80010206050409f811502ce00bc04785c90ce600b4071815517ba03646934141822a00bc2198140822b00bc04785c90ce6020c016847f022a113c0f585651cf20c320f5c103005e023c2e4867308fe0454227802d0866004473c80af0b921c6c48488eb03d6131c16f842e83d7349c6f1806f0659038e23484c71246038c21781fd05b5069e23f8244820710ac0d38de7011e00bc23f80010205069e055810282f710cc4bb801081ff11fc22880fe82a719c43bf41158b92191a081c08f005a0134081844f08a22f645ee81151a4d040e017847f01fe379c1088d6681ff160424280410006070430b408f885600bc04790bd01fe254470b40ff805a054c081802d04c608fc00285770ba6425c07f817b07b103fe016857704c6174c84b802f086603fc0a0c16b0021040e016823f005e10cc07e8141020605ee26181ea82cb01a43d24141805e00b413185770ba6425c07e843301fe040e081801081ff098c11f804d03aa382c18e8ece81fb001485e891b08a2349a047c42b011d038e263814501fd023e0478e17011e10cc6f3823b1a4e038c00890951bf603f41898d6681fb00bc0bd8e7881c708ec6938de7144200ba06cc967048208e447a8808811f023c055c67d005d023e242808f015608ec68c40ab88a200bc28f868100a200b421980ab0022036469c8c1b050103662e58672815706cc228802f0a3e1a040ec8005090a0f6410085cb068a34e2047c31f1c2d016e3688606805f))))) (q (q (q (ReplayFast.packedGroup 6 0x4340f2810d1dbe3cac0fa8f2b021a001466d810d000a3cac76f80e51a4612040e640e5821a052c2e481fd07f21f647f48fed01d6061c07281d309da194c34e804d10b6267a0fec10d000a3cac2e48edf021e000469541f5800a07d20fdc10d03f300147958dec83eb337c0a08d2e83cb00142f241d99e5605e2086c8ab000e3cac76f895303b2079434c8773056e04320f5c74b1bf907965f2874902222d4c0c48b2a83b337dc7158e1f19ca062469a41d5800a383a0e8c88b015d073e0028dec82e337e40b88d64839b000469141bd815e05ac65a81731b29058e01d81628357000c61d41a7800a34aa0d1c77709b1039607586851fda061c0d9814b0986138c206878306062a9456d8adf1556039456741938082283a029c59b118600cc390837500a5060e151802282ff1e0c515417b800a38820bcc00519b505961248a1c81d71a1407541618be2179a0aac935039d05263c1874c82831204000413d8aea3a641419199124903c622b889a81bf037c078413b8c363dba046c605011900b6190802c825f27d40fb41158bae20e2089c3970379036e0528260813b1834117408d8bf21b4202dc333076901460538602809f18dc16b403f864a14c2016c32909b9009e1e48d9c804b0cac193829d0581005606d84aa800f00fc340803f0d1a001c0168289002a009c0128e330291001e012802d1c66001c02d803f0d1a013c2cc8e2300a237fa027c00700b600940168e33007e1a347118dff1bda0f8451a4025805a1604003805b009e00fc2bb85950a9e091c490869f1f86413401286d080a3386c1028dec809f01445f2403f80b600b42bb8113009e173c34c83951242023408a810d1a8200fa027c02d0aee013c80281130b4609b4204809d0ee61cea027c23b005a044c02d804f0b2e0eb2027d0050aee168413687a3009d04562e982630b49044e08985cf1855044e2bb802d025e168c04e81f904da001c02d8e23027a225408a872f0225027602d8007013a388a097c05b000e0a240978e22823300446d14113820a37fa06cc8f100e3336c04f8e0e80b73cac2c082a900e20a240a0801d0226009c00a8025005a07942bb811901b20c2c335805b0aaa04ec0a4c7d708121dcc20240d984da0e8c84a80d880e304f40a08149051200b40388119003a044c01281e50aee016c335836710810526016828904da215a038c315064201640fb824d00e10466144801d0226009401681e50d0e04620a0c289003a044c012802d03ca0a7c719900503ee155408cc67900b5036606c840904da050206cc5770ba6098c2c883950232101c11e83471e02005406c414190ae3c02097c1070ff604ba09fc80d05260d8c3648a9a823b04747144075809a01d2097d107110504b65308a6d06ea2a2a08ece1908ae323a08aca9d025a0dbc53941138c824482086c257053a16f2082ca1513d6040e1ba837d14a103fe1e983cf0b79036601381fe816333a4647824f1c31010e0b88a06805b080c016403f8aee173c4998d70805f06ac3508518805b06a401680071c3600b4670802d007e010c2c8802f0492214c7804043805a00fc021802f04920362021c577053e174c0fb8fc3008602c2077c56b0b7102c614f81f70ba608ec0168e0501de00fc63c8d2502e607740588e4704fe03fa077c02d19c200fc0168103049200bc0774103a0c2027c2278289003a3dfa07ec0610e361c4c37c871f1c8903464ad8ec1224a1c4c15182e0805b06a401f8007005a034464040d9851209cc46940438b22174c2bb828901fa03fc01285530a9a426402140d18b0201441448025003a04f426a89530a263f6c34f805a8087016c33c866a805b00b402180d0805b010c01f80d9049200b4077c853051103662c885d30b020144668828901fe0d8484c8862808703bc01f80070086115c47880d9097e07d206cce0f07fa388a021c0ef000e010c11d8ded020a34aa021c10301de160402885d30b22256c38d86f9000e383c6ff80d903ba010c6b64103820608ec127410580c23b0a077c0ef007e09241448853044e07346c7847310ad040e01f8249051208dc4298227042503be830824f01dd03fe14480250aee3f0c7a185bb0d3e15ac09e805a81fb0a2401380250aee3f0c2ce86870cf20b4c02d40ef92b61c4c38f80ef01e71204060c0610182064442040ef9a4e39fc00e884e818720a4704403f84763cac0038e1b018600fc003801101de34ac0d48ded050603cc5298cda81e7203c389871f032a3f4a077c0071a56001c061803f002237b46ff828307be080c1398a2f0f1a28d2061c0071c3600fc0038d2b0b22001c7ce801107b237fc66d808b815e1c6c38986f91c7e058201fc8ab007e118c3598f00807f001c70d8007007e10ac66d8e0f000e42547fb871b121237b46ff80f31c46172c1f082b10442027201fc42b000e336c0d485d30aee4474003803f01de126c6ff82a51ada02b40ee808b05d2030a077c0071c1d03460038cda81873b4c38d408b889e32ca021c36102f23f62015c04303ba0d841cf80d50785001e10180070ba615dc88e808b000a001c015829f03ee174c71990050aaa19e449b8d308117001c2e985771f8602ec015829f03ee022c7198165031e3ada045c0070ba615dc7e18ef1053e07dc21981d511e2091c0828e33200a0094330854f123d00ae00385d30aee) (ReplayFast.packedGroup 6 0x7dc00a8097002e41844dd8f9b0b9a029c22b841120de0c6c00885710cd20014018805d00c6381c6b785090055018e73487b10f5a1be43e482cd018501760028dd1102a3702018c9530261005e2428007002a001400b8e21000a2b1c66d401780f20054018801700ba115c420819102d63bac78e87130e2e1c6471f83af1a5a1d3c6bc8eb5024e0bd406a8065012207140f88373027501766738031812e01e400a8457158e005c14b899d032241ac34c8caf19d2049c0b4851d117a0b3200bc09703ee00c48948cab052e087c57f856b002d00c603c8005012e005422b80850062018c6b78cdd1b9e3ad447c812702ea002438b8eeb075e34b405f4031802a107c042805d00f2025c053807b0192339c65581e700620a5c4ce819101ba24ac0b58f1d0e2638fc6bc8e2d21d6147407840bf817e07c2064c015012e01e4042807b083e0174053803b08ae2b1c6558fd703ce109401887ad01ba1f2449582cd19d102fe0f78090810b01e40028097002a02147108063800a02ec01d845708222b1c6608b271646018a042c1f7017e025a031c1dd1cd2018c8c987b10f520494095808504461be418340bf80f644a414b914f195615ac2b68017819e41ac26a869f002d01e604b801503ee01e415c4097819207dc04b80bf014a034c0d340eb814a036606980108193052c00281f7002a025c05f80a508ae036413289bb0191036600a8097000a07dc05f80a508ae3da41a4824712a615f41ac91490193034c00880c9000a018424080d90182357a06cc4571e35034e42085b3034a41aa064cf1b1add02fe7b28f9b016306142858f850c520294123895303d60a2a04bc01508ae027c04b8485000e339a04bc015158e025c64f406388ae150c734876915861ec43cd820d00c61be40fa4097812e001400a8ac708ae107c65d807120d6210434c81910162147434540998ee6210426a9123089a3d8a04bc015158e327c0028015158e00ec22b841f03ee120404b81e916622cb4599807102b612342e185c501621a6415d892b0cfe19dc26d86071bfa03ba04bc015007612045638457083e2cc459687830352070c21285c50f5202c438f84f080ab070c0ad401580aa00546f34055802a00142658dec802b005463d801500a3132c0e940438df238fc05f4015802a010c02889bb000a359404b8d23180e2e5c2e6805f1f360d9c6e280551bf1025e0308097002202642e680ea812f120404b40999aca3e6c0c28df902e2212c0154051890a001c028817a80ab07e40154051937603242e684851a1e14dc3b88011000a015415f8007014a07dc04c8d2b180e2e5c02f8c9303220d9c0b380512212113c0698d6d024e3ba4384870d11ba1d3c0e2810307221632028c0510bee18b2064c055090a0afc86380d30ee2004403084810181010e2428007002a164c70b80150b26418469389bb0086120403080d920ee03246ce40d980860184240802f1b3a359c0d480c901aa05a41d28265031a22ca064c0c11bf5010e0528f9b030a03246b380431bf50326334901e818305b40ca80c91791010e1b08042813307b426483be812f26ec6b28127032a3c64395816901aa1c8439284ad0e161cfc3a7914903e205740e283731bf100be01c80371a9900560028015013200ba00bc147026e16d200ac48503ee00bc04b8007014e3b244df89530afa03040c780a712a63b242be89bf097e141414b8233125e0e641d084d3002a005c00f85130862453c1308f1301da0b22060c4bf0a0a30247828f12812f12140038096805f07ec0178005090a0364693848112b61c4c38f80c0805f07ec00281f7005e132c0088d2b000a12140038e21090200144df8167181642c438a81910f8e24b41688e22805f00bc0d3802f090212fc0028485000e256c389871f180a06440fe8bf30ee6141c282892d0a2e0da40c3835d0d3e381c2ac836104f628ca0fec48112b61c4c38f8c0503221c6c47584bf000a1414496866d1c46171474c41fb83f6335204bcc07002612fc21881fd0afe15f42838505030e3c4c31380970d1d07f60538ec883f7132c0bc41f986c221920fac229042d07963ba84ef2051074e0028c80839b12140aac0071919052e242800680ff017c73f402f805e116c222402f88b601fc26a8cd3005e15ac7b1821d21850506093902681d700146e24099a0c2383a037c06f061e055404c4075885601d2072c47f1f8901d60a0800501d601d4664882f1bd901d603a80eb1bcd01d607280eb1be2001403a8dec81cb039408680eb029637847f684ad0352001c4c988c8829703942e181a9111e001c38d8df5132623ac729414181d637c209ec8ab02f103ae79580eb03aa3842075c8ab01d605e467040eb81d6001c00140eb808203ac0028d2b141e001c0bd40eb800e03aa086c0070bc103ae71380eb1c35039600380e481d7062469840e5885622ac07581f901c903ae07281e501ca03ac0028f2b1c1d03ae79580eb04a20394266800509b2326a075c0e504a23cac00281411a5503966f888ab01ca3b7c69840e59e5603ac670810d01ca171c0c388d10279043667080e50b8e0c4c70283e10ce206cc0418ebd015e1c6c47589090f3a1ef42c5858f05620ab41c4857303de0834143833504621d743b28767106e1fa441386970a423e0436740eb99c6384c0dc8e1c81cb22ac00381fb0856)) (q (ReplayFast.packedGroup 6 0x5479580428023009c2408001002a3cac0e78015004a044400a823f009a009c0028481090a014400880430082053422790010aea02b4410871504fe1f1c1688e230bae0d3401f8072804b009c0028025090a00a46db8de50dfa1faa014c027000a009420680bb0152014400880291c1e01c43c18489150900a6002802900a61e0c7294053804a383a028c005004a00847074039852a00fc08a40278072021c0138053014a091c2be8051031a254c48a4051890a01540018087002a014403180eb1e56172400280a5048e15f42b883491a3e2d441ef83590a0a19b44d14063890a000c00280151e56345a028c08700c6172405282470afa0d244a983590a0a19b41418e9900a22002031c0151bc2363c7958481000a02941238571137635540bb800880ab005402a80a5048e00547958005002a012401280111bf237941ef85c900c6348c82b8ee712fe01bc2d58a7080c7172403140278072021c0128015217a014c0528049057e26ec2e68349048e0db42b8802700ca01a4240807900ba10343c18a6310da171482282d080f30d24002836d004a10343c18a6306c237fa034c0151e56005485e81a91a5601e46904065802a42f4043801100ba1e0c0d48d451b66366433880f4804f005402480a5048e15c415f834906da3b9c0b385cd217a009c7958005004a37e40348d22804f00946ca8361081a009c531406385061fe4028877880ab0634773405383b20052028c71f1cda3d347fa4043804a075201cc0151e5604f400a40298902202c475893b0f963e5405781b7091d00962158014802f3cac00ac025002e005463d402580a2005600b8005002a383c00b802512b61c4c38f8ae7002a03cc6934025802a00e400b8cd4802b009400b801500a600d40218029000a283c6954053807200a40bc4043805200e400b8015000a00942e48cdb006a12fc0538505137e3b2433681670ae2244a014c039002e00540128581005100e600b80050086383c3b88043002e00540028beb17de12146878537014a00942e48581023200e45609077021e411c28e8e2303d6091a01ccd0f0a6e005c00a80250b921e140d4803903e5010e021848100c2164c00b8015004a172402a907700a637ea02ac043002e00543c2848100c200942e4907e8087010c2c980171a4d010e03d80a50b650096002802502963882012c1cd004a164c0a58025002e0054014caa7053e09dc3c28164804b005c0a58e16802f12140a580170052009400280430346320a021c0250052015402185c900c641dc50c81a880c7010c02a8029004a005c0a58b0509b2113c05881d680ab009401480170086064c61640438296005c64640298296005c2428065004b01540218f9b000a005c02a8063090a052c04b40178296005c042808f0052018424084572102029404384bd208612b4242829f0006170c2e485cb069200948a48505039229fc3474029813200ec22b84bd084a0184240800519ce17247bc86fb02c600a4246828705421f2c3e287bd0e3e30140c8810b125a210404e85170022337c34881bb0d9d023e00b80850296115c26c84bd208612b47c28099000a023c66e409980c2120401d845701a1023e25e9043095a3e1442081911f4e1c845bc8ce6810b005c0428485053e052c0478003000a34ac2e4829f090a1354685892b1a7204340ed408f802e052c0428485053e000c01d8457013202ac4208c9f0322070404784711fa902ae2e48485053e000c0028c9b03823f244aa82f9021d02662e481851e7a3e12047c5c9038225547e4866d053502160a58017090a0a7c18f4065853e06aa031c06500aa005c00a906b09aa052c495808500c6107c242844f02aa04746698c5b0a3a17142d68a86810b01ec88a80ab185901960218055002e005420f806504ca023c059840d191a1e0c51d407988a2053a021c015002e0154042804300f20294002809901a631ca04cc0a5048e15c403c8005013205b40058c3900d31204004c3610011002e05280d28013065419b87211792002c00485eb04b50176034892b125a175c34c84df09b606c46f7805c8133029406c8079800a104415785cd137641846038c6300f23122021c4850086001402a8017002a02646148777013d0266021808500aa005c00a809100c5010e02a8017002a121400380050086025e6148c830eee0532021c297090a001c03d899d0322445404b8c2d02e63c7438d80430e25025e32f8c248123113c0eb408583ee02142c080b100cb005402a8085002e0192042c017039901e602f802a80cb00846164063813e30b202acc6d002f005c0318df7090a00540a58003000a00ec22b841f00ca01e405289bb010a17140698d1701ca2ed45d8805509190216242834f1b22356428e814080f3005400b84850296018c6fb806500f217140868a870a3a363a03cc457083e1214665834f1b2212040da851d203501960fb895300ca02947c283490172091a032c01700c637dc24280150296000c01d845700f212b482187a91c7e130c6fa85c500ca262c42084710902064464c894b19e101e600a84850296005c4a987730366018c6fb8003083e07dc6fa85c500ca1354835810d029211345418099150207a47b1833113fe03a452c4065800a00ec22b8cc705e6345a031c92b002e13540e7405d878a1b9a018c181028641c200bc485000e) (ReplayFast.packedGroup 6 0x62403d405b8fd606a2012c0250932043c0104025804a01f402d8e0f004202a400084c322de032438981bc80b7008405d88f100b605f4059407d804a1e0405540258042000405d8024807301047798072804b027c22784c3004a23c4025814511de00e419885870201016e23688f1013e29f411a80ae80430084028c3130001009e00380dc8043045401380210002005c65d80bb0067130c24c916f0baa030405089ee80430084013c9bb0001008684f8016801f26ec00b40098932001a000c1150002385c0008d6700120004055800f207204bc707400fa13e02aa004c0090042003c00ec49900b2016a004c0270012000404180bb004202ac00e8d9d0e5605a42569149006637e477f8de48067065408b8721114a37ea013d09f001d00860008cd4801f02ac000c0011af2003c0008009004e00cc01090390faa3882019c95319ce126402c80b0804340e40104027801e000400480830176007401080271e36369a013cecd0e0e04246d8402188a63882007c0dd0003008400781b3000200240138033207235b2019c03b0906114c0568b6f16e6038a013d0391ada32bc24a844f0076021a007c0210002002404180bb003a35b405d80270906427c01d80611d9a1ea4212842316de2dcc6ab853f0a723c2c00740278106114c00e8d6c80430394000c02700a200cc00490390002008401d80610faa1f946f68bed0e1202b40b785dd05063f2431a89430e26048c09490ab096212bc29c822504110006010844f08a62fa46f68bed0926170c0b7800080a300cc0048027207201844e58eb50faa3692019c009004e00cc010803b00c2025c03180ad10821c4c0b781910e3e38fc77c403380c201cc0198eb50122018a013c051001201f481c802680b7254c058402780b6427c24c8059004e2f0c058405b939600ec0308cdb1662427c241817d199233a42ba8f450506003c2e3815920fa031c27f893f1d66089411581e10a7e048c02d407d80a202e4004401d88be3dfc03e801d19a615ac22284d521220d2402c85ad0b4e146441d83170c0e054427b862309f502e681c80b900662e345c88cbb0636029484f83490afa363c1ac8f4522923ffa05cccdb1b4a2fbc5f5831b014a427c1a4857d1bda0d6477f91491bfd014600480510172254c00b80f3016102e605d800b002d014604188f1017202fc0288054817f00ec04380168173020c478806101721c7c71f80bf1df6046205fc08311e23b3205cc707021201ca000c03b015a1c5c030841101aa1bc4389871f1c7e427407e8000812f114c0c487eb017e02e412e87150f563b3478e90410e0e039c177405180a203ac05840879f0a3b345d1405b84123d12019c453090600ec09381091d661c2438381990f561c7c3da842508462e547cb81570a720852000c0ad0e36242440b819d033e035438b8d2d0e2638fc37c8283000211bc09881e1210e0ab41b2805b01be1bd2013c49508b2113c6bf81a88013002463d8009191a00240a08033004e06e46404027812e00cc004802718d901160438494806700240a08c8101a6034404b800918da0364004809701a231b40198ecd02fa1de40228c8e81b3272c1418c5b0ed2061445c81a8806701ac241844f09263eec2e18c8f07ca00ca069c0091859034684f809681933b34227849281630614058835f0635025e03c800980122264055400991320022043c44f0fa901161418120804f02ec012c09f089e4332004c0e500120504012807500e6018c47c87130e3e2e54141807a804b002405d809f028240bc01080730522018a004c8990282009c00b8075004a030c06980d10012036418d857103950026241907701e20c6c2b88008804b005c03a8073010e011405d8024810f01d40399077008b03c4031831b0ae2120c0044025831a029418d91490692254c285857d06b219b4081918d0049009e2088141004e03b406480d30b9a3e6c03580ff01b1009e14f81f7008a025c04380a50b9a3e6c01380f10a860d84450831b069219b42be8674808b050409e8045053e07dc206878310f2254c00b831b1f360d242b8857d01e20d64282866d100a03d43a24141a0723cac03c413d8b9a005a09dc669048d04de3c180aa826315d4492412f8312379a08dc03b108503fe01580f0818310241d5892c80bb03040784039925624b408d81b101fe00e423d805c825700d4779408d8bfa0232017c03b005d00b618c802c823b398c003411585e2001a088c5d1000d043e055802101b900260b680088217077c283408581e200ac0424005800a245a081c005025d03ce0028bfa81e3001470240ef800a2caa076c00519c503ae0028be481d3001465c40e5800a35ca06ec0051c4d03660028dd481a7001470e40d1800a36b2064c0051ae9030e0028df2817f00145dd40b9800a2eda059c0051c1902be0028e1481570014708409d800a2f5204cc0051895025e0028cac811f00146bb4087800a2db2042c0051a8501ee0028df080f300146434073800a36aa038c0051c5101be0028bfe80d300146b54065800a31fa031c0051c3501560028cd880a700146f54051800a2f9a026c0051c3d010e0028c6a807f00146eb4029800a360a013c0051a9d00960028ba0802f001467040159a6200162428007000900460a3818e800b005c0bd80151e5600140128015090a09440088d2a804b))) (q (q (ReplayFast.packedGroup 6 0x39cc000402580123322011c0091b1d008600085af1ce5007e00f86bb0d5e1b2456c401f803e1adc3618ae0803f2b543548ad680130184000800b12a6007c2e1829f213e07dc08e8009217a0374010866d1cea02ac02a814c8043000485e80470012047406e80350261007e0008297213e008414f81f7005a01a4067803319ee418485e80a3002e15f4011856f059e16fc1a983f106a2007a011c35506ae08642df801f8a22448c27d84b708d9005e00582468013427c003801f027a005c0008f9b01e203742e185d7172e301c83081910026017c01280230ce200242c780271001007e003801f002d009e71f8e6d07f500960b380b48047013401f8413005626ec047401f8002418485e802308da008414f81f7052e00b40518c07003e2e5c0348f39065e0c6c2be856f0b7e14440468dfd06b2194427a40238002008414f81f700ee301c0098d0f02c201b2010c3010001005644c8046801b00040058061001a005484f8899008e254c123857d00360a244628499092a032c02c891104c216ac22789dd00d606442898e730216102427484e709a619d402f81671bfa18ac1ad82211b3200ec1b083370f81005600580010512018420880e9000617346038f9b137600a402f8084801b0184039800b01520184144800d002a3fdc38d87130df21e7471f8db107b236641b0844702a60b5200ac061093217646c7400d8002254c0e3806a8017029c000c001022a008a000c0150002130c24c85d50016012c0a2846b11de0cc408082db0db60f72005c015001612642ea85810002130c8608047008202b481c84950e2e113c03283af0fd61bcc0288027035214dc12982ef0442047c083901915c614141a482fb0d1d002e01289bb0003000402284a7002900060308021002a226400a804f00b6091c2be8349004a427c0058047022a254c0008043004600340938e5b05de06a438490770f3219d403c80528017013c012806100160142027c04f008e226400a404f802a40e400088cb00a100460308010808f011c0278c2c80f319b44d2404f80f201fc63d804f007a071c03e8ff70e3623ac0538b09048e006c2b8857d0cea19b42c585c30b8e0724647407980f231b203ec115191901e608a8c8d007a01e424a844f08ca01f203fc4a7007901f60a68c7a80f3011c616407594da4234505404780f2011c84f8c6c808f011c45c9077007a31d40b380750aea0d844e388c5191d01d602380b71919011e0d48203191a011c24a803c808f01d463d8047089e463a03ac29f03d2080c1bc406180fa2314066806100b6009408a8f85030a142c807807d092a042c1cb880680c301f484f807d092a018408a80a90366215c43a827904ee0dc40c3813303d2142c42484ed071e0e741cb816f1106218c42f8869067e412c1d886c907d1018603e8495010e01f4123857100fe045406680810216059c24c85c309c20184282866d00e9021e03e851304c21262040c4e102650106020803518f501fe08a80cd004501f6066801480eb0104489406d814e12fc4168e750c4e10c2035c0a7048e126424a857d0b52144c2d58e7309c2007c4974069835e44aa032c46500890186253804480bb1164594405b814a029c012405787ca01c201ec03d00f10156227877720620052000c00119f1014e0008d2080a30004695404f800230ea022c0011a4d010e0008b56807b10ac00a800704a202aa01cc00701ba171c03d401580020052019c0cb052e0d3483082cb0341009e0008d38804b000464f4023800234da010c0011a1500360008d18801314dc6878136800b019c04440018002129c000842b000a3a2400684bf0266008428280e501aa1c4c71f871f0a0e059c265800700f2018484e819112c2189c214844f001100867a8895b0131003600280010ee2005a004cecd00c5001600084a700e600840028023001200040198fa100c21c6c38986f90e3e003472140058046001400084cb00a5008e0028021000e008c51080c2804700240028021031204ac02140218002129c0398009004a000426580010176008c4df8021031e0c8c190808113ed009600084bf229203bc0104005800212a4039802501520004254802701e20014045403389960192013c025032a0004254816b0012074401384cb137e062c0344027807a23042388d3b1c8201fc0324025800212a4000829f01c20082011c007000226ec26580ed1fbe01544df848303160172010c007000212fc2828953002e029418d914920520d242be87370c4e01b2004c42b000301440048001207202aa000c00120720022000c027004202ec00480010046113c02d805709aa130c7d1906b10821a8485981b109f2035c19881008047075c004c0231c1e008401180090222385c01281890bb2379a012c0ab004700041898009004a176401080010046044405d80a900663692012c0630047008c02280208047002408885c300420094087807511e201ec06e806b0906010420880ad1f921bcc01187130c3214e414287b5026a066c80b865d093a1e7c02787f7124a1e3c32c87e2804b00e40104009801200945ec8087004a031414f807c810f008401282dd05c60004025814503c603ec2568167010e226404e4087a1f63c74105871301922faa012c499004901f624c802108da23c453e806300f201ec0c1811a804b0094010806301ba) (ReplayFast.packedGroup 5 0x2c0c172850500b209647044011804226ec2618115000602f40e389530a0a141c0088050804704540018013000e008c02a4021802600340d98021004a009c015c00b19d1009e0098127022a000c01d81b30016008c66d82ef0e121c2c01390da804b32bc005c1150006107c009800b0f0a1034012817e804300846bd80131e3a1c5c3d680a9022a000c01d81b3004635b465e8027895a0072011c45f1f75008600988cb1e3a1c5c69680a9007606cc86d84ad0032388c00ec5050d36141a00cc1152072000a00ac1150009004e00a803c801f16a400b40058026000c0558013000a1dc4039400580260374009801d001e006401e8025006a1e1401b8003015627cc0f284cb0a6e00f401a878503524574031870f000900660098019001e007400180ab003600f401b80f300de132c3a5844900c615642278067095a0c24774401d807a049c00740198026000c0d980ab006a324c73b804f00ae0114538803900e1004e00a801d001600344dd801d0032129c010802f0f0a00940c680b50026009c13f8499092a170c2278023140628a415581bf0125008e2ba86ff1b390066011801900ba002a011c019004300b47378023001a1e140128a1c803312640c680b5002600840138019094e41dc20681c70b5614d4609891480530e840194025810600a2011c049008d007e0e38674801f0004072400d800e40e401a4007800e00344dd8024800f001c006c00d0085001e00380350932016c0188756800f00ac003800d08a6019c011816b203a081c87d8eeb0e261c5c30c8e3f0f6a0ebc2a482ef06820494783843b087e11c431b820f0f4e1fdc3ff87d10f2a12cc0cb84a102bd0036007800d000d003e00781150095003e0158035002e15c424c85c3000e232c2298025006a001c0d9803b00161bfa003c03f094e00d2000c00100c60a3c0264001801e00d40308073007a019c00f80ab11fe113c000822702d6026a000c1a9000e000c055806f01e60002026c0ab003f001c001400b93763a0c83b80b70932019400f8113009a002c46280db0d1e016430f813f10da297200fc06520ee002c24c88b902ce3a0c46280db009e017c02c8105025a297407b801f10d9017e02c8e0914ee29d4354805e80cb129c0068d9c801300240d6405f801201d202ec00900b9016e00480948017002c09d4039801200e2000cf050001016600480a08037006c0004055801237da029c00b0391000e0008009000501460058dee809f0024846404d801609a2025c0091be90116004810c808700246ab40418012102201fc0091bcd00d6004807a8067002413c402d801209d2015c0091bd900a60048248804f)) (q (ReplayFast.packedGroup 3 0x231470c4007822a000c0d98013004e117c00380090152002c00c40098022045400480210022004c08a8003004e117c01180068023004c08a8003004e117c0038009036626ec012801102d600aa012c9bb03660092013c115092a000a012c0bd07b1008e00481b302d605a4012402182d605a46584011822a05ac6754009822a000c81c80110012006400981150042232c6bc4019822a001467340098022006408a80090005008608a8e20801302f40e381b30baa00240294019822a38b2008c1b30046004401580130042008c78e8717075e1c6c3ce80190022130c09c8e231afe3bac12982ef035214dc110811f2032) (q (ReplayFast.packedGroup 2 0x1140148a3c800f04540028499001e001c0e3801712a6006c28984d30afa08cc00f4007822a00cc00086a300c20104009800d0932003c51c8a410d6e03e2000c061000e129c0008072800f001c03080011b6604544628002800f00040308d9c8003001c0d98009015612fc0008015003a01c4004c4a7000e) (ReplayFast.packedGroup 0 0x86a3022a001c00180ab097e001428285070072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32204 : (runProg 6 (evenMask 217) (s32204,get4 s32204 0) p32204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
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
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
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
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h13 h21 h22 h38 h47 h52 h72 h77 h85 h102 h108 h110 h111 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u111 (R u101 Z1998 101) 111) 119)
  have u44 := (R u108 Z2223 108)
  have u109 := (R u111 (R u110 (R u101 Z2304 101) 110) 111)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u111 (R u110 (R u108 Z2462 108) 110) 111)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s32204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,(R (R Z4751 u8 8) u72 72),Z931,Z931⟩,⟨Z1652,Z6618,Z1652,Z1652⟩,⟨(R u121 Z2942 121),Z7702,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z139,(R (R Z4036 u8 8) u72 72),Z139,Z139⟩,⟨(R u21 Z1149 21),(R (R Z4872 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1962 37),(R (R Z6852 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u110 Z3198 110)⟩,⟨⟨Z509,(R Z4358 u22 22),Z509,Z509⟩,⟨Z1356,Z5998,Z1356,Z1356⟩,⟨(R u37 (R u13 Z2296 13) 37),Z7070,(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,Z3337⟩,⟨⟨(R u110 Z710 110),Z4552,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1519,Z6295,Z1519,Z1519⟩,⟨Z2753,Z7401,Z2753,Z2753⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R Z4786 u8 8) u72 72),Z989,Z989⟩,⟨Z1726,Z6716,Z1726,Z1726⟩,⟨(R u121 Z2974 121),(R (R Z7791 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4094 u112 112),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1206,Z4909,Z1206,Z1206⟩,⟨(R u57 Z2074 57),Z6898,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u119 (R u111 Z3257 111) 119)⟩,⟨⟨Z566,Z4416,Z566,Z566⟩,⟨(R u91 Z1384 91),Z6062,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2457 u44 44) u46 46) u47 47),(R (R Z7124 u52 52) u116 116),(R (R (R Z2457 u44 44) u46 46) u47 47),(R (R (R Z2457 u44 44) u46 46) u47 47)⟩,Z3384⟩,⟨⟨(R Z749 u47 47),Z4616,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1546,Z6370,Z1546,Z1546⟩,⟨(R Z2803 u102 102),Z7452,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3915 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,(R (R (R Z4812 u8 8) u22 22) u72 72),Z1029,Z1029⟩,⟨Z1791,Z6750,Z1791,Z1791⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4174,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1240,(R Z5450 u22 22),Z1240,Z1240⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6950,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3279⟩,⟨⟨Z603,Z4468,Z603,Z603⟩,⟨(R u27 Z1402 27),Z6114,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2559,Z7193,Z2559,Z2559⟩,Z3445⟩,⟨⟨Z793,(R Z4664 u112 112),Z793,Z793⟩,⟨(R u91 Z1580 91),(R (R Z6479 u52 52) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u119 (R Z2858 u103 103) 119),Z7513,(R u119 (R Z2858 u103 103) 119),(R u119 (R Z2858 u103 103) 119)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4000 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1133,(R (R (R Z4842 u8 8) u72 72) u112 112),Z1133,Z1133⟩,⟨Z1851,Z6796,Z1851,Z1851⟩,(R u121 Z3132 121)⟩,⟨⟨Z462,Z4300,Z462,Z462⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5872,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2251 108),(R (R Z7012 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3308⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z4518,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z6178,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R Z2591 u116 116),(R (R Z7244 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3510⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4714,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1621,Z6566,Z1621,Z1621⟩,⟨(R Z2911 u116 116),(R (R Z7639 u52 52) u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R (R Z4758 u8 8) u72 72),Z935,Z935⟩,⟨Z1656,Z6627,Z1656,Z1656⟩,⟨Z2946,(R (R Z7729 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z4044 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1160 21),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2028,Z6860,Z2028,Z2028⟩,Z3202⟩,⟨⟨(R u27 Z515 27),(R Z4366 u22 22),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1365 27),(R (R Z6016 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R u110 (R Z2378 u109 109) 110) u112 112),Z7074,(R (R u110 (R Z2378 u109 109) 110) u112 112),(R (R u110 (R Z2378 u109 109) 110) u112 112)⟩,Z3352⟩,⟨⟨(R u110 Z715 110),(R Z4564 u112 112),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1526 u22 22),Z6318,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7410,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,(R (R (R Z4792 u8 8) u72 72) u112 112),Z1003,Z1003⟩,⟨(R Z1759 u102 102),Z6722,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2978 121),(R (R Z7814 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z247,Z4106,Z247,Z247⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5177 u112 112),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u121 Z2106 121),Z6907,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3267⟩,⟨⟨Z579,Z4430,Z579,Z579⟩,⟨(R u91 Z1390 91),Z6068,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u57 Z2490 57),Z7134,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3390⟩,⟨⟨(R u111 Z759 111),Z4630,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1550,(R (R Z6387 u52 52) u116 116),Z1550,Z1550⟩,⟨(R u119 Z2834 119),Z7460,(R u119 Z2834 119),(R u119 Z2834 119)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3978 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u116 116),(R (R (R Z4819 u8 8) u72 72) u112 112),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1814 u103 103),Z6755,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4214,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1249,(R Z5463 u22 22),Z1249,Z1249⟩,⟨(R u110 Z2160 110),(R (R Z6978 u52 52) u116 116),(R u110 Z2160 110),(R u110 Z2160 110)⟩,Z3283⟩,⟨⟨Z608,Z4478,Z608,Z608⟩,⟨(R u91 Z1422 91),Z6126,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2563 u52 52),Z7201,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3469⟩,⟨⟨(R Z801 u8 8),(R Z4672 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z6517 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2875,(R (R Z7527 u52 52) u116 116),Z2875,Z2875⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4006 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1137,(R (R Z4849 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u108 Z1859 108),Z6819,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z475,(R Z4316 u22 22),Z475,Z475⟩,⟨Z1324,Z5958,Z1324,Z1324⟩,⟨(R u108 Z2258 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3315 u112 112)⟩,⟨⟨(R u13 Z672 13),(R Z4526 u112 112),(R u13 Z672 13),(R u13 Z672 13)⟩,⟨(R Z1495 u85 85),Z6200,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2616 u52 52) u55 55),Z7254,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3517⟩,⟨⟨Z883,Z4724,Z883,Z883⟩,⟨Z1629,(R (R Z6585 u52 52) u116 116),Z1629,Z1629⟩,⟨(R u57 Z2926 57),Z7649,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z947 27),(R (R Z4771 u8 8) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6691 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2950 57),(R (R Z7744 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4062 u22 22),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u119 Z1181 119),(R (R Z4892 u8 8) u72 72),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6882,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3211⟩,⟨⟨(R u27 Z528 27),Z4382,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1376 27),Z6030,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u111 Z2427 111),Z7085,(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3359⟩,⟨⟨Z724,Z4584,Z724,Z724⟩,⟨Z1536,(R (R Z6336 u52 52) u116 116),Z1536,Z1536⟩,⟨Z2784,Z7431,Z2784,Z2784⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1013 u52 52),(R (R (R Z4800 u8 8) u22 22) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1763 u102 102),Z6731,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4130 u22 22),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5235,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2137,Z6914,Z2137,Z2137⟩,Z3271⟩,⟨⟨(R Z589 u44 44),(R Z4444 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1394,(R (R Z6087 u52 52) u116 116),Z1394,Z1394⟩,⟨(R u121 Z2525 121),(R (R Z7148 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3417⟩,⟨⟨(R Z771 u77 77),Z4646,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1554 27),Z6457,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u119 Z2841 119),(R (R Z7483 u52 52) u116 116),(R u119 Z2841 119),(R u119 Z2841 119)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3984 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1053 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1819,Z6779,Z1819,Z1819⟩,(R u108 Z3094 108)⟩,⟨⟨Z406,Z4242,Z406,Z406⟩,⟨(R Z1253 u72 72),Z5659,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z6988 u52 52) u116 116),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3291⟩,⟨⟨Z612,Z4494,Z612,Z612⟩,⟨(R u91 Z1426 91),Z6136,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2577,(R (R Z7211 u52 52) u116 116),Z2577,Z2577⟩,Z3475⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z4688,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u91 Z1597 91),Z6522,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u119 Z2888 119),Z7538,(R u119 Z2888 119),(R u119 Z2888 119)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4016 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1141,(R (R Z4855 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1879 37),Z6829,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z3173⟩,⟨⟨Z484,(R Z4326 u22 22),Z484,Z484⟩,⟨Z1331,Z5971,Z1331,Z1331⟩,⟨(R u108 Z2265 108),Z7041,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3321⟩,⟨⟨(R u13 Z677 13),Z4536,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1500,(R (R Z6218 u52 52) u116 116),Z1500,Z1500⟩,⟨Z2700,Z7264,Z2700,Z2700⟩,Z3524⟩,⟨⟨(R Z904 u22 22),Z4732,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1643,Z6590,Z1643,Z1643⟩,⟨(R u121 Z2933 121),(R (R Z7663 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R (R Z4780 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6699 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2954 57),(R (R Z7765 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z188 u72 72),Z4078,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u119 Z1193 119),(R (R Z4901 u8 8) u72 72),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u112 112),Z6889,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u112 112)⟩,(R u119 (R u111 Z3245 111) 119)⟩,⟨⟨(R u91 Z554 91),(R Z4396 u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z6046,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u111 (R Z2433 u103 103) 111) u112 112),(R (R Z7114 u52 52) u116 116),(R (R u111 (R Z2433 u103 103) 111) u112 112),(R (R u111 (R Z2433 u103 103) 111) u112 112)⟩,Z3376⟩,⟨⟨Z729,(R Z4596 u112 112),Z729,Z729⟩,⟨Z1542,Z6356,Z1542,Z1542⟩,⟨Z2794,(R (R Z7440 u52 52) u116 116),Z2794,Z2794⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,(R (R (R (R Z4806 u8 8) u22 22) u72 72) u112 112),Z1018,Z1018⟩,⟨Z1786,Z6739,Z1786,Z1786⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4142,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1232,Z5327,Z1232,Z1232⟩,⟨(R u108 Z2147 108),Z6938,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3275⟩,⟨⟨Z596,Z4460,Z596,Z596⟩,⟨(R u27 Z1398 27),Z6101,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2547,(R (R Z7169 u52 52) u116 116),Z2547,Z2547⟩,Z3437⟩,⟨⟨Z783,(R Z4656 u112 112),Z783,Z783⟩,⟨(R u27 Z1566 27),Z6462,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u119 (R Z2853 u103 103) 119),(R (R Z7508 u52 52) u116 116),(R u119 (R Z2853 u103 103) 119),(R u119 (R Z2853 u103 103) 119)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4834 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z1845,Z6784,Z1845,Z1845⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z441 65),Z4270,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5752,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2205 108),Z7001,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3299⟩,⟨⟨(R u13 Z634 13),Z4506,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u91 Z1430 91),(R (R Z6155 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2587,Z7235,Z2587,Z2587⟩,Z3495⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z4702,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨Z1610,(R (R Z6554 u52 52) u116 116),Z1610,Z1610⟩,⟨(R u119 Z2895 119),(R (R Z7561 u52 52) u116 116),(R u119 Z2895 119),(R u119 Z2895 119)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4026 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u85 85),(R (R (R Z4861 u8 8) u72 72) u112 112),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1899 101),Z6840,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u110 Z3192 110)⟩,⟨⟨Z503,(R Z4346 u22 22),Z503,Z503⟩,⟨Z1351,Z5986,Z1351,Z1351⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z7049 u52 52) u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3326⟩,⟨⟨Z685,Z4544,Z685,Z685⟩,⟨Z1507,Z6224,Z1507,Z1507⟩,⟨(R u101 Z2732 101),(R (R Z7287 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3545⟩,⟨⟨Z920,(R (R Z4740 u8 8) u72 72),Z920,Z920⟩,⟨Z1648,(R (R Z6613 u52 52) u116 116),Z1648,Z1648⟩,⟨(R u121 Z2937 121),Z7688,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R (R Z4752 u8 8) u72 72),Z932,Z932⟩,⟨Z1653,Z6620,Z1653,Z1653⟩,⟨(R u121 Z2943 121),Z7704,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z141,(R (R Z4038 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 Z1151 21),(R (R Z4879 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1971 37),Z6853,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3199⟩,⟨⟨Z510,(R Z4360 u22 22),Z510,Z510⟩,⟨Z1357,Z6000,Z1357,Z1357⟩,⟨(R u110 Z2374 110),Z7071,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3339⟩,⟨⟨Z711,Z4554,Z711,Z711⟩,⟨(R Z1521 u22 22),Z6296,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2754,Z7403,Z2754,Z2754⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,(R (R Z4787 u8 8) u72 72),Z992,Z992⟩,⟨(R Z1734 u38 38),Z6717,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2975 121),(R (R Z7793 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4096 u112 112),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1208,(R Z4937 u22 22),Z1208,Z1208⟩,⟨(R u57 Z2076 57),Z6900,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3264⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨(R u91 Z1385 91),Z6065,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2458 u44 44) u46 46) u47 47),Z7128,(R (R (R Z2458 u44 44) u46 46) u47 47),(R (R (R Z2458 u44 44) u46 46) u47 47)⟩,Z3385⟩,⟨⟨Z755,Z4618,Z755,Z755⟩,⟨Z1547,Z6372,Z1547,Z1547⟩,⟨(R Z2804 u102 102),Z7453,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3974 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R (R Z4813 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1799,Z6752,Z1799,Z1799⟩,Z3052⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4178,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1242,(R (R Z5457 u22 22) u112 112),Z1242,Z1242⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6951,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3280⟩,⟨⟨(R u108 Z604 108),Z4470,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1403 27),Z6121,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2560,Z7194,Z2560,Z2560⟩,Z3446⟩,⟨⟨Z796,(R Z4666 u112 112),Z796,Z796⟩,⟨(R u91 Z1584 91),(R (R Z6480 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2859,(R (R Z7518 u52 52) u116 116),Z2859,Z2859⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4002 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1134,(R (R Z4843 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u108 Z1853 108),Z6797,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z463,Z4304,Z463,Z463⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5953,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),Z7013,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z4520,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨(R u21 (R u13 Z1461 13) 21),Z6186,(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨Z2592,Z7245,Z2592,Z2592⟩,Z3512⟩,⟨⟨(R u65 Z859 65),Z4716,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1622,Z6568,Z1622,Z1622⟩,⟨(R u57 Z2917 57),Z7642,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3817,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z938 27),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1657,Z6628,Z1657,Z1657⟩,⟨(R u57 Z2947 57),Z7731,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z4046 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1162 21),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6862,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u27 Z518 27),(R Z4368 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1369 27),Z6018,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R u110 (R (R Z2379 u102 102) u109 109) 110) u112 112),(R (R Z7078 u52 52) u116 116),(R (R u110 (R (R Z2379 u102 102) u109 109) 110) u112 112),(R (R u110 (R (R Z2379 u102 102) u109 109) 110) u112 112)⟩,Z3353⟩,⟨⟨(R u110 Z716 110),Z4570,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1530,(R (R Z6333 u52 52) u116 116),Z1530,Z1530⟩,⟨(R (R Z2777 u22 22) u38 38),Z7424,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1006,(R (R Z4793 u8 8) u72 72),Z1006,Z1006⟩,⟨(R Z1760 u102 102),Z6723,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2979 121),Z7816,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4114,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5179,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R Z2112 u109 109),Z6908,(R Z2112 u109 109),(R Z2112 u109 109)⟩,Z3268⟩,⟨⟨Z582,Z4434,Z582,Z582⟩,⟨(R u91 Z1391 91),Z6070,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2497 57),(R (R Z7141 u52 52) u116 116),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3412⟩,⟨⟨(R u111 Z760 111),Z4634,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1551,(R (R Z6388 u52 52) u116 116),Z1551,Z1551⟩,⟨(R u119 Z2836 119),(R (R Z7464 u52 52) u116 116),(R u119 Z2836 119),(R u119 Z2836 119)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3979 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1039 u116 116),(R (R Z4822 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1815,Z6756,Z1815,Z1815⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4218,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1250 u72 72),(R Z5470 u22 22),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u110 Z2161 110),Z6979,(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3284⟩,⟨⟨(R u108 Z609 108),Z4482,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1423 91),Z6130,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2565 u52 52),Z7204,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3470⟩,⟨⟨(R Z803 u8 8),Z4678,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z6518 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2879,Z7528,Z2879,Z2879⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4008 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,(R (R Z4850 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u108 Z1862 108),Z6821,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z3155 u109 109)⟩,⟨⟨Z478,(R Z4318 u22 22),Z478,Z478⟩,⟨Z1326,Z5962,Z1326,Z1326⟩,⟨(R u108 Z2259 108),Z7035,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u13 Z673 13),(R Z4528 u112 112),(R u13 Z673 13),(R u13 Z673 13)⟩,⟨(R Z1496 u77 77),Z6202,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u119 Z2632 119),Z7257,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3519⟩,⟨⟨Z887,Z4726,Z887,Z887⟩,⟨Z1631,(R (R Z6586 u52 52) u116 116),Z1631,Z1631⟩,⟨(R u57 Z2929 57),Z7652,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z951 27),(R (R Z4772 u8 8) u72 72),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6692 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2951 57),Z7745,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z167 u8 8),Z4066,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1182,(R (R Z4894 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R (R Z2058 u102 102) u103 103) u112 112),Z6884,(R (R (R Z2058 u102 102) u103 103) u112 112),(R (R (R Z2058 u102 102) u103 103) u112 112)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u27 Z531 27),Z4386,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),Z6034,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u111 (R (R Z2429 u103 103) u109 109) 111) u112 112),(R (R Z7091 u52 52) u116 116),(R (R u111 (R (R Z2429 u103 103) u109 109) 111) u112 112),(R (R u111 (R (R Z2429 u103 103) u109 109) 111) u112 112)⟩,Z3372⟩,⟨⟨(R u13 Z725 13),Z4586,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1539,Z6338,Z1539,Z1539⟩,⟨Z2788,Z7433,Z2788,Z2788⟩,Z3578⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R Z1014 u52 52),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z6733,Z1765,Z1765⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z294 u72 72),(R Z4131 u22 22),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1228,(R Z5313 u22 22),Z1228,Z1228⟩,⟨(R (R Z2140 u44 44) u46 46),Z6935,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3272⟩,⟨⟨(R Z590 u44 44),Z4446,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1395 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2529 121),Z7149,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3432⟩,⟨⟨Z777,(R Z4650 u112 112),Z777,Z777⟩,⟨(R u27 Z1558 27),Z6458,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u119 Z2843 119),(R (R Z7485 u52 52) u116 116),(R u119 Z2843 119),(R u119 Z2843 119)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3986 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1060 21),(R (R Z4827 u8 8) u72 72),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1822,Z6781,Z1822,Z1822⟩,(R u108 Z3097 108)⟩,⟨⟨(R u1 Z408 1),(R Z4254 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,(R Z5732 u112 112),Z1254,Z1254⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6991,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3294⟩,⟨⟨(R u13 Z621 13),Z4498,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u91 Z1427 91),Z6138,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2584,Z7228,Z2584,Z2584⟩,Z3488⟩,⟨⟨(R Z826 u112 112),Z4692,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1598 91),Z6534,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u119 Z2889 119),(R (R Z7542 u52 52) u116 116),(R u119 Z2889 119),(R u119 Z2889 119)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4020 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u85 85),(R (R Z4856 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1880 37),Z6830,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3180⟩,⟨⟨Z497,(R Z4328 u22 22),Z497,Z497⟩,⟨Z1344,Z5972,Z1344,Z1344⟩,⟨(R u108 Z2269 108),Z7042,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3322⟩,⟨⟨(R u13 Z679 13),Z4538,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1501,(R (R Z6219 u52 52) u116 116),Z1501,Z1501⟩,⟨(R u37 Z2708 37),(R (R Z7268 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3525⟩,⟨⟨(R Z906 u22 22),(R (R Z4735 u8 8) u72 72),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1644,Z6592,Z1644,Z1644⟩,⟨(R u121 Z2934 121),Z7664,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z977 91),(R (R Z4782 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6700 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2955 57),(R (R Z7772 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z189 u72 72),Z4082,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u119 Z1194 119),(R (R Z4902 u8 8) u72 72),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u112 112),Z6892,(R (R (R Z2063 u72 72) u102 102) u112 112),(R (R (R Z2063 u72 72) u102 102) u112 112)⟩,(R u119 Z3246 119)⟩,⟨⟨(R u91 Z557 91),Z4402,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1381 91),Z6054,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 (R (R Z2434 u103 103) u109 109) 111),Z7115,(R u111 (R (R Z2434 u103 103) u109 109) 111),(R u111 (R (R Z2434 u103 103) u109 109) 111)⟩,Z3378⟩,⟨⟨Z732,Z4602,Z732,Z732⟩,⟨Z1543,Z6358,Z1543,Z1543⟩,⟨Z2797,Z7441,Z2797,Z2797⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1021,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1021,Z1021⟩,⟨Z1787,(R (R Z6744 u52 52) u116 116),Z1787,Z1787⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨Z1234,Z5328,Z1234,Z1234⟩,⟨(R u110 Z2148 110),(R (R Z6942 u52 52) u116 116),(R u110 Z2148 110),(R u110 Z2148 110)⟩,Z3276⟩,⟨⟨(R u108 Z598 108),Z4462,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1399 27),Z6102,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2548,Z7188,Z2548,Z2548⟩,Z3439⟩,⟨⟨Z784,(R Z4658 u112 112),Z784,Z784⟩,⟨(R u27 Z1570 27),Z6463,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u119 (R Z2855 u103 103) 119),Z7509,(R u119 (R Z2855 u103 103) 119),(R u119 (R Z2855 u103 103) 119)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3994 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z4836 u8 8) u72 72),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u108 Z1846 108),(R (R Z6789 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z447 65),Z4272,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5824,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u111 Z2207 111),(R (R Z7005 u52 52) u116 116),(R u111 Z2207 111),(R u111 Z2207 111)⟩,Z3301⟩,⟨⟨(R u13 Z637 13),Z4510,(R u13 Z637 13),(R u13 Z637 13)⟩,⟨Z1446,(R (R Z6156 u52 52) u116 116),Z1446,Z1446⟩,⟨(R Z2588 u116 116),Z7237,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3496⟩,⟨⟨Z830,Z4704,Z830,Z830⟩,⟨Z1614,(R (R Z6555 u52 52) u116 116),Z1614,Z1614⟩,⟨Z2900,(R (R Z7563 u52 52) u116 116),Z2900,Z2900⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4028 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1146 u85 85),(R (R Z4862 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1903 101),(R (R Z6844 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3193⟩,⟨⟨Z506,(R Z4348 u22 22),Z506,Z506⟩,⟨Z1353,Z5990,Z1353,Z1353⟩,⟨(R (R u108 Z2274 108) u112 112),Z7050,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3327⟩,⟨⟨Z688,Z4546,Z688,Z688⟩,⟨Z1512,Z6230,Z1512,Z1512⟩,⟨(R u101 Z2734 101),(R (R Z7289 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3546⟩,⟨⟨Z922,(R (R Z4741 u8 8) u72 72),Z922,Z922⟩,⟨Z1649,(R (R Z6614 u52 52) u116 116),Z1649,Z1649⟩,⟨(R u121 Z2939 121),(R (R Z7693 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,(R (R Z4755 u8 8) u72 72),Z933,Z933⟩,⟨Z1654,Z6625,Z1654,Z1654⟩,⟨(R u121 Z2944 121),(R (R Z7708 u52 52) u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z149,(R (R Z4040 u8 8) u72 72),Z149,Z149⟩,⟨Z1154,(R (R (R Z4883 u8 8) u72 72) u112 112),Z1154,Z1154⟩,⟨Z2011,Z6855,Z2011,Z2011⟩,(R u110 Z3200 110)⟩,⟨⟨Z511,(R Z4362 u22 22),Z511,Z511⟩,⟨Z1358,(R (R Z6014 u52 52) u116 116),Z1358,Z1358⟩,⟨(R (R u110 (R (R Z2376 u102 102) u109 109) 110) u112 112),Z7072,(R (R u110 (R (R Z2376 u102 102) u109 109) 110) u112 112),(R (R u110 (R (R Z2376 u102 102) u109 109) 110) u112 112)⟩,Z3341⟩,⟨⟨(R u110 Z712 110),Z4558,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1524 u22 22),Z6310,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2764,(R (R Z7407 u52 52) u116 116),Z2764,Z2764⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,(R (R Z4788 u8 8) u72 72),Z995,Z995⟩,⟨(R Z1735 u38 38),Z6720,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2976 121),Z7795,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4098,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1210,Z5043,Z1210,Z1210⟩,⟨(R u57 Z2083 57),Z6902,(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3265⟩,⟨⟨Z570,Z4426,Z570,Z570⟩,⟨(R u91 Z1387 91),Z6066,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2460 u44 44) u47 47),Z7129,(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,Z3386⟩,⟨⟨(R u111 Z757 111),(R Z4622 u112 112),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1548,(R (R Z6385 u52 52) u116 116),Z1548,Z1548⟩,⟨(R Z2805 u102 102),(R (R Z7457 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3975 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1036,(R (R Z4814 u8 8) u72 72),Z1036,Z1036⟩,⟨(R Z1812 u103 103),Z6753,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4202,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1245,(R Z5460 u22 22),Z1245,Z1245⟩,⟨(R u108 Z2157 108),(R (R Z6955 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3281⟩,⟨⟨(R u108 Z606 108),Z4472,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1404 27),Z6123,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2561,(R (R Z7198 u52 52) u116 116),Z2561,Z2561⟩,Z3447⟩,⟨⟨(R Z798 u8 8),(R Z4668 u112 112),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1585 91),Z6494,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2873,Z7522,Z2873,Z2873⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4003 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1135,(R (R Z4845 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z6798,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z471,Z4308,Z471,Z471⟩,⟨Z1307,Z5954,Z1307,Z1307⟩,⟨(R u108 Z2253 108),Z7015,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4522,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨(R u21 (R u13 Z1467 13) 21),Z6190,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨(R Z2593 u116 116),Z7248,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3514⟩,⟨⟨(R u65 Z866 65),Z4718,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1626,Z6570,Z1626,Z1626⟩,⟨(R u57 Z2919 57),Z7643,(R u57 Z2919 57),(R u57 Z2919 57)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),(R (R Z4768 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1658,(R (R Z6689 u52 52) u116 116),Z1658,Z1658⟩,⟨(R u57 Z2948 57),Z7733,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4048 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1173 u55 55),(R (R (R Z4888 u8 8) u72 72) u112 112),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6878 u52 52) u116 116),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u27 Z522 27),Z4370,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1372 27),Z6026,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u110 (R (R Z2380 u102 102) u109 109) 110),Z7079,(R u110 (R (R Z2380 u102 102) u109 109) 110),(R u110 (R (R Z2380 u102 102) u109 109) 110)⟩,Z3355⟩,⟨⟨(R u110 Z717 110),Z4574,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1534,(R (R Z6334 u52 52) u116 116),Z1534,Z1534⟩,⟨(R (R Z2778 u22 22) u38 38),Z7425,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1011 u52 52),(R (R Z4797 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1761 u102 102),(R (R Z6727 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2980 121),(R (R Z7850 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4116,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5208 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2117,Z6909,Z2117,Z2117⟩,Z3269⟩,⟨⟨(R Z587 u44 44),Z4438,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1392 91),(R (R Z6085 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2503 57),Z7142,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3413⟩,⟨⟨(R u111 Z768 111),Z4642,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1552,Z6390,Z1552,Z1552⟩,⟨(R u119 Z2837 119),Z7465,(R u119 Z2837 119),(R u119 Z2837 119)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3980 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u116 116),(R (R Z4824 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1817 u103 103),(R (R Z6760 u52 52) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4226 u112 112),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1251 u72 72),Z5521,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u110 Z2162 110),Z6982,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3288⟩,⟨⟨(R u108 Z610 108),(R Z4486 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1424 91),Z6134,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2573,Z7205,Z2573,Z2573⟩,Z3471⟩,⟨⟨Z809,Z4680,Z809,Z809⟩,⟨(R u91 Z1592 91),(R (R Z6519 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2881 u52 52) u55 55),(R (R Z7535 u52 52) u116 116),(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4010 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1139,(R (R (R Z4852 u8 8) u72 72) u112 112),Z1139,Z1139⟩,⟨(R Z1867 u116 116),(R (R Z6825 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3158⟩,⟨⟨Z480,(R Z4320 u22 22),Z480,Z480⟩,⟨Z1329,Z5969,Z1329,Z1329⟩,⟨(R u108 Z2263 108),Z7038,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3317⟩,⟨⟨(R u13 Z674 13),Z4530,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨(R (R Z1498 u77 77) u85 85),Z6204,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u119 Z2639 119),(R (R Z7261 u52 52) u116 116),(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3521⟩,⟨⟨Z897,Z4728,Z897,Z897⟩,⟨Z1640,(R (R Z6587 u52 52) u116 116),Z1640,Z1640⟩,⟨(R u121 Z2931 121),(R (R Z7656 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),(R (R Z4774 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6697 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u57 Z2952 57),Z7747,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z177,Z4070,Z177,Z177⟩,⟨(R u119 Z1183 119),(R (R Z4899 u8 8) u72 72),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),Z6886,(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112),(R (R (R (R Z2059 u72 72) u102 102) u103 103) u112 112)⟩,(R (R Z3236 u47 47) u55 55)⟩,⟨⟨(R u91 Z544 91),Z4390,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),Z6035,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u111 (R (R Z2430 u103 103) u109 109) 111) u112 112),Z7092,(R (R u111 (R (R Z2430 u103 103) u109 109) 111) u112 112),(R (R u111 (R (R Z2430 u103 103) u109 109) 111) u112 112)⟩,Z3373⟩,⟨⟨(R u13 Z726 13),Z4590,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1540,Z6346,Z1540,Z1540⟩,⟨Z2790,Z7434,Z2790,Z2790⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1015 u52 52),(R (R (R Z4802 u8 8) u22 22) u72 72),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1773,Z6736,Z1773,Z1773⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4132 u22 22),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1229,(R Z5314 u22 22),Z1229,Z1229⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6936,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3273⟩,⟨⟨(R Z591 u44 44),Z4450,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1396 27),Z6090,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2537,Z7151,Z2537,Z2537⟩,Z3433⟩,⟨⟨Z778,(R Z4652 u112 112),Z778,Z778⟩,⟨(R u27 Z1559 27),Z6459,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u119 Z2847 119),Z7487,(R u119 Z2847 119),(R u119 Z2847 119)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3988 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4828 u8 8) u72 72),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1825,Z6782,Z1825,Z1825⟩,(R Z3100 u116 116)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R Z4256 u22 22),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5750,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u111 (R u108 Z2201 108) 111),(R (R Z6997 u52 52) u116 116),(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,Z3295⟩,⟨⟨(R u13 Z622 13),Z4502,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u91 Z1428 91),(R (R Z6153 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2585,Z7229,Z2585,Z2585⟩,Z3489⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z4694,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1606,Z6538,Z1606,Z1606⟩,⟨(R u119 Z2893 119),Z7543,(R u119 Z2893 119),(R u119 Z2893 119)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u85 85),(R (R Z4857 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1885 37),(R (R Z6835 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3181 u46 46)⟩,⟨⟨Z498,(R (R Z4342 u22 22) u112 112),Z498,Z498⟩,⟨Z1347,Z5974,Z1347,Z1347⟩,⟨(R (R u108 Z2270 108) u112 112),Z7043,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3323⟩,⟨⟨Z682,Z4540,Z682,Z682⟩,⟨Z1504,(R (R Z6220 u52 52) u116 116),Z1504,Z1504⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7269,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3539⟩,⟨⟨(R Z908 u22 22),(R (R Z4737 u8 8) u72 72),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1646,Z6598,Z1646,Z1646⟩,⟨(R u121 Z2935 121),(R (R Z7682 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z980 91),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6706,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2956 57),Z7773,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z190 u72 72),Z4086,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4903 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2067 57),Z6893,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u111 Z3247 111)⟩,⟨⟨Z560,Z4406,Z560,Z560⟩,⟨(R u91 Z1382 91),Z6058,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2455,Z7118,Z2455,Z2455⟩,Z3380⟩,⟨⟨(R u13 Z735 13),Z4606,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1544,Z6362,Z1544,Z1544⟩,⟨(R Z2800 u102 102),(R (R Z7449 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3888,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1026,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1026,Z1026⟩,⟨Z1788,Z6745,Z1788,Z1788⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z317,Z4148,Z317,Z317⟩,⟨Z1236,Z5342,Z1236,Z1236⟩,⟨(R u110 Z2150 110),Z6945,(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3277⟩,⟨⟨(R u108 Z600 108),Z4464,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1400 27),Z6103,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2551,Z7191,Z2551,Z2551⟩,Z3441⟩,⟨⟨Z787,(R Z4660 u112 112),Z787,Z787⟩,⟨(R u27 Z1571 27),(R (R Z6477 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u119 (R Z2856 u103 103) 119),Z7511,(R u119 (R Z2856 u103 103) 119),(R u119 (R Z2856 u103 103) 119)⟩,Z3663⟩⟩,⟨⟨⟨Z87,(R (R Z3996 u8 8) u72 72),Z87,Z87⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4838 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1848,Z6790,Z1848,Z1848⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z455 u77 77),(R Z4286 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5852 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u111 Z2209 111),Z7006,(R u111 Z2209 111),(R u111 Z2209 111)⟩,Z3303⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4512,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1447,Z6158,Z1447,Z1447⟩,⟨(R Z2589 u116 116),Z7238,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3508⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4710,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1617,(R (R Z6556 u52 52) u116 116),Z1617,Z1617⟩,⟨Z2901,Z7633,Z2901,Z2901⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4032 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1147,(R (R Z4864 u8 8) u72 72),Z1147,Z1147⟩,⟨(R (R (R (R u101 Z1904 101) u102 102) u103 103) u109 109),Z6845,(R (R (R (R u101 Z1904 101) u102 102) u103 103) u109 109),(R (R (R (R u101 Z1904 101) u102 102) u103 103) u109 109)⟩,(R u110 Z3194 110)⟩,⟨⟨Z507,(R Z4352 u22 22),Z507,Z507⟩,⟨Z1354,Z5994,Z1354,Z1354⟩,⟨(R (R u108 Z2275 108) u112 112),Z7052,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3331⟩,⟨⟨Z708,Z4548,Z708,Z708⟩,⟨Z1513,Z6293,Z1513,Z1513⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7291,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩,Z3547⟩,⟨⟨Z924,(R (R Z4745 u8 8) u72 72),Z924,Z924⟩,⟨Z1650,(R (R Z6615 u52 52) u116 116),Z1650,Z1650⟩,⟨(R u121 Z2940 121),Z7697,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3814,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,(R (R Z4756 u8 8) u72 72),Z934,Z934⟩,⟨Z1655,Z6626,Z1655,Z1655⟩,⟨(R u121 Z2945 121),(R (R Z7727 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z161,(R (R Z4042 u8 8) u72 72),Z161,Z161⟩,⟨Z1156,(R (R (R Z4885 u8 8) u72 72) u112 112),Z1156,Z1156⟩,⟨Z2019,(R (R Z6859 u52 52) u116 116),Z2019,Z2019⟩,(R u110 Z3201 110)⟩,⟨⟨Z512,(R Z4364 u22 22),Z512,Z512⟩,⟨(R u27 Z1364 27),(R (R Z6015 u52 52) u116 116),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R (R u110 (R (R Z2377 u102 102) u109 109) 110) u112 112),Z7073,(R (R u110 (R (R Z2377 u102 102) u109 109) 110) u112 112),(R (R u110 (R (R Z2377 u102 102) u109 109) 110) u112 112)⟩,Z3351⟩,⟨⟨(R u110 Z713 110),(R Z4562 u112 112),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1525 u22 22),Z6314,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2774 u38 38),Z7408,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,(R (R Z4789 u8 8) u72 72),Z1001,Z1001⟩,⟨(R Z1737 u38 38),Z6721,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2977 121),(R (R Z7812 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4102,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1219,(R Z5099 u22 22),Z1219,Z1219⟩,⟨(R u121 Z2093 121),Z6906,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3266⟩,⟨⟨Z576,Z4428,Z576,Z576⟩,⟨(R u91 Z1389 91),Z6067,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2488,(R (R Z7133 u52 52) u116 116),Z2488,Z2488⟩,Z3388⟩,⟨⟨Z758,(R Z4624 u112 112),Z758,Z758⟩,⟨Z1549,(R (R Z6386 u52 52) u116 116),Z1549,Z1549⟩,⟨(R u119 Z2833 119),Z7458,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3976 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u116 116),(R (R Z4815 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1813 u103 103),Z6754,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z326 u5 5),Z4210,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1248 u72 72),(R Z5461 u22 22),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2158 108),Z6973,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3282⟩,⟨⟨(R u108 Z607 108),Z4474,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1421 91),Z6124,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2562 u52 52),Z7199,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3463⟩,⟨⟨(R Z799 u8 8),(R Z4670 u112 112),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),Z6498,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2874,Z7523,Z2874,Z2874⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4004 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1136,(R (R Z4847 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1857,(R (R Z6802 u52 52) u116 116),Z1857,Z1857⟩,(R u121 Z3144 121)⟩,⟨⟨Z472,Z4312,Z472,Z472⟩,⟨Z1319,Z5955,Z1319,Z1319⟩,⟨(R u108 Z2257 108),(R (R Z7031 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3314 u112 112)⟩,⟨⟨Z671,Z4524,Z671,Z671⟩,⟨(R (R Z1494 u77 77) u85 85),Z6194,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2594,(R (R Z7253 u52 52) u116 116),Z2594,Z2594⟩,Z3515⟩,⟨⟨(R Z878 u85 85),Z4720,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1627,Z6572,Z1627,Z1627⟩,⟨(R u57 Z2921 57),(R (R Z7648 u52 52) u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z945 27),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1659,(R (R Z6690 u52 52) u116 116),Z1659,Z1659⟩,⟨(R u57 Z2949 57),(R (R Z7737 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z165,Z4054,Z165,Z165⟩,⟨Z1180,(R (R Z4890 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6880 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3206⟩,⟨⟨(R u27 Z524 27),Z4380,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1374 27),Z6028,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R u110 (R Z2381 u102 102) 110) u112 112),Z7081,(R (R u110 (R Z2381 u102 102) 110) u112 112),(R (R u110 (R Z2381 u102 102) 110) u112 112)⟩,Z3357⟩,⟨⟨(R Z718 u77 77),Z4582,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1535,(R (R Z6335 u52 52) u116 116),Z1535,Z1535⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7430 u52 52) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1012 u52 52),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1762,Z6730,Z1762,Z1762⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4118,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1226 u8 8),(R Z5210 u22 22),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2126,(R (R Z6913 u52 52) u116 116),Z2126,Z2126⟩,Z3270⟩,⟨⟨(R Z588 u44 44),(R Z4442 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1393 91),(R (R Z6086 u52 52) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),Z7144,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3415⟩,⟨⟨(R u111 Z770 111),Z4644,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1553,Z6450,Z1553,Z1553⟩,⟨(R u119 Z2839 119),Z7467,(R u119 Z2839 119),(R u119 Z2839 119)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3982 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u116 116),(R (R Z4825 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1818,Z6761,Z1818,Z1818⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z352 u103 103),(R Z4228 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1252 u72 72),Z5639,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2170,Z6983,Z2170,Z2170⟩,Z3289⟩,⟨⟨(R u108 Z611 108),(R Z4488 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1425 91),Z6135,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2574,Z7207,Z2574,Z2574⟩,Z3472⟩,⟨⟨Z815,Z4684,Z815,Z815⟩,⟨(R u91 Z1596 91),(R (R Z6520 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u119 Z2887 119),Z7536,(R u119 Z2887 119),(R u119 Z2887 119)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4012 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z4853 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1878 37),Z6826,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z3167⟩,⟨⟨Z481,(R Z4322 u22 22),Z481,Z481⟩,⟨Z1330,Z5970,Z1330,Z1330⟩,⟨(R u108 Z2264 108),Z7039,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3319⟩,⟨⟨(R u13 Z676 13),Z4534,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z6217 u52 52) u116 116),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R Z2644 u116 116),Z7262,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3522⟩,⟨⟨Z898,Z4730,Z898,Z898⟩,⟨Z1641,(R (R Z6588 u52 52) u116 116),Z1641,Z1641⟩,⟨(R u121 Z2932 121),Z7659,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),(R (R Z4778 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6698 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2953 57),(R (R Z7763 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z187,Z4074,Z187,Z187⟩,⟨(R u119 Z1184 119),(R (R Z4900 u8 8) u72 72),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6887,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R (R Z3237 u47 47) u55 55)⟩,⟨⟨(R u91 Z546 91),(R Z4394 u112 112),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),Z6042,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u111 (R (R Z2432 u103 103) u109 109) 111) u112 112),Z7109,(R (R u111 (R (R Z2432 u103 103) u109 109) 111) u112 112),(R (R u111 (R (R Z2432 u103 103) u109 109) 111) u112 112)⟩,Z3375⟩,⟨⟨(R u13 Z727 13),(R Z4594 u112 112),(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1541,Z6348,Z1541,Z1541⟩,⟨Z2792,Z7435,Z2792,Z2792⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1016,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1016,Z1016⟩,⟨Z1782,Z6737,Z1782,Z1782⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4138,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1231,(R Z5317 u22 22),Z1231,Z1231⟩,⟨(R u108 Z2145 108),Z6937,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3274⟩,⟨⟨(R u108 Z595 108),Z4454,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1397 27),Z6098,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2541,(R (R Z7167 u52 52) u116 116),Z2541,Z2541⟩,Z3434⟩,⟨⟨Z781,(R Z4654 u112 112),Z781,Z781⟩,⟨(R u27 Z1564 27),Z6461,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u119 Z2850 119),Z7503,(R u119 Z2850 119),(R u119 Z2850 119)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R (R Z4831 u8 8) u72 72) u112 112),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1831,Z6783,Z1831,Z1831⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z434 65),Z4260,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5751,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6998,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3297⟩,⟨⟨(R u13 Z628 13),Z4504,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u91 Z1429 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2586,(R (R Z7234 u52 52) u116 116),Z2586,Z2586⟩,Z3491⟩,⟨⟨(R (R Z828 u72 72) u112 112),Z4700,(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1608,(R (R Z6553 u52 52) u116 116),Z1608,Z1608⟩,⟨(R u119 Z2894 119),Z7545,(R u119 Z2894 119),(R u119 Z2894 119)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u85 85),(R (R Z4858 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6836,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u110 Z3187 110)⟩,⟨⟨Z501,(R (R Z4344 u22 22) u112 112),Z501,Z501⟩,⟨Z1350,Z5984,Z1350,Z1350⟩,⟨(R (R u108 Z2271 108) u112 112),Z7044,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3325⟩,⟨⟨Z683,Z4542,Z683,Z683⟩,⟨Z1506,Z6222,Z1506,Z1506⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7271,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩,Z3540⟩,⟨⟨(R Z909 u22 22),(R (R Z4739 u8 8) u72 72),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1647,Z6600,Z1647,Z1647⟩,⟨(R u121 Z2936 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R Z4785 u8 8) u72 72),Z985,Z985⟩,⟨Z1712,Z6713,Z1712,Z1712⟩,⟨(R u121 Z2973 121),Z7775,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z191,Z4090,Z191,Z191⟩,⟨Z1201,Z4904,Z1201,Z1201⟩,⟨(R u57 Z2070 57),(R (R Z6897 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u119 (R u111 Z3251 111) 119)⟩,⟨⟨Z565,Z4412,Z565,Z565⟩,⟨(R u91 Z1383 91),Z6060,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u47 47),Z7119,(R (R (R Z2456 u44 44) u46 46) u47 47),(R (R (R Z2456 u44 44) u46 46) u47 47)⟩,Z3382⟩,⟨⟨(R u13 Z738 13),Z4614,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1545,Z6366,Z1545,Z1545⟩,⟨(R Z2802 u102 102),Z7450,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3891,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,(R (R (R Z4811 u8 8) u22 22) u72 72),Z1027,Z1027⟩,⟨Z1789,Z6749,Z1789,Z1789⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4162 u112 112),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1238,(R Z5431 u22 22),Z1238,Z1238⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6949,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3278⟩,⟨⟨Z602,Z4466,Z602,Z602⟩,⟨(R u27 Z1401 27),Z6110,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2558,Z7192,Z2558,Z2558⟩,Z3443⟩,⟨⟨Z790,(R Z4662 u112 112),Z790,Z790⟩,⟨(R u27 Z1572 27),(R (R Z6478 u52 52) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u119 (R Z2857 u103 103) 119),Z7512,(R u119 (R Z2857 u103 103) 119),(R u119 (R Z2857 u103 103) 119)⟩,Z3666⟩⟩,⟨⟨⟨Z88,(R (R Z3998 u8 8) u72 72),Z88,Z88⟩,⟨Z1132,(R (R Z4839 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u108 Z1849 108),Z6792,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z3124 57)⟩,⟨⟨Z459,(R Z4288 u112 112),Z459,Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5858,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u111 Z2214 111),Z7008,(R u111 Z2214 111),(R u111 Z2214 111)⟩,Z3305⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4514,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨(R u21 Z1449 21),Z6166,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2590 u116 116),Z7239,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3509⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4712,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1620,Z6558,Z1620,Z1620⟩,⟨Z2905,Z7634,Z2905,Z2905⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4034 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R (R Z4869 u8 8) u72 72) u112 112),Z1148,Z1148⟩,⟨(R u37 Z1959 37),Z6848,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u110 Z3196 110)⟩,⟨⟨Z508,(R Z4354 u22 22),Z508,Z508⟩,⟨Z1355,Z5996,Z1355,Z1355⟩,⟨(R u37 (R u13 Z2294 13) 37),Z7068,(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,Z3333⟩,⟨⟨Z709,Z4550,Z709,Z709⟩,⟨Z1516,Z6294,Z1516,Z1516⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7399,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩,Z3550⟩,⟨⟨Z930,(R (R Z4747 u8 8) u72 72),Z930,Z930⟩,⟨Z1651,(R (R Z6616 u52 52) u116 116),Z1651,Z1651⟩,⟨(R u121 Z2941 121),(R (R Z7701 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32204 ok32204)
