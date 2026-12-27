import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s19978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307491728326696) (lf 57349) (lf 57349)) (node (lf 1044936279962468516) (lf 8486340039101441851438) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 16846135515) (lf 17114833147)) (node (node (lf 147336437276676) (lf 131954483134528) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564857) (lf 120955406614536) (lf 1564857) (lf 1564857)) (lf 15504023779) (lf 141304358904033)) (node (node (lf 101715094446217) (lf 8412426949922274918424) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341855) (lf 108861583835156) (lf 8523341855) (lf 8523341855)) (lf 132506789404873) (lf 3375413)) (node (node (lf 1297089471254331416) (lf 6862999530218191224862) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 909391) (lf 130857722298476) (lf 909391) (lf 909391)) (lf 9372026984762365821102) (lf 3473785))) (node (node (node (lf 1138823) (lf 900827139401121836) (lf 1138823) (lf 1138823)) (node (lf 3020201997) (lf 8265042170506912530496) (lf 3020201997) (lf 3020201997)) (lf 12839492374438441861148) (lf 14020088513050675347548)) (node (node (lf 7600842271574514024582) (lf 1144024269602144328) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639513) (lf 81373255860236) (lf 8120639513) (lf 8120639513)) (lf 134706081112293) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 7822131141761518780444) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140750441922744) (lf 122056126218266) (lf 140750441922744) (lf 140750441922744)) (lf 9150666052579048063144) (lf 3195211)) (node (node (lf 55528894275589) (lf 9150611968144450551838) (lf 55528894275589) (lf 55528894275589)) (node (lf 22549364814) (lf 130857722298476) (lf 22549364814) (lf 22549364814)) (lf 2056419) (lf 878288798956634136))) (node (node (node (lf 9463472261) (lf 1008913530592428078) (lf 9463472261) (lf 9463472261)) (node (lf 909359) (lf 1080989268317077576) (lf 909359) (lf 909359)) (lf 105784551419033653416149022) (lf 16980484317)) (node (node (lf 29138736029715) (lf 1135030260728823904) (lf 29138736029715) (lf 29138736029715)) (node (lf 137451705688218) (lf 122055186694156) (lf 137451705688218) (lf 137451705688218)) (lf 13208337187768711561254) (lf 3162383)) (node (node (lf 10537361549) (lf 1080958479038251036) (lf 10537361549) (lf 10537361549)) (node (lf 7896134315035445444742) (lf 120957285662756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846282987) (lf 3293533)) (node (node (lf 8412490009117514285188) (lf 8265096200508301541416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 121510330785941) (lf 16712114405) (lf 878294296783290396))) (node (node (node (lf 13355901063) (lf 1144021519816441908) (lf 13355901063) (lf 13355901063)) (node (lf 167130062766124) (lf 1080990369707769956) (lf 167130062766124) (lf 167130062766124)) (lf 1843297) (lf 70927023841377)) (node (node (lf 7822230220957885309060) (lf 138554572824700) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16980025517) (lf 129751902421006) (lf 16980025517) (lf 16980025517)) (lf 57731273498665) (lf 3277089)) (node (node (lf 122606218043535) (lf 8412724189696705167388) (lf 122606218043535) (lf 122606218043535)) (node (lf 745551) (lf 1900648) (lf 745551) (lf 745551)) (lf 1135039063399415980) (lf 3342701)) (node (node (lf 1384489) (lf 9150449846254446313516) (lf 1384489) (lf 1384489)) (lf 122060220809414) (lf 1693423836756508728) (lf 1144021518205829148)))) (node (node (node (node (lf 155655) (lf 1008898684836642856) (lf 155655) (lf 155655)) (node (lf 3959808045) (lf 1080981569990737966) (lf 3959808045) (lf 3959808045)) (lf 14967070875) (lf 17114816747)) (node (node (lf 10537246853) (lf 1135014321366990912) (lf 10537246853) (lf 10537246853)) (node (lf 1564823) (lf 130851011411976) (lf 1564823) (lf 1564823)) (lf 1876069) (lf 141304224751809)) (node (node (lf 101165338624136) (lf 1080956279746527256) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114341567) (lf 127553281785876) (lf 17114341567) (lf 17114341567)) (lf 128108608430249) (lf 3359031)) (node (node (lf 1335331) (lf 9150395795362336374814) (lf 1335331) (lf 1335331)) (node (lf 7449862223) (lf 129755660517446) (lf 7449862223) (lf 7449862223)) (lf 141303419363565) (lf 3219847))) (node (node (node (lf 1335435) (lf 1026927928967725100) (lf 1335435) (lf 1335435)) (node (lf 7315234853) (lf 9150593972437638709312) (lf 7315234853) (lf 7315234853)) (lf 139103053717661) (lf 17249050875)) (node (node (lf 1163404) (lf 1135023667417153620) (lf 1163404) (lf 1163404)) (node (lf 12953526441) (lf 90169349013516) (lf 12953526441) (lf 12953526441)) (lf 1099008067021611234) (lf 3383707)) (node (node (lf 1946378261) (lf 6420223628153316507676) (lf 1946378261) (lf 1946378261)) (node (lf 811075) (lf 140747824168986) (lf 811075) (lf 811075)) (lf 1925227) (lf 3178833)) (node (node (lf 88255274414894044227608580) (lf 6862972514117985091624) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 14430150867) (lf 2007157) (lf 837753102903230488))) (node (node (node (lf 11074117765) (lf 1116999921649516590) (lf 11074117765) (lf 11074117765)) (node (lf 131404458745999) (lf 9150620998433449492552) (lf 131404458745999) (lf 131404458745999)) (lf 123710025162911) (lf 14093889002893577404478)) (node (node (lf 46732801187861) (lf 1035953271707844708) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840493) (lf 140746884644876) (lf 12550840493) (lf 12550840493)) (lf 131407277777095) (lf 3293455)) (node (node (lf 121506572181645) (lf 9297942725255005323292) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646665) (lf 130852890460196) (lf 1646665) (lf 1646665)) (lf 68726792429613) (lf 3375461)) (node (node (lf 1368103) (lf 9150593959243499175976) (lf 1368103) (lf 1368103)) (lf 134154714497172) (lf 16980549845) (lf 878304192388087836))) (node (node (node (lf 9740205152082650513412) (lf 1035935129162006586) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1387172460663054372) (lf 76974940848136) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 794719) (lf 70927023611969)) (node (node (lf 10671562903) (lf 1144050654123114616) (lf 10671562903) (lf 10671562903)) (node (lf 1135012671697354924) (lf 120955809267726) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 66527500738633) (lf 3326245)) (node (node (lf 999903581552459926) (lf 9298167905236374257692) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1695939) (lf 122060555403356) (lf 1695939) (lf 1695939)) (lf 69826438291503) (lf 3309935)) (node (node (lf 57727112224777) (lf 1080973873275011116) (lf 57727112224777) (lf 57727112224777)) (lf 999917328870719638) (lf 1153058410180968632) (lf 878307491057238046)))) (node (node (node (node (lf 548883) (lf 1035935127954047016) (lf 548883) (lf 548883)) (node (lf 1342104577880981538) (lf 8264979113515059462196) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1810525) (lf 9372081034554964132026)) (node (node (lf 1171471) (lf 963880284506996808) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 120955406614536) (lf 4362543157) (lf 4362543157)) (lf 59930430971941) (lf 141303956250817)) (node (node (lf 32437673615379) (lf 8264979098121896673304) (lf 32437673615379) (lf 32437673615379)) (node (lf 12819226783) (lf 120956211920916) (lf 12819226783) (lf 12819226783)) (lf 136904835899593) (lf 3522871)) (node (node (lf 15235063971) (lf 8265096195010743402526) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 8781650087062056714310) (lf 16040714439) (lf 16040714439)) (lf 140753663541484) (lf 3441021))) (node (node (node (lf 1597603) (lf 1116999921515298860) (lf 1597603) (lf 1597603)) (node (lf 15906218149) (lf 9372062987713613070400) (lf 15906218149) (lf 15906218149)) (lf 1135028616763703452) (lf 141304224719085)) (node (node (lf 1812111379) (lf 1135024766928781398) (lf 1812111379) (lf 1812111379)) (node (lf 16711622825) (lf 122055186694156) (lf 16711622825) (lf 16711622825)) (lf 1099008067021611172) (lf 3293449)) (node (node (lf 51129237069845) (lf 8264898035527627112476) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 108862657576996) (lf 1630279) (lf 1630279)) (lf 8255299691) (lf 3293521)) (node (node (lf 99517413531813) (lf 9150449844055423057960) (lf 99517413531813) (lf 99517413531813)) (lf 14698569875) (lf 8121131061) (lf 954870333587488792))) (node (node (node (lf 4764803079) (lf 878307492533633076) (lf 4764803079) (lf 4764803079)) (node (lf 130854635823246) (lf 9372062992111659581512) (lf 130854635823246) (lf 130854635823246)) (lf 122610245099679) (lf 141304358887647)) (node (node (lf 117108525703317) (lf 1135032463510175844) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980074653) (lf 84671925010446) (lf 16980074653) (lf 16980074653)) (lf 1071984270166999238) (lf 3375385)) (node (node (lf 1302559) (lf 8264979100320919928860) (lf 1302559) (lf 1302559)) (node (lf 7047028745) (lf 120959567364166) (lf 7047028745) (lf 7047028745)) (lf 1639378441399468076) (lf 3408231)) (node (node (lf 11342766243) (lf 1080989266169593896) (lf 11342766243) (lf 11342766243)) (lf 52232641470535) (lf 16443416757) (lf 954870333855924252))) (node (node (node (lf 13490135177) (lf 900827140743299136) (lf 13490135177) (lf 13490135177)) (node (lf 134702591025317) (lf 84671522357256) (lf 134702591025317) (lf 134702591025317)) (lf 1056865) (lf 70926620958785)) (node (node (lf 14429642887) (lf 6641530511643681980440) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671294636188) (lf 130851414065166) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 13282128667113555558440) (lf 3162411)) (node (node (lf 6509813789) (lf 9150620974244193681436) (lf 6509813789) (lf 6509813789)) (node (lf 1794243) (lf 140752253354076) (lf 1794243) (lf 1794243)) (lf 140203907735783) (lf 3391859)) (node (node (lf 92919941079177) (lf 1080987067414741036) (lf 92919941079177) (lf 92919941079177)) (lf 8255152219) (lf 2056315) (lf 131954482855966)))) (node (node (node (node (lf 1138821) (lf 1144021519011135528) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8486511182484352008250) (lf 1417261) (lf 1417261)) (lf 53332555767837) (lf 68727329366109)) (node (node (lf 1216014783430770703) (lf 131954818703432) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4362543145) (lf 8560289124092278980616) (lf 4362543145) (lf 4362543145)) (lf 13134604255219359170596) (lf 9482770506747171569856)) (node (node (lf 10404369013426501156891) (lf 8486511163792654336024) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 532543) (lf 90170288537626) (lf 532543) (lf 532543)) (lf 136905372803241) (lf 3547567)) (node (node (lf 29140078370853) (lf 1080987066475216926) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040714383) (lf 127558113624156) (lf 16040714383) (lf 16040714383)) (lf 1666398940121808978) (lf 3383707))) (node (node (node (lf 2483101701) (lf 878304193596047406) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 9150593976835685220424) (lf 1433647) (lf 1433647)) (lf 69825498701911) (lf 17249050845)) (node (node (lf 14161207443) (lf 131956428505155) (lf 14161207443) (lf 14161207443)) (node (lf 4228341787) (lf 140746884644876) (lf 4228341787) (lf 4228341787)) (lf 57731273252903) (lf 3244301)) (node (node (lf 51129237020685) (lf 9150341751067296202780) (lf 51129237020685) (lf 51129237020685)) (node (lf 56629748359175) (lf 129753378816036) (lf 56629748359175) (lf 56629748359175)) (lf 16040960235) (lf 3408215)) (node (node (lf 125906229502117) (lf 8486403086197690269736) (lf 125906229502117) (lf 125906229502117)) (lf 64327672045589) (lf 7852564565) (lf 1116999920173121560))) (node (node (node (lf 13355786375) (lf 131953475477556) (lf 13355786375) (lf 13355786375)) (node (lf 4362461225) (lf 1135039062526099552) (lf 4362461225) (lf 4362461225)) (lf 9371954918371161194702) (lf 1153061708313116862)) (node (node (lf 7822122132367603810436) (lf 1135033563021803622) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953428125) (lf 108861181181966) (lf 12953428125) (lf 12953428125)) (lf 1071983720075411622) (lf 3195163)) (node (node (lf 6375596047) (lf 9297996768450533867548) (lf 6375596047) (lf 6375596047)) (node (lf 127556839325832) (lf 130855172161606) (lf 127556839325832) (lf 127556839325832)) (lf 139104396091565) (lf 3309929)) (node (node (lf 15503515811) (lf 1117024660258488360) (lf 15503515811) (lf 15503515811)) (lf 1540282755446259734) (lf 1693423836756607080) (lf 1035935127148740636))) (node (node (node (lf 1155211) (lf 1008913531800387648) (lf 1155211) (lf 1155211)) (node (lf 466983) (lf 90169080578056) (lf 466983) (lf 466983)) (lf 140752589668572) (lf 141304359002305)) (node (node (lf 1677893641) (lf 6198817661073102192664) (lf 1677893641) (lf 1677893641)) (node (lf 4228341791) (lf 90169885884436) (lf 4228341791) (lf 4228341791)) (lf 136904835916005) (lf 3178801)) (node (node (lf 4362313753) (lf 6862945487022662680606) (lf 4362313753) (lf 4362313753)) (node (lf 1925259) (lf 140752387571806) (lf 1925259) (lf 1925259)) (lf 140203773452463) (lf 3375481)) (node (node (lf 128105521160357) (lf 1144046258291195948) (lf 128105521160357) (lf 128105521160357)) (lf 6376087579) (lf 8389615675) (lf 878296496611885096))))) (node (node (node (node (node (lf 155653) (lf 900827139132686376) (lf 155653) (lf 155653)) (node (lf 1044928033423917192) (lf 9150422825756193669166) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14832853147) (lf 16980599019)) (node (node (lf 147337511018500) (lf 1116998270033264704) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515687) (lf 122054918258696) (lf 1515687) (lf 1515687)) (lf 15504007331) (lf 141304358904001)) (node (node (lf 828746454143238280) (lf 8486213926217247342616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575611) (lf 1212436) (lf 12953575611) (lf 12953575611)) (lf 132506789404841) (lf 3391797)) (node (node (lf 1297089473536049180) (lf 8264952079822667284510) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 647183) (lf 140753461313646) (lf 647183) (lf 647183)) (lf 9372026984762097385646) (lf 3506553))) (node (node (node (lf 1204359) (lf 954870334929666092) (lf 1204359) (lf 1204359)) (node (lf 7315234853) (lf 9150485886046581620800) (lf 7315234853) (lf 7315234853)) (lf 139103322218709) (lf 14020102025498824900700)) (node (node (lf 9597722761) (lf 1008922877850550356) (lf 9597722761) (lf 9597722761)) (node (lf 12953526453) (lf 84671790792716) (lf 12953526453) (lf 12953526453)) (lf 130307766132901) (lf 3326211)) (node (node (lf 8043618171440365453450) (lf 7895918118056491204636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 127553684439066) (lf 1597507) (lf 1597507)) (lf 8855486620552901755048) (lf 3244363)) (node (node (lf 88255274414894044227608610) (lf 9150620975343705309214) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 22549364808) (lf 9445732885811436437596) (lf 22549364808) (lf 22549364808)) (lf 2056403) (lf 878294296514854936))) (node (node (node (lf 10000343173) (lf 1035935128356700206) (lf 10000343173) (lf 10000343173)) (node (lf 7449468943) (lf 9150611991234194735176) (lf 7449468943) (lf 7449468943)) (lf 105785658228184424664121374) (lf 9445872513900345131228)) (node (node (lf 29139004497941) (lf 1135030264486920288) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953542837) (lf 127552744914956) (lf 12953542837) (lf 12953542837)) (lf 13208364209916567142438) (lf 3211535)) (node (node (lf 121506572230797) (lf 6862972507520915324956) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 122056797306916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613) (lf 3342685)) (node (node (lf 8412526037914533249156) (lf 9298113868637915480104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 134705007206549) (lf 16712114389) (lf 878296495806578716))) (node (node (node (lf 13356032135) (lf 878307492936286266) (lf 13356032135) (lf 13356032135)) (node (lf 167130062766120) (lf 9150621013826612281444) (lf 167130062766120) (lf 167130062766120)) (lf 6510338141) (lf 70927023841345)) (node (node (lf 2080579607) (lf 139654084452478) (lf 2080579607) (lf 2080579607)) (node (lf 16980025501) (lf 130851414065166) (lf 16980025501) (lf 16980025501)) (lf 66527500755017) (lf 3326241)) (node (node (lf 122608365592719) (lf 8486511165991677591580) (lf 122608365592719) (lf 122608365592719)) (node (lf 876623) (lf 1933420) (lf 876623) (lf 876623)) (lf 1135037413930598572) (lf 3162479)) (node (node (lf 7046766631) (lf 9298023798844391161900) (lf 7046766631) (lf 7046766631)) (lf 122060220809366) (lf 141303956283625) (lf 878294296917508126)))) (node (node (node (node (lf 286727) (lf 1008898681950724136) (lf 286727) (lf 286727)) (node (lf 7181033517) (lf 9150593962542034059310) (lf 7181033517) (lf 7181033517)) (lf 14698569883) (lf 17114816731)) (node (node (lf 11610988677) (lf 1144019867797536832) (lf 11610988677) (lf 11610988677)) (node (lf 1368215) (lf 140746616209416) (lf 1368215) (lf 1368215)) (lf 59930430972003) (lf 141304224686305)) (node (node (lf 1269787) (lf 6862999526919656341528) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 129752305074196) (lf 12819325103) (lf 12819325103)) (lf 136905372803301) (lf 3408183)) (node (node (lf 303139) (lf 8264979101420431556638) (lf 303139) (lf 303139)) (node (lf 6375989263) (lf 130855172161606) (lf 6375989263) (lf 6375989263)) (lf 141303419363561) (lf 3375485))) (node (node (node (lf 1597579) (lf 1035935128222482476) (lf 1597579) (lf 1597579)) (node (lf 7315234829) (lf 9298167925027583557696) (lf 7315234829) (lf 7315234829)) (lf 1135030266232520916) (lf 139105067180253)) (node (node (lf 1163400) (lf 1144030866671910996) (lf 1163400) (lf 1163400)) (node (lf 12953526425) (lf 108861046964236) (lf 12953526425) (lf 12953526425)) (lf 1062977070778040484) (lf 3178761)) (node (node (lf 1946378253) (lf 6862945485923151052828) (lf 1946378253) (lf 1946378253)) (node (lf 1630403) (lf 122056126218266) (lf 1630403) (lf 1630403)) (lf 7449976939) (lf 3211601)) (node (node (lf 125905424130211) (lf 8264979106917989695528) (lf 125905424130211) (lf 125905424130211)) (lf 14698586323) (lf 8389599349) (lf 878304192119652376))) (node (node (node (lf 11074183301) (lf 1135014320159031342) (lf 11074183301) (lf 11074183301)) (node (lf 104465350049934) (lf 9371981927318366765128) (lf 104465350049934) (lf 104465350049934)) (lf 140202833862863) (lf 14093889002893577273406)) (node (node (lf 83417800140907063963435012) (lf 131956696973379) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840477) (lf 8191345237617185357836) (lf 12550840477) (lf 12550840477)) (lf 131407277777063) (lf 3326223)) (node (node (lf 14832345237) (lf 6862999529118679597084) (lf 14832345237) (lf 14832345237)) (node (lf 7047028807) (lf 9445723847825856102436) (lf 7047028807) (lf 7047028807)) (lf 1639378441399517284) (lf 3391845)) (node (node (lf 3154452519) (lf 9298167911833444024360) (lf 3154452519) (lf 3154452519)) (lf 1098999269653364884) (lf 16980549813) (lf 878307490923020316))) (node (node (node (lf 9740205152083657170950) (lf 131954483085370) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1387172460663054356) (lf 81372987424776) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 8657838173) (lf 70926889590881)) (node (node (lf 14429659287) (lf 1144050657881211000) (lf 14429659287) (lf 14429659287)) (node (lf 1135012671697354908) (lf 122055320911886) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 66527500738601) (lf 3375401)) (node (node (lf 999903581552459918) (lf 9371954881531346681884) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1794255) (lf 127558113624156) (lf 1794255) (lf 1794255)) (lf 13503516619794991923246) (lf 3342703)) (node (node (lf 7046897705) (lf 9150485875051465343020) (lf 7046897705) (lf 7046897705)) (lf 1794139) (lf 140754200461496) (lf 900827138461597726)))) (node (node (node (node (lf 548899) (lf 131954482937896) (lf 548899) (lf 548899)) (node (lf 1342130966160048162) (lf 9150422829054728552500) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 68725718605909) (lf 2072701)) (node (node (lf 1215997190170861574) (lf 1008916280780783688) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 3825639465) (lf 129751499767816) (lf 3825639465) (lf 3825639465)) (lf 64328745918501) (lf 141303956119745)) (node (node (lf 50031738740763) (lf 9150422813661565763608) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 130851816718356) (lf 17114325167) (lf 17114325167)) (lf 136904835899561) (lf 3359035)) (node (node (lf 124255955353763) (lf 8265105202209998159902) (lf 124255955353763) (lf 124255955353763)) (node (lf 13893165199) (lf 9445732873716808532038) (lf 13893165199) (lf 13893165199)) (lf 140753663541480) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 1135014320024813612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 9372081002112122585152) (lf 130303739076749) (lf 130303739076749)) (lf 1135030266232471708) (lf 17249050869)) (node (node (lf 10134659219) (lf 1144031966183538774) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 127552744914956) (lf 16711622809) (lf 16711622809)) (lf 1892455) (lf 3326217)) (node (node (lf 1946329101) (lf 8412471988117571960860) (lf 1946329101) (lf 1946329101)) (node (lf 56630151028807) (lf 1343524) (lf 56630151028807) (lf 56630151028807)) (lf 909419) (lf 3342673)) (node (node (lf 125905692598437) (lf 9371810772940340330536) (lf 125905692598437) (lf 125905692598437)) (lf 8043744303020015894674) (lf 8389566565) (lf 1008913529116033048))) (node (node (node (lf 4764852231) (lf 900827139937992756) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 9372081006510169096264) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 140202699612319) (lf 140204578824415)) (node (node (lf 117110136316053) (lf 1144039662764933220) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953493677) (lf 84671925010446) (lf 12953493677) (lf 12953493677)) (lf 1071984270166999206) (lf 3408153)) (node (node (lf 2080595991) (lf 8412553052910864777244) (lf 2080595991) (lf 2080595991)) (node (lf 128106595147913) (lf 122059079008326) (lf 128106595147913) (lf 128106595147913)) (lf 139104127639781) (lf 3424615)) (node (node (lf 11745435815) (lf 9150611973642008690728) (lf 11745435815) (lf 11745435815)) (lf 52232641372183) (lf 9298276040562678857908) (lf 963877533110681628))) (node (node (node (lf 13490266249) (lf 954870336271843392) (lf 13490266249) (lf 13490266249)) (node (lf 12148056213) (lf 84671522357256) (lf 12148056213) (lf 12148056213)) (lf 141302345490653) (lf 141304359002361)) (node (node (lf 7895918115861830975622) (lf 6862891440528599253016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592315) (lf 84672327663636) (lf 4362592315) (lf 4362592315)) (lf 13282196222757367775272) (lf 3195179)) (node (node (lf 4362330137) (lf 9298275991627431346204) (lf 4362330137) (lf 4362330137)) (node (lf 1925315) (lf 127558247841886) (lf 1925315) (lf 1925315)) (lf 132507192058031) (lf 3424627)) (node (node (lf 128104447402149) (lf 9150593961442522431532) (lf 128104447402149) (lf 128104447402149)) (lf 6241869851) (lf 8523849851) (lf 1116999920575774750)))) (node (node (node (node (lf 1204357) (lf 878297596391964716) (lf 1204357) (lf 1204357)) (node (lf 368677) (lf 9150593969139103825978) (lf 368677) (lf 368677)) (lf 68725987057693) (lf 114852675792889672658419804)) (node (node (lf 10671480967) (lf 1117002671837872200) (lf 10671480967) (lf 10671480967)) (node (lf 4362543129) (lf 8781695088973470040072) (lf 4362543129) (lf 4362543129)) (lf 130307766132963) (lf 9482770504547611443392)) (node (node (lf 10404369013426366930962) (lf 1080987066072563736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 532537) (lf 108861986488346) (lf 532537) (lf 532537)) (lf 132506789159081) (lf 3162439)) (node (node (lf 55528357437477) (lf 9150593953745941037086) (lf 55528357437477) (lf 55528357437477)) (node (lf 184724396556360) (lf 129757136912476) (lf 184724396556360) (lf 184724396556360)) (lf 2056437) (lf 3408255))) (node (node (node (lf 1409392645) (lf 878307492130979886) (lf 1409392645) (lf 1409392645)) (node (lf 385063) (lf 9298167929425630068808) (lf 385063) (lf 385063)) (lf 69825498701855) (lf 139104664527069)) (node (node (lf 14161240211) (lf 131956429316192) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357364863002) (lf 108861046964236) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 61029808365639) (lf 3260685)) (node (node (lf 86322065875085) (lf 9297915703657241051164) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 130852890460196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906726115) (lf 3424599)) (node (node (lf 125906229436549) (lf 1080973873006575656) (lf 125906229436549) (lf 125906229436549)) (lf 1531287651155091538) (lf 7852564533) (lf 1135014318682636312))) (node (node (node (lf 10134610055) (lf 131954483036212) (lf 10134610055) (lf 10134610055)) (node (lf 4362444841) (lf 9298276029010826690656) (lf 4362444841) (lf 4362444841)) (lf 8265145767599913156766) (lf 1148555359906676926)) (node (node (lf 7822230220957885309074) (lf 1144040762276560998) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16980123821) (lf 1163278) (lf 16980123821) (lf 16980123821)) (lf 1908841) (lf 3277083)) (node (node (lf 87421577519247) (lf 8265006121918684200988) (lf 87421577519247) (lf 87421577519247)) (node (lf 127556839325832) (lf 140750776959046) (lf 127556839325832) (lf 127556839325832)) (lf 139104127590573) (lf 3178861)) (node (node (lf 15503581351) (lf 9298275998224501112872) (lf 15503581351) (lf 15503581351)) (lf 122609976631495) (lf 13872528070710125199416) (lf 131954482839580))) (node (node (node (lf 1171595) (lf 1026927930309902400) (lf 1171595) (lf 1171595)) (node (lf 466967) (lf 8117306057544056471560) (lf 466967) (lf 466967)) (lf 17181712606) (lf 141304358969585)) (node (node (lf 3825410057) (lf 6641539518842936737816) (lf 3825410057) (lf 3825410057)) (node (lf 8523341883) (lf 90169885884436) (lf 8523341883) (lf 8523341883)) (lf 128108608659657) (lf 3211569)) (node (node (lf 6509797401) (lf 8264898036627138740254) (lf 6509797401) (lf 6509797401)) (node (lf 1053962173398139018) (lf 129757942218856) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 9372026984762366017742) (lf 3408249)) (node (node (lf 128104447385737) (lf 9298276000423524368428) (lf 128104447385737) (lf 128104447385737)) (lf 6107586587) (lf 8523833403) (lf 878297596123529256))))) (node (node (node (node (node (lf 286725) (lf 954870334661230632) (lf 286725) (lf 286725)) (node (lf 1044936279962468488) (lf 8265042160611307880494) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14967070931) (lf 16980599003)) (node (node (lf 147337511141389) (lf 1116999922857476160) (lf 147337511141389) (lf 147337511141389)) (node (lf 1515671) (lf 127552476479496) (lf 1515671) (lf 1515671)) (lf 15772442787) (lf 141304224751857)) (node (node (lf 84122707067016) (lf 6346436649659320827928) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575599) (lf 120956211920916) (lf 12953575599) (lf 12953575599)) (lf 136904835915977) (lf 3473717)) (node (node (lf 1297089473536049176) (lf 8412526032412612132894) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 7449731143) (lf 120959567364166) (lf 7449731143) (lf 7449731143)) (lf 9372022478413690945710) (lf 3539321))) (node (node (node (lf 1335431) (lf 1008900883859898412) (lf 1335431) (lf 1335431)) (node (lf 7315234829) (lf 9371846814931498893376) (lf 7315234829) (lf 7315234829)) (lf 123709890928797) (lf 141304224768237)) (node (node (lf 9530605704) (lf 131955624009812) (lf 9530605704) (lf 9530605704)) (node (lf 12416622761) (lf 8117261023746805940236) (lf 12416622761) (lf 12416622761)) (lf 134705812644005) (lf 3514795)) (node (node (lf 8043618172539877081226) (lf 8412426952121298173980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 581699) (lf 129752707727386) (lf 581699) (lf 581699)) (lf 9150634525732254580904) (lf 3293515)) (node (node (lf 88255274378863047984037892) (lf 7379472340983537303592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5839167571) (lf 1859795) (lf 878296495538143256))) (node (node (node (lf 11074084997) (lf 131953072824366) (lf 11074084997) (lf 11074084997)) (node (lf 7449468943) (lf 9371972920119112007752) (lf 7449468943) (lf 7449468943)) (lf 140202833862875) (lf 2089087)) (node (node (lf 46731190542357) (lf 1144037459983581280) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953542829) (lf 129751768203276) (lf 12953542829) (lf 12953542829)) (lf 13208364209366475784230) (lf 3244303)) (node (node (lf 14832345243) (lf 7822203199355556839452) (lf 14832345243) (lf 14832345243)) (node (lf 8486466154191170060422) (lf 127554355527716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792478821) (lf 3162463)) (node (node (lf 8412526040113556504708) (lf 8486511172588747358248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 134155184283858) (lf 16712114357) (lf 878297595318222876))) (node (node (node (lf 1122313) (lf 900827140340645946) (lf 1122313) (lf 1122313)) (node (lf 167130062749736) (lf 1117024664285020260) (lf 167130062749736) (lf 167130062749736)) (lf 6510338141) (lf 70927023808609)) (node (node (lf 5838675991) (lf 1135043454868357240) (lf 5838675991) (lf 5838675991)) (node (lf 16979959965) (lf 140747018862606) (lf 16979959965) (lf 16979959965)) (lf 66527500754985) (lf 3195173)) (node (node (lf 855771350710796430) (lf 1080987066340999196) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 876635) (lf 1949806) (lf 876635) (lf 876635)) (lf 1135039063399366828) (lf 3211631)) (node (node (lf 2751766537) (lf 9371810775139363586092) (lf 2751766537) (lf 2751766537)) (lf 118211594469526) (lf 141303956185273) (lf 878297595452440606)))) (node (node (node (node (lf 548871) (lf 1008913530189774888) (lf 548871) (lf 548871)) (node (lf 7181131821) (lf 9298167915131978907694) (lf 7181131821) (lf 7181131821)) (lf 16846119067) (lf 17114816699)) (node (node (lf 11611119757) (lf 1144021520621748288) (lf 11611119757) (lf 11611119757)) (node (lf 104465954029718) (lf 108860778528776) (lf 104465954029718) (lf 104465954029718)) (lf 59930162520101) (lf 141304224686273)) (node (node (lf 32437673631771) (lf 7896017195049270280216) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 130851816718356) (lf 12819325087) (lf 12819325087)) (lf 132506789388489) (lf 3424567)) (node (node (lf 319523) (lf 8486340030305348829214) (lf 319523) (lf 319523)) (node (lf 7449731087) (lf 8560280150977884684358) (lf 7449731087) (lf 7449731087)) (lf 141303419347177) (lf 3391869))) (node (node (node (lf 1335443) (lf 131952938606636) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 9371954901322555981888) (lf 59926403915789) (lf 59926403915789)) (lf 1008927827197329564) (lf 16980599021)) (node (node (lf 1147016) (lf 131955758227542) (lf 1147016) (lf 1147016)) (node (lf 16711688377) (lf 1146892) (lf 16711688377) (lf 16711688377)) (lf 1099005867797004452) (lf 3211529)) (node (node (lf 6241361947) (lf 7379454319987958022172) (lf 6241361947) (lf 6241361947)) (node (lf 1728707) (lf 127553684439066) (lf 1728707) (lf 1728707)) (lf 7315742819) (lf 3244369)) (node (node (lf 125905692565667) (lf 8486340035802906968104) (lf 125905692565667) (lf 125905692565667)) (lf 14698602707) (lf 8121131109) (lf 878307490654584856))) (node (node (node (lf 1105927) (lf 1144021519413788718) (lf 1105927) (lf 1105927)) (node (lf 130854635823270) (lf 1117024662405972040) (lf 130854635823270) (lf 130854635823270)) (lf 140202833862815) (lf 141304358985967)) (node (node (lf 83418980840616371454885892) (lf 131956697751652) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550774941) (lf 81373390077966) (lf 12550774941) (lf 12550774941)) (lf 131407143526599) (lf 3195157)) (node (node (lf 14832345229) (lf 8486313007608072929308) (lf 14832345229) (lf 14832345229)) (node (lf 4899528713) (lf 8707863092075386617892) (lf 4899528713) (lf 4899528713)) (lf 1639370194860933164) (lf 3457381)) (node (node (lf 6912548903) (lf 9371954888128416448552) (lf 6912548903) (lf 6912548903)) (lf 134155184283796) (lf 16443547861) (lf 900805696709787676))) (node (node (node (lf 9740205152083657170948) (lf 1116994971498381370) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416622757) (lf 81372987424776) (lf 12416622757) (lf 12416622757)) (lf 794717) (lf 70926889590849)) (node (node (lf 14429642899) (lf 1144052856904466556) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671697289372) (lf 127552879132686) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 57731139051561) (lf 3457321)) (node (node (lf 999903581552427150) (lf 8486529180390187106332) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1925327) (lf 129757136912476) (lf 1925327) (lf 1925327)) (lf 13503584176538449985582) (lf 3482023)) (node (node (lf 7046766601) (lf 9371846803936382615596) (lf 7046766601) (lf 7046766601)) (lf 6376104027) (lf 136905574121656) (lf 1008913529518686238)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116999921246863400) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966965370924) (lf 9371846808334429126708) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 68725718605853) (lf 68727732019293)) (node (node (lf 1216014782356905990) (lf 1026930679290298440) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 3825639449) (lf 130851011411976) (lf 3825639449) (lf 3825639449)) (lf 13134604257418583777378) (lf 141303419248833)) (node (node (lf 10404224882845128286226) (lf 9371846792941266337816) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 17114325151) (lf 140747421515796) (lf 17114325151) (lf 17114325151)) (lf 128108474212521) (lf 3522875)) (node (node (lf 1351717) (lf 8412724190796216795166) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 9445777909713082318918) (lf 16040845519) (lf 16040845519)) (lf 140753663525096) (lf 3539325))) (node (node (node (lf 872488965) (lf 1144021519279570988) (lf 872488965) (lf 872488965)) (node (lf 15906218125) (lf 9371900862525073948744) (lf 15906218125) (lf 15906218125)) (lf 1826911) (lf 141304224653533)) (node (node (lf 10403094675) (lf 1035951072684589152) (lf 10403094675) (lf 10403094675)) (node (lf 9150449853405299277976) (lf 129751768203276) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 57731273482311) (lf 3178765)) (node (node (lf 6241361941) (lf 8486258964412544385052) (lf 6241361941) (lf 6241361941)) (node (lf 56630687899719) (lf 120957285662756) (lf 56630687899719) (lf 56630687899719)) (lf 876643) (lf 3391829)) (node (node (lf 125906229469349) (lf 8265042157312772997160) (lf 125906229469349) (lf 125906229469349)) (lf 1744981) (lf 8389566549) (lf 1035935126880305176))) (node (node (node (lf 4764917767) (lf 954870335466537012) (lf 4764917767) (lf 4764917767)) (node (lf 3154485289) (lf 9150612004428334268512) (lf 3154485289) (lf 3154485289)) (lf 140202699579551) (lf 1153061709118554302)) (node (node (lf 117110136283269) (lf 131956831969382) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953493661) (lf 90169483231246) (lf 12953493661) (lf 12953493661)) (lf 1044962122311188646) (lf 3490073)) (node (node (lf 2080595983) (lf 8486340029205837201436) (lf 2080595983) (lf 2080595983)) (node (lf 15570903238) (lf 127556637229126) (lf 15570903238) (lf 15570903238)) (lf 139104396091621) (lf 3457383)) (node (node (lf 11342766215) (lf 1080990365681238056) (lf 11342766215) (lf 11342766215)) (lf 1540282755446358038) (lf 2039929) (lf 1008913529384468508))) (node (node (node (lf 110512261243017) (lf 963877535526600768) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443154597) (lf 8559982879317617229832) (lf 16443154597) (lf 16443154597)) (lf 140752589668572) (lf 141304359002353)) (node (node (lf 1253401) (lf 8412417942723020161048) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 84672327663636) (lf 8523358271) (lf 8523358271)) (lf 13282196222757233557544) (lf 3309867)) (node (node (lf 6509813785) (lf 9372062967922403770396) (lf 6509813785) (lf 6509813785)) (node (lf 1925339) (lf 129757271130206) (lf 1925339) (lf 1925339)) (lf 140203907735759) (lf 3539315)) (node (node (lf 128104447402121) (lf 9298167914032467279916) (lf 128104447402121) (lf 128104447402121)) (lf 6376087635) (lf 8389615723) (lf 1135014319085289502)))) (node (node (node (node (lf 1335429) (lf 878300894926897196) (lf 1335429) (lf 1335429)) (node (lf 368653) (lf 9150620990736868098106) (lf 368653) (lf 368653)) (lf 68725718556701) (lf 14020102025499227619436)) (node (node (lf 11745353871) (lf 1135017070347386952) (lf 11745353871) (lf 11745353871)) (node (lf 8120705081) (lf 78074720927756) (lf 8120705081) (lf 8120705081)) (lf 128108474425509) (lf 9482761497348356702400)) (node (node (lf 6862900449933387776138) (lf 6641539521041959993372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1056833) (lf 1261594) (lf 1056833) (lf 1056833)) (lf 136904835670185) (lf 3227975)) (node (node (lf 55528894308389) (lf 9298167906335885885470) (lf 55528894308389) (lf 55528894308389)) (node (lf 184724396556360) (lf 140752253354076) (lf 184724396556360) (lf 184724396556360)) (lf 2007267) (lf 3441023))) (node (node (node (lf 2483134469) (lf 900827139535339566) (lf 2483134469) (lf 2483134469)) (node (lf 516143) (lf 9371954905720602493000) (lf 516143) (lf 516143)) (lf 69825364451415) (lf 16980549869)) (node (node (lf 945840594210685075) (lf 1117015862219309152) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16845889723) (lf 8560181039900245147660) (lf 16845889723) (lf 16845889723)) (lf 61029808136231) (lf 3293453)) (node (node (lf 10537361557) (lf 9371702679952213475356) (lf 10537361557) (lf 10537361557)) (node (lf 98531217785703672605851654) (lf 140748495257636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16846266603) (lf 3195229)) (node (node (lf 6641602578041397330052) (lf 9150485872852442087464) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12544308438262509879316) (lf 7852433461) (lf 1144021517937393688))) (node (node (node (lf 11208351879) (lf 1116999922052169780) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474180087848) (lf 9372063005305799114848) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 9371954918371161129118) (lf 2105473)) (node (node (lf 7822230218758660702340) (lf 136355549110392) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980123805) (lf 120955809267726) (lf 16980123805) (lf 16980123805)) (lf 66527500755045) (lf 3178785)) (node (node (lf 105014032031887) (lf 9371846795140289593372) (lf 105014032031887) (lf 105014032031887)) (node (lf 127556839325832) (lf 1802332) (lf 127556839325832) (lf 127556839325832)) (lf 1135039063399416036) (lf 3195245)) (node (node (lf 15503515783) (lf 9372080988917983051816) (lf 15503515783) (lf 15503515783)) (lf 118211661586583) (lf 1693423836756607032) (lf 1116999920441557020))) (node (node (node (lf 1269899) (lf 1035935129564659776) (lf 1269899) (lf 1269899)) (node (lf 516135) (lf 108860778528776) (lf 516135) (lf 516135)) (lf 17181712604) (lf 141304358969569)) (node (node (lf 10330428896601853558792) (lf 6862900447727854010392) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228243487) (lf 8117306064141126238228) (lf 4228243487) (lf 4228243487)) (lf 128108608659625) (lf 3309873)) (node (node (lf 6510092317) (lf 9150341752166807830558) (lf 6510092317) (lf 6510092317)) (node (lf 647239) (lf 130857453863016) (lf 647239) (lf 647239)) (lf 9372026984762366017710) (lf 3424633)) (node (node (lf 128105521160329) (lf 9372062976718496792620) (lf 128105521160329) (lf 128105521160329)) (lf 14967087323) (lf 8255266875) (lf 878300894658461736))))) (node (node (node (node (node (lf 548869) (lf 963877533915988008) (lf 548869) (lf 548869)) (node (lf 1044936279962452104) (lf 9371846805035894243374) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 16846151899) (lf 16980598971)) (node (node (lf 1206988891270258692) (lf 1135012668542779456) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564839) (lf 129751499767816) (lf 1564839) (lf 1564839)) (lf 8634112179769926238370) (lf 141304224751841)) (node (node (lf 101165338640532) (lf 8264898033328603856920) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953575583) (lf 122055723565076) (lf 12953575583) (lf 12953575583)) (lf 136904835915945) (lf 3522869)) (node (node (lf 1297089473536032792) (lf 8486313008707584557086) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 5302181903) (lf 127556637229126) (lf 5302181903) (lf 5302181903)) (lf 132507192107241) (lf 3187075))) (node (node (node (lf 1597575) (lf 1008913530458210348) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 1080987068756918336) (lf 3020201997) (lf 3020201997)) (lf 139103322218653) (lf 141304224768221)) (node (node (lf 9530605704) (lf 1117009268907638868) (lf 9530605704) (lf 9530605704)) (node (lf 16711622837) (lf 90169349013516) (lf 16711622837) (lf 16711622837)) (lf 134706081079461) (lf 3547567)) (node (node (lf 1286173) (lf 6346436651858344083484) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 130852219371546) (lf 680003) (lf 680003)) (lf 9150666052578913616040) (lf 3342667)) (node (node (lf 88255274414891845003001860) (lf 8264916056523206393896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6107619411) (lf 137455329886418) (lf 878300893584719896))) (node (node (node (lf 10000375941) (lf 131954482987054) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 1080990367828721736) (lf 131403384938639) (lf 131403384938639)) (lf 140202833862871) (lf 14093889002893577404510)) (node (node (lf 46732801155093) (lf 1144037463741677664) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953542813) (lf 130851279847436) (lf 12953542813) (lf 12953542813)) (lf 131407277777123) (lf 3260687)) (node (node (lf 10537312397) (lf 8264925057125391384604) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 129753378816036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68726792478765) (lf 3318163)) (node (node (lf 8412526040113757855876) (lf 1080987067146305576) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 120960574963860) (lf 16980549861) (lf 878300893853155356))) (node (node (node (lf 9740205143286557491204) (lf 954870335869190202) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482805) (lf 1117024664419237990) (lf 1482805) (lf 1482805)) (lf 8657838175) (lf 70927023808577)) (node (node (lf 5838725143) (lf 1135043458626453624) (lf 5838725143) (lf 5838725143)) (node (lf 864793395117523100) (lf 8191246159524894654478) (lf 864793395117523100) (lf 864793395117523100)) (lf 57731273269289) (lf 3309861)) (node (node (lf 999886538786652302) (lf 9150593952646429409308) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1486246157188972610) (lf 2097280) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1957999) (lf 3285391)) (node (node (lf 7046766629) (lf 8265042159511796252716) (lf 7046766629) (lf 7046766629)) (lf 122060220711062) (lf 140754200461544) (lf 878304192522305566)))) (node (node (node (node (lf 286739) (lf 1026927928699289640) (lf 286739) (lf 286739)) (node (lf 7181131823) (lf 9371954891426951331886) (lf 7181131823) (lf 7181131823)) (lf 9224371956933029675162) (lf 16846119099)) (node (node (lf 774704907278172292) (lf 954873085252239432) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515577) (lf 8560181037701221892104) (lf 1515577) (lf 1515577)) (lf 64328745951333) (lf 141303956250849)) (node (node (lf 50031738724379) (lf 8486313005409049673752) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 140747421515796) (lf 17114325179) (lf 17114325179)) (lf 132506789388457) (lf 3473719)) (node (node (lf 11208532131) (lf 9150422816960100646942) (lf 11208532131) (lf 11208532131)) (node (lf 14966972615) (lf 9445723866517553774662) (lf 14966972615) (lf 14966972615)) (lf 132507124990184) (lf 3416479))) (node (node (node (lf 1597587) (lf 131954482970668) (lf 1597587) (lf 1597587)) (node (lf 11611185293) (lf 9298276011418640646208) (lf 11611185293) (lf 11611185293)) (lf 1135030266232520860) (lf 16980599005)) (node (node (lf 1204243) (lf 1117010368419266646) (lf 1204243) (lf 1204243)) (node (lf 12416524441) (lf 120955675049996) (lf 12416524441) (lf 12416524441)) (lf 1099008066820260004) (lf 3227913)) (node (node (lf 15944730714125) (lf 7822176177757792567324) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 130852219371546) (lf 1859779) (lf 1859779)) (lf 893035) (lf 3260753)) (node (node (lf 125906229436579) (lf 8265006128515753967656) (lf 125906229436579) (lf 125906229436579)) (lf 14430134419) (lf 8121131093) (lf 900827138058944536))) (node (node (node (lf 1006706695) (lf 878304193998700596) (lf 1006706695) (lf 1006706695)) (node (lf 130853629116558) (lf 1144046260170244168) (lf 130853629116558) (lf 130853629116558)) (lf 140202699612375) (lf 141304358985951)) (node (node (lf 117110136283283) (lf 1117018065000661092) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980074669) (lf 81373390077966) (lf 16980074669) (lf 16980074669)) (lf 131407143297191) (lf 3227925)) (node (node (lf 990878240020267148) (lf 9150395794262824747036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259986953) (lf 1622086) (lf 57729259986953) (lf 57729259986953)) (lf 1639378441399517228) (lf 3359079)) (node (node (lf 6912598055) (lf 8486529186987256873000) (lf 6912598055) (lf 6912598055)) (lf 1761367) (lf 16443547829) (lf 900827138327379996))) (node (node (node (lf 11342651529) (lf 1116999922454822970) (lf 11342651529) (lf 11342651529)) (node (lf 101716973625493) (lf 8559955857719852957704) (lf 101716973625493) (lf 101716973625493)) (lf 8657838173) (lf 70926889394241)) (node (node (lf 14429708439) (lf 6198808653873847435288) (lf 14429708439) (lf 14429708439)) (node (lf 1135009372759752860) (lf 129751902421006) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 66527500509225) (lf 3522857)) (node (node (lf 2080612377) (lf 9150611967044938924060) (lf 2080612377) (lf 2080612377)) (node (lf 1695883) (lf 130856648556636) (lf 1695883) (lf 1695883)) (lf 140203907735787) (lf 3359091)) (node (node (lf 89464347826474012186542088) (lf 1080980470344876076) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6241869907) (lf 140754200363192) (lf 1035935127282958366)))) (node (node (node (node (lf 1106053) (lf 1135014319756378152) (lf 1106053) (lf 1106053)) (node (lf 1342130966965354530) (lf 9371846811632964010042) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 68725987057749) (lf 70926889492573)) (node (node (lf 1216014783430647814) (lf 1035937878545055816) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8120639541) (lf 8560280116893024223240) (lf 8120639541) (lf 8120639541)) (lf 107598678076773038304280612) (lf 9482770506747171700928)) (node (node (lf 10404368998033204142098) (lf 8412724187497681911832) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1581121) (lf 90170288537626) (lf 1581121) (lf 1581121)) (lf 136905372803273) (lf 3350935)) (node (node (lf 55528894275619) (lf 8486511167091189219358) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966972559) (lf 122060555403356) (lf 14966972559) (lf 14966972559)) (lf 1007699) (lf 3359103))) (node (node (node (lf 1409359877) (lf 878300895061114926) (lf 1409359877) (lf 1409359877)) (node (lf 129753983254668) (lf 1080987069293789256) (lf 129753983254668) (lf 129753983254668)) (lf 69825498701915) (lf 17249050861)) (node (node (lf 14161191059) (lf 131956428857440) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 130851279847436) (lf 1531963) (lf 1531963)) (lf 61029942616135) (lf 3195149)) (node (node (lf 6241361933) (lf 1080956280014962716) (lf 6241361933) (lf 6241361933)) (node (lf 47833655336967) (lf 122056797306916) (lf 47833655336967) (lf 47833655336967)) (lf 1007723) (lf 3359063)) (node (node (lf 125905424130181) (lf 8412616109902717845544) (lf 125905424130181) (lf 125905424130181)) (lf 51132995624981) (lf 8389566517) (lf 131954482806808))) (node (node (node (lf 9597689991) (lf 1026927929504596020) (lf 9597689991) (lf 9597689991)) (node (lf 4362461229) (lf 1117024664016584800) (lf 4362461229) (lf 4362461229)) (lf 140202699514015) (lf 1153061709118423230)) (node (node (lf 6641530511650192507012) (lf 1117019164512288870) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980123829) (lf 90169483231246) (lf 16980123829) (lf 16980123829)) (lf 1071984270166769830) (lf 3162395)) (node (node (lf 6375596059) (lf 9150422815860589019164) (lf 6375596059) (lf 6375596059)) (node (lf 13490503816) (lf 129755660517446) (lf 13490503816) (lf 13490503816)) (lf 132507057823917) (lf 3539303)) (node (node (lf 15503532199) (lf 9150620980841263448104) (lf 15503532199) (lf 15503532199)) (lf 1540278906820018198) (lf 70926621024313) (lf 1026927927893983260))) (node (node (node (lf 7379454317793297612932) (lf 1008911878976176192) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098979476296204436) (lf 90169080578056) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15101313244) (lf 141304359002337)) (node (node (lf 1677910025) (lf 9150287705672744402968) (lf 1677910025) (lf 1677910025)) (node (lf 4228341807) (lf 8117261028144852451348) (lf 4228341807) (lf 4228341807)) (lf 132506789404901) (lf 3326251)) (node (node (lf 6510092319) (lf 6641584558137745408030) (lf 6510092319) (lf 6510092319)) (node (lf 1794187) (lf 130856782774366) (lf 1794187) (lf 1794187)) (lf 140203907735727) (lf 3252619)) (node (node (lf 101716168319113) (lf 9371954890327439704108) (lf 101716168319113) (lf 101716168319113)) (lf 8255168603) (lf 8389615707) (lf 1144021518340046878)))) (node (node (node (node (lf 1597573) (lf 878307491996762156) (lf 1597573) (lf 1597573)) (node (lf 892973) (lf 9298276008120105762874) (lf 892973) (lf 892973)) (lf 12839366271999406669852) (lf 14020102025499227619420)) (node (node (lf 13892837519) (lf 1144024265844047944) (lf 13892837519) (lf 13892837519)) (node (lf 8120639529) (lf 81373255860236) (lf 8120639529) (lf 8120639529)) (lf 130307497681061) (lf 3227907)) (node (node (lf 8043492070650799079562) (lf 6862900449926877265948) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17248559289) (lf 120956614574106) (lf 17248559289) (lf 17248559289)) (lf 9150666052579048063176) (lf 3162443)) (node (node (lf 55528894341157) (lf 9371954882630858309662) (lf 55528894341157) (lf 55528894341157)) (node (lf 22549217352) (lf 140753058660456) (lf 22549217352) (lf 22549217352)) (lf 2007251) (lf 878287699444989976))) (node (node (node (lf 2483200005) (lf 963877534318641198) (lf 2483200005) (lf 2483200005)) (node (lf 385039) (lf 8486529204579442917448) (lf 385039) (lf 385039)) (lf 69825364418591) (lf 16980549853)) (node (node (lf 1220629) (lf 1117015865977405536) (lf 1220629) (lf 1220629)) (node (lf 16845856923) (lf 120955675049996) (lf 16845856923) (lf 16845856923)) (lf 13208364209916567371814) (lf 3326221)) (node (node (lf 121506572230805) (lf 6420241642551826022428) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 108862657576996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040943843) (lf 3277149)) (node (node (lf 8412526040113757855906) (lf 9371846801737359360040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1531287650685304852) (lf 16980582645) (lf 756690503801831452))) (node (node (node (lf 13355835527) (lf 1135014320561684532) (lf 13355835527) (lf 13355835527)) (node (lf 167128854790184) (lf 9372081019704308629600) (lf 167128854790184) (lf 167128854790184)) (lf 9371950412022486253726) (lf 70927023841401)) (node (node (lf 7822230220957683957892) (lf 136355549569144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148121757) (lf 127552879132686) (lf 12148121757) (lf 12148121757)) (lf 57731273498697) (lf 3211553)) (node (node (lf 122606218076303) (lf 9298113862040845713436) (lf 122606218076303) (lf 122606218076303)) (node (lf 15570903176) (lf 1818718) (lf 15570903176) (lf 15570903176)) (lf 1080994218402152620) (lf 3309933)) (node (node (lf 8486285992611741450374) (lf 7379562415175108132908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122609976533143) (lf 1693419988130267192) (lf 1135014318951071772))) (node (node (node (lf 1155085) (lf 131954281373760) (lf 1155085) (lf 1155085)) (node (lf 1396149973103722518) (lf 1114120) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6913040483) (lf 141304358969537)) (node (node (lf 84122774184073) (lf 8264852997332330070040) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341871) (lf 8191093040436098662420) (lf 8523341871) (lf 8523341871)) (lf 136905372803303) (lf 3326257)) (node (node (lf 6510092313) (lf 1080959578684112926) (lf 6510092313) (lf 6510092313)) (node (lf 778319) (lf 140753058660456) (lf 778319) (lf 778319)) (lf 8855513644349823500462) (lf 3449251)) (node (node (lf 828755251310133384) (lf 9372080991117006307372) (lf 828755251310133384) (lf 828755251310133384)) (lf 14832853203) (lf 8255135803) (lf 878304193193394216))))))
set_option maxRecDepth 524288 in
private def p19978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0224ec49d098e121a45bc39300be02823c7c07106811e360418001012d1e261218bc08013002404a478789920d0a3bfc0970016084a1e6c57507991dde1be8c7e8eeb0df463e47738b6222da3b8c043186d1db62e88bf0867b0c9419e473589ba2ea219dc32506751c861be87348e330e5462847158e321c52377c7190ddd1c5e3bf87208e171dfc38540158e2e005237bc7170ded1ba638b86e88d971c5c365471f8f121c7a372c7890dc91d363b6874c8ec71e3c3b8474b8f1e1e323a2c78f0e951a7e3bb869e8e3b1ddc38e470d8f0e1c32392c7870ec51c8e3c387448b331dd42cc47218ee616621b3c72306cd1c7e39083668e1f1c941b3470d8e3e0d9a13fc70f04fd1c2e386827e8d471c2c13f40158d46005234fc69f00292f061c38bc0917b0ebc45e48c18562230227cc4f917f912c603e84b0824301f4090411d80fa0472091c07d0245049603e8124868f0cac1a3433f86560cfa5d8c07b1761028603d80a0823f01f408f43b3865a0eca047c079011d0d061958340890f0cbc2434c7987220dea3b4c40118f11d1e3a38768810f14bc1128086990714ac2b646b38e2e1aca640c72b0d6e020263fc34b073d31f61a6839e988701446214bc784fe16645e3870a838f07e414641bf838e00740df4c7b82b60a3263cc3ff0b4d315e62b857a8e2309fc38c87108db31e2436c4c778782169a63ac04503f6071a639c6ad0d6f1e2435b4c718366080a637c32d06f5313603e8c4c93bb182c32b49db93b6272c33289dc90371fe440f8259103531b62d38c57065e0dea635c32d07c931a6141824c8ea71dfc3a946ff8e2e1bfa3b8c7710b31319e01281c098cb009c1bd475d8e7a1caa366c75d0f121caa036c7890d9901ae036800100d51b3e3bb86ce98c702c408d473b8efe1cea630c1d304991b5e36b87870db91b8e38b86e298af150429f85a697bf0d445ef4b9180f6315a39ac38106fe2e42369c6d30e69317e017837a98bb19442c04c5b865e169a62ccbe50eb51d9e080828c8d7f1c5c35f46e18ece1b82378c6f10f0e1be239ec7890e79315e0508c5580ae02b2628c3fd0ca23142629c3fd18a311cc22e4c4f863a0982626c0b50812047a625c035010531261d18265188f1bf43984c4583ee01da621c03500d1305e0958c350162305a36dc7670db531062368b5c8c6711b455f46298c5218cc2d34c3f89222cca61ec1e717d11d7e3a3875f0a9d2e5e2368b969877002408b4c3996ba11ac5b346fd8e8e1bf21a2c32b176a0a341a1834503a20dbc1c78033075e0f8a61bc1fd020201da61ac03b02660202619c1cd17492f0e23683a2810f00ec5e1808697f31d1c3af48e58aea15bc1bd48bd81da0f8a441c30f17f105ae441816b11ca22f2393c72706cd30c60418c2f873a30b635f87170e651abe3bb86ae9117092c0ed857a8f2f222c3cb4c2b8d8630a63c4875c984f0acc5e54c2586121a0c1904c2381a2041a610c10d0575307e03e807b050a0a040b247998f321e5a60ec07900f602a2441c16b1105306e15885e898330a241904c17822e2efc35a4c158a3a2fca609c0ef07520f92608c71d0eee1b12389c7990e25300e2878c028a07140c607c1d709a9303624d85a69817221c13548e985621b5246ec4470cae0a241f448c18a2617a245bc297118121fe189857e8f0722dc46e867110fd1c1e38388e88e6f16bc5db85df11161cda383cc0b0f051a9e3538706814b01e40524aa58f1e1cd2352c6a501f92316094813515491c2613f85df0e12222e3cc87788ddb1db43764783911619c4462477d8efe1df2352c6a50f05302e332866710ed3026376876d0f01301e14f85b1033223062ef8269110f1c0c3bd416b82d62304336887682d719ac338888682cf059c144816a980b060435b87890dbd300e2e38555095230062d0864297ff0c2419047558eda1d525fec5c117f60a0c2f4476f8b8a0a9c2f446d38f1e1b4a354c6a90ede1662368c2510da12fee24084d48e071e3c3814bf98c1a195a5d9c6a90e1209fa3a7c7990e9d135e0ed857309ad1b562df85e88d4b1a9436a49b38c1a169a4d8c60d1765239633788e48b3b0894297854e84a31e6439b424f849e0a1c12841df831e077a258c403023d12ae0ec848309a50426255859d096104160848285020926be4d989af0cca26c25fbc3090cad1d6615782048d431a843ac4bf5855a17ba1a1c32b06852fce15885ee91d323a445e866911050f362b7837b075a113c30583e30512195a1e3c3c70b3e0f32103c59b0b460f12101c2030506081a5f8c0d307912fbe15985ee97db076c24084d297d717042f34be9807a089c041825f0d6e1e2437d4be7869e2f3a5f2c7870de12f8e093843097c31aec39fc7670e7d2f7e0f6806897bb00e40f480688deb1a8437a4bdb8a720dea373c7470dcd2f6620285a697af14e42af46f38f121bca5eac05317a7090c04b4bbd977a1bca5e8c40906f52f3e0288068979b14cc1208212979716fc2f54bc985560c825e3c78f0ee11c6e3c3871a978b14bc2a64bc38d7a1a843af854c9783014c04b4363812e0d8c10946c18f0e1b025dfc7870dad2ef63c486c2977712442a64bb9882e16d430f4bb7874a0f525dac1d705192ece18782c097630e640504baf8af22eb60ed84d89757299c27089d89753137c5264ba781d60f8a5d2c47f097d) (ReplayFast.packedGroup 6 0x9826d5c137010936a6022826d03ee06f2683cd070eed369e12f829904c136960a68d969b47050c0474da183162f32654c03d195118fe31f85a69abb11bc18e8d5c9b3f09b40fc81bc9b3b08fc676cd8919da097a6cbc0491b2d366e23683a09b330dcc2c24d97845e023a10ac5330429365615781fe9b271acc1d1436180a20d341b04cb1851607fa1b0c3610ee931160228c44812f32c404b475d8eba10826c8c3730065288e3348a2298cf005c6334cb18d921d1c2b644ab804a12ac1a14c93807232c261dc56b0dee1daa5f3c0590685120624084d08dbb0e0c027839f06c31acc034434f80a20d3c5f38c93096d024e0aa81830dbe1b7436c86c10132024c1b08c3a9b1f017c3c34d8d827a31326c5c1f1031e06f207fc0b301fe03726c4c23f012d361e253849f0b4d36162318d8386fe0e826c0c38106fe2dda6bfc2f90e2135f60e68d7b88fe1302644c159191135e61cc805f099a0d0a6bbc3810741317e03e840d057e317a6bac21d010535ce2518233192935c60e081bf032209d42d3411787e604b408b4d6f843e14bc1d08d6d8d9a1532109c213174935ae028833c97db08ac041474389ee2fb235fc4210d7e1d0a6b4c6370ac92f865f080849acf039c5db46478be6191a6b2c2970bb932d60308cb49ac700ec0408c2d1a61040e03782af020535863c285de9abf01c40824cff99fe019a00ec02d003a0372617cc2f010131e61958c789abb03e40c34d5b8d6601aa6acc05f07260d026abc0eb07c9317e62f81229aab005c65d4d538e3a0e7a6a8c5af0bb9353e22683150cb1353656a8ae109222b7a6a5c14d011d32260278c8900d135261a68b4e9a8f0e0c04b4d4583ce27426a1c49115651b6e36d872e9a831adc395839e9a7f16246874d3d89361da269dc0ed006534e62f98a3f0c3e1d2c3cd4d3788722eda69ac3830131336e24889b6949b0d2c1a88a7c93b3276452647958b62336a353c6a70f2934ce389878a9a630df41cf4d2f8096035a696c34b169d276669689d909da2992696c4ef09d22742526c9bb148213ac5264d2b8a560e043864be197c2107a694c3ed06fe1c7a693c053067934960958d2384560212645c3f31915348661683a09a3f14bc10b4d1d80a20cea68dc543046d18160de81c10a161dba269c57303b6134a301c6030c0a0dea68cc09d02d9345e17f86489a2b13745d24d13802e00940e2421584820852524c35300b21e1a521c5b10bbd28fe2f98648937b15c432c49b9947e26f44dc84dd136d28fe52184eb09ca28fa521ca4909c2290a688c383073e33ec04b4d0f8a721582686c6010cad342e1fe839506f508b601e822d010534261c0839e9a0f33ec5e04d0580a212dc66bc71d0ee9084e0c681cf04251bb6376870497fb335c5fe4d0386ea157a216c375085934060238149011d32be01b8cae99ff1acc1ce4c8d872a3232644cc890d55337637986b70a5e089438f808307d6001466e812299fb1bcc35b852f044a1c7c0428083021e001410b4cfb8d961cca393c0b107e61c9a3b0c2230ec133e6236839c8ec314bc248854d19ee1ba637487608d671acc3994cf78316069267ac40b07651c7638e872c99e730b40414cf187e61c7a677c03b010533b636086f8988b04046224ceb8016337a674c40902d931360af8c4c997b08e465e4ca3870a328a387c52f043e15345fc870e99cf1c443c24ce580a60e1c04a4c77878631da671c52f0e3d3386121809899bf14bc10f821299bb0adc10b4bd3871a2f4a66dc2970bb53366217842d0b92180c2d34c7b816231ea66bc30d024533563a5861c99a7014401b834f096e324c6574cd198c62ef45e04ccf83b2120c0c943e781de0f9a666c52b0a99332e35b8c3481970e2438640af805a02bc0e18267019533261e98bc6998f091c124828c998b05840b1828c998704fc660c0b5024532fe1cb837a997b05440504715835e00ca2ccc2bb0e2a166263dc15707f2045a39cc5330425016e02d805d051912de1c284b687ab057463d43bd874a0f541de8aa50e711b5e36b8180990f0fcc0aa8c87022d32ee01281c29973160427b858499570cac65546c79966060437086c6996f03fc1464cb580c60a32659c38b02b202525e8c53900fa2f42658c1e917cd32be07c80668f0f0e443c34363847e062c1b14cad846601240474cab8a7231e2654c227010531ce2e28c7281b3035c2e880d8994f14f429d85a698c714cc0c58c62994b1da42d3853d06f531be03d83990b0e14e42518c6e994714cc38f4bf18a720e442c38bf098e70a9c2f54c4b805a0702621c22703ca03866258c4281b7038400d80da98df127431545538aa60dea31dc40b0b4d18ae2ae863b0c561da463785a6989731cc6254ca18d6a327e3608c9a993b18c42d346358c6a15723bfc6bd0d6a1bd4360877e8cb7326c36186b701090c3e187860d0cb530362508c0c993708fc5e04c998472097a64bc3a907c5325629c85870abd03ce1ef80f28d7f1afc0404c938e361aaa648c3490685323e0028212991b194422c4c8b816204c408b4c898d820252643c6db0d8e0252642c6170aa131fe0c5821297a30e545e847278a5e062c00ac0150e4d12760c8849c98fb1d8c3a84c63848a084a628c3f3023100465df83f3022e00443864c3787e6318a25bc4b706792ff605a811e97e313242bf4ba98722)) (q (ReplayFast.packedGroup 6 0xf46794eb783ce33da75ac18b04360794759cbcd04821bc412f478d8e561ca435b86c10f193ac604880a898ab31545d84eaf8ab2220263ac231094631d2058c05301613446029823f1a213ab65de8e369d370d3474d4727864a0df43934eab8e52366a754c03706c307b41b04ea7869a32ba683c23f1a0d3a961c18d9a9c671ca46bb4c2f807630ba643c235011d02c60588c86994b12846524e1583d201aa255c05f07260cac03d835f1c2a12ac7194011825a0042006c00d1a5504f605a82bf02793a8e2e785a69d430c5445b4e9f86a22d82557c135155d09c613884a5037d38fe71f87289d3b052c2184d3d894234f274dc0510eea1acc6574e99869a29fa74bc15f01413a5614184d89d270d246654e1b831638dc68f8239056e386c050434f80720d3a748c0b502790d3e0f4834e99bb02d466e4e8f892612346f14c3b88e20e8238ec53318761ce225bcd310e3a12da746c223044a2a9a414c81d033a20a2745c19d1b893a267438a9f007e2a9a743c03d00762be2742c6cd19993a0e1118cf69bfb0cbc1b985611bfa157a740c3ad07c539fe29e8654825f02c40974ce9833a2d1231fc44907c518be317863e974711b45d14119833a1dca041cd210105045608a8119001e0d9410b411799d2048a004c1550012045a73ec47913cd39ee1a983409cf318942d34e778c82158a73ac15919c9041e15981069ce731cc2f585c103852f2e18485808bcb2f2c2f585c308610ef607283bc83bf1794662405d80ba077a738c40f06f539be72f8e6d8e8e1cc46844e6b996a0f7c1a3477f8efe020a713c63b024938761ef828c9c2b017c1a04de7880605142174cc384e6389a63bc0b51986385473482bf18ed11962328de6989b102470e413f827e313271ace350d79061e18e81869cd30cbc0c880328a6314c41fb870c9ccf171c2574e5f8702397a732c471171d398e23883a29cc315dc2bc85209cbf14ac2b54e5d87ca117a72dc617126d2ede0728bb69cb3074c10045518d9a15421d4c3a9174e035a72bc5cd0789395627d83468cb30c2432c439b88c60e6c694872a9ca7338c3954e5187da338a727c15707f2110a726c4cf068d392e0c884869c93162c23e49378a5e087c2a7426382f224da105c20b04c5391e0a38d969c8b13241a34e438a56153a6e7c6530c21330609d8cc08f03373c3aac7550f0109be3548778820304041374e4185be070a71fc3f31a55132e265839a9c7b2f9466f469b8ca211cc34d4c09981207ba71dc35500ed38e60fb81f1051904f609e81229a5f12245e2426f84de34ba71bc52f044631fa71ac7471c41221e4438d64972f11a45cb430b86160932710c5331c4138ae02281f71c55058e0b18249849222da719c8bd00652f1610f8bc49c630fcc7184e29863a38a46424e31825a107a04dc0230286026c2584e2f8492058c5d84e2d87e6366c265cd2b0e51071e0f981c68023366c008872883bf132c0ef4e2b84de06f2220c15707f21102714c26518521bea713c0b5027a34ba712c22f1c0d388e0a1840302413886120856a9c3f0c741324d6d9ada360a392c7250eb5330e2018cc295ef04cc095813715ed1c560dd87149897006c6254e1d82be2ec470dc023024938661d483c499e733cc1cf473983161ce270bc37f07f21c32065c3ed0a66032a5d1c46908e22e8a70ac0b5027a012c13980de8c77103431d4d8388d2360a709c3811b3538461ba8562985b30b46ba4e0f8e56361237bc6f70e6538361af83429c17007c01881bc9c130e5c0504e0784da06fa1b6c36d0ac5332e66583a29c0b166c2d084ac9c0703bc1464e018c6e34326ffc7250e5104be09781149bfb171c2564dd581d2041a644c273037d321e0968c868f1b0e0c3c6438b87163222682c3511a09371614b8dd49b772fac6dd4d1986223462079c06101e503fe02180fe9b7f0a5c6e24d8b808a362a693c2f51b7d0e1e1c38d269b630bec6d84d7d89c235f2521c297148530de0988c36986713846194dfb8d0e309a24ec53f093923062e088c09bf30d246844df780fa100c63c487f90fe15ea6fac46b074135ae1be834d1ad53046201814508612f56029838718222f526f9c4a3038137c615985ea9bdf08ac6f6cd9b185a36aa36dcdd90db631ea6f5c38f06f533ae39486c10e561bcc11f8ceb1b1137a63ce8d169bb30dfc6ec4de787da10826f2c3f51bc71aa43c5861e98b70cb462d4c7b825231ea6f0c2330ac5377e09d8c4c8ec300e43b04ddd807207941b04ddb8e7a30a420f83650a99069600581a48ec307a43b0436383ca086c027803906c601a26ecc4690739375e1c18cf88d8f011c04743638d561b0435686f306c5160e0ac86c68afb160c1b6857c9bab371444387949ba717e430f4dd18b7609aa6e7c5ad09d6222e14f85da86df0de41b7807b1116093a6e6c3030641372e3be85dc9b9316dc1354dc78a322fca6e2c5b104d135962d88d649b8717e415d4dc1862619626dfc6631b7b17cc3254dbb805200646398bf3038536e603c80a88e4f00fc3934db784462aa204bc38d012d36d61108225168d2f861f98be09997332c3954db384e6053a6d8c5fb0c9536be0ac8b2a84ef0a942e781b504ed17b66988c2d01090a9e2e282a70bd92bd6095813315e92bae0aa815715d5196e10e865a9b5b0cac1968d569823304425b4c47988e) (q (ReplayFast.packedGroup 6 0x14e42c3857a87830f041e18c6c93cb2db461f8b3493c327844f24a5f98b61da45754a599dea2baa041c3830105295e52b8a590cda289a52ecd21195128b66908bec93ff161c68749fd847e2fa24fdca5d14be19b451649e38c6e16342b249e193f6278c32f89e093f7199c33189fa93cb27fc4f2866d13f93bd61ff837706d632926ecc2a30552070a087c10f0e1918c614b8dd88c4b18943188c5a9de70dcc1b88611111a316c32f85c511093bc6316863d18b53ab6756825e9c6b086c71a4e1586a23852777c37d069a33e2776c28705020812668c24504463342762c72b0d6e3b12221c443047219142c044b7869612da775c6f31b41310e1a68c428def368437b8d088f9f17e43e7497587b60d1a267c4cf12ea19a44b344cf8cce19c44b5406380c6133c1a14e3584821c726bace351ae93afe10e8ebf1ae939fe1af8d589c1b18b42d34c5d872a162462e4d3b8ce63432658c2ad0bd12e7618489dc92133aec73f83ae84c7098c48442af8b8637c2081c2af196201bc08181950516371426d82048da316b42ef40f181e234ea07ec0e501f90f5e07283a5018e0f5c36880fc8eff0d446844425884a0f12110c245007a08843bf49af80be0e4c7064785935e276c331866d0cde2972364cda10dea1b243c446ef8b562e7432f86ef0f0a222a505c65f0cc2282a774c5590cbe2222773c47f1dcb1d443a284988de31bc412e4c2b978a30ac6c44d4783ce33b25decbbd1a8d3ab637d86f318fd1b365e286cd0eed3a9627188ce99d70e0c675839e9d3f00d46794e4d847e3ab464d4d9988aa0c5407786570b460fa217ec2fd01c62eca227c44f13b925ce2bf865492930cbc1b984ad095e16344b94379865a10bc1e541bb837606bc2e7871506f236646db49459292251420b8a609b6f184462d49738ac212ba4afc9730b56257a6dac30506412bde14f84ef0bbd2abe184867f064127064e08aaf153d231657b88c49b23182c5ec49d7808a275a526c12d026a2bca4e1ca4d16c1270609b8133160924ee10f8b38925f24ec4e0841b082e24ba49dc9c31396106449d49c1938224c21bcc3791b2136661bb8371006530866da8db715892a860208d4a83a3074410049d783e2275a462c8c5154124ce1b9856286db0db4708845c8f9f0be4610443b88760c046de47cd8f9a1f3c019411d926604744b7493392da24cc26e893492db1394275896c99ab0da46cc49738b5e16d44b94bab8f3236c25cec29f039607ba533c0650155299626d84d5137129064b3896109d624c239ac7351481298e0c885a69383270420e89ca94c319ac5ce4a4780c60e4472649d7831e07024e9c4a30a4d05961838117822e059239ac73514ce291a4e8c9d111bd273e32f89cc937326e44e784df09da13a44eb49cf939e138c27389d2939f273c2778a629483290453084e314c9299e2748a66823b25c42708938822f045c08e49d189d6204a451c9d1175629920eac41d0836228a0e8c1d503a10bee2fc82fb147e1e6c10f8cd484a7074c04e825299630abc081806f19613a0e2fd87990482345a73cc577049939c62a0837a9b5f21fc68645e78bce2fac2df855c994f0e0c67583a0812b0e0c0aa80950d821ca475240138de6338c120801319bd05660ac838c83a307440194bdb8b1a06a2575c07b07322f6a569caeb1b5e2b4a2f2c2ad0bc9126e66a877a835306a46538631094215920d4c55f0ac2128424d8e78834706a400281a294f72a5c74f8a7a952f079c0f28a96987f12445b5435b86560d6a4eacc3f16c10f9e22483e68b4b16942d0840e890b166c2d084ae832700c40c985a50b42121473849d19d06274426e89d49d0713ac2728a609c67141c60746c7828e1b1a374ce830dd22f126ebc3830012375a617cd2b1c6504e609c8c2e9d0b3a146bb4cff80a233fa363c2350d8d0aee2fc861d1a660aea65dc4eb033a32ea771c30702d937662d88c0b0f2932ce6ec8cfb19653b866598cfb1b052f3e01c81e5179d3b1e0f28e9f83da2d1236bc1570dad28ae3338a2a83e73a7c53f405d83e60172651c3251945368610d8da08a77127c29d4d19855a3b1a5fec0b517f909c60fc8270992f03a468c434581de325a057ccb50689006e00d80ae99b30dd466c4edf8c120dea76ec64d0af53aae1be8eab0f111b5e63d8469025203e436b4c6598ca3b0a004c72b00121ca2034c03903ca01a2652c49b194914ee0c884cd0a7533fe1be834d19fd3b6e119855e99c315ec43f89dc871b0e3467047438ae61d0a64bc449192d390672081c09db315dc18986549a87350c5534c018b8e30042574ed7955a08945b142538622094a76ac661145128ae32f8665145504f6206813c980b04cc6028c349bd70cac6f54ed3846a352a755c6c11d55002636c86c100113b460af845c9d9f08d4766c6371a7d3b2e0a08d969c13015c704448383b2120c26a4ce582aa3392764c0e31afe3582763c6910a1617a265dc66d1b891bb613486ed03dd32360258273038914ee29d8486982711ac1d1446f87fa323460987188897011465d8076875f112c222837a830f11bc0c340ed875e03b405e45eb8b8617aa762c21d1b55335e66b8d6a99fb1adc5f6800719f93b0e02f8393068531962598e20976301ec1cc8c6517613b06684872b19e61bcc75fc00517993af667d87889d7714e46854eb9843a) (ReplayFast.packedGroup 6 0x291408b89bf04ee0a940da80cf01aa074208bc29d0bba16b452285e109ca293c5258743022d036e5288a3d144a19c46b28a25147a036c081c17d12b9036e528829d0b621dec381826b017e09a40ca817f122a099c3388103137e036c0cc8a4f148a27b42ab8171811a08da090c381099504662d685da81b728540ce8a5109d632ec5298dc50cba293c06d82591496281c2b9825b13da15642c8411784b2281a071c5c11a31036e14c847f039a06742dd82690e021c143a7874d1866130424b82590a560e1412d8c830e4a153a062c1cd09ce07ba04fc3fd085d02566a08084811732d41a3405b80b60282033c2951b91009606480c50f4d008e08b8683023208d42c885770ade008c230802517622b6c6538b62804b11145ce40238d06046411a821906120b4c16282d905b6027c08b822f0116165426d85910aea15bc2bb85710ace01e419082ad05520a3c1428bc9012a0d2428682fd02420dc41f58b9d080a1024685843501b602ac05088b70046009402680d7090e36442e983b501c6019c236833f07460ef439584530e7a243420f816f122d019e588803701f2019c22b86ab0d5e1c6c39683a31cca05c41be833d0c12113a22bc8ef11ed038e5368a91151a2a4c539872714f1036e26d806501b60f1c1e280bf0b52038c19f83bd08a6243448b816f12c1114e498816f120d0ef64ca898912f5038e071844f0b36177c3bd87031ba2247422988fa81c705c41de817511dd036e06d845702e20ef4477894501c6073c0e5893488af113c2cd8457120618264c488f88b3725f44c489a288af16b42ef877904a2114c4918bb71241114e4af8ef71312243a227c925130a268477b890081b7036c19f844f08a626244ca4453839a243452a80e3122d113e497859b12610cfe4b18918824315d42b785770d06048422d842f11ca2ec45d18ad30fd90bf62b7844f11ca31e463540958d0616442b7857700f20c2419082a91792025422788e51762009c03b80aa812b1a0c2ca830906420ab415485910ae2149424485750ade01e45e4833f05fa0dc45ce84091a1602545b18a7f16ba2d9c59981e51c5102560518077009a114c04a8b9b170a3934574409595b6025458e445396822c6404a8ad685fb15d4341845b090a2fda17bc7c10f8e06743eb411986121a0c1908283022e02b405481190cb2093470441198aee315208bc2d9058a1a0c1848321050a307c08c82f7022e3b8c017845311c90bde08c857706121a0c1908c1f05520a3c142809f17920b6c16c82c505a60bf432b8453089a115462684570aee15c4472842f005e007c06b85a10fb21f043e9879f0f8a24a43e384e501ca0bdc4a645a1949a166e5828129163d115e184868305b22f24190828502320bf432b844d08a6307c15688e50f721f740bd88be877b25c449c896f1252253c1d7c5bb033a1bb21bccaf515590bf62ba856f0ca6317c0b4411986121a0c1908c1f055a0aa41418bc905b60b6416282d30cb219546a783af086a114c22a859b0b421824017801f137a048c06b842f06f2046442e87b90fba239c45788a7018616dc0ea83bc8233261c2c88557046a23143e387d712da046204fc45705fa0c243418321183e0aa4147828517920b6416282d30ee618243d4816d02d2027c62f47a986121a0c17e8321183e0a0c2d0860b0c1226f422b82a9051e2f2416c82c505a6194c1d787ff10d21eac42789530f911dce32b865508a611343b987ab11c91dce3b9894b02f628423b9c5710b621dcc061817b04d626ac50c870309ca1dec52147738f92239222bc3090d060bf419082ad17920b64162891312ae115c32b844d02f6286a22bc3090d060bf419082ad058a21bc60f860b11ca0ebe304860b06121a0c1908c1f0cb2115c1bd42fd85b60b6416283090d060b4c17e8773075e284c437898f12ae287c43682950186372438087a90b42182c30487e71406242450e89bd050630923f3c6830aee196465f824e8f533b6432a8a030ae2242450e4773858a0c243418bc905fa244c1d7c2ad18490bf61848683179223c432a85711db2195c16d82d9058a0b4c190828f05521ea417e8c1d0ee60ebc0b787e685fb0bf44a588f514210bf6479895912aa247c4a8892b128624a4272866b05fa1de43ca48f38b62030c135870111e626b44bc89a91213073c17e48f38b62030c135870112a6263450081cb05f91ea63d588f30f520ebc47a8910875f15bc1d748f1858a0b4c47882970542242a478c6090c16168416c82c506121a0c16988f10642307414182a9137a1dcc4bb87ab08fa11ec48486530b2125de0b7898112f226344a9c5b1018613946054773929623cc4aa891f1256073427285b10bbe1dcc3bc819d05fa254c4a1855711fb15dc2c848f185b20b1447888f511e605d448f48f582f605c447e48f1858a0b644a8898b02de2442477c8ef11ea04644784929839a073c494495f9dee25da071c0e302de35fc4af8d60930f205c406892f14c1243e487898692c7265c0b78962937b15c44de8deb09b1348662d84a51bb124360e68c330eae35fc07180e7121a30cc3a887031a413bde2d880c31817302c521498989c230cc3a8874f0e061de469086d1131134862dd819d04d125366738a42921f25340b7890e98db14341aa41db8af6076c2c04c3f89061354197803280130e0c00483a097d3)))) (q (q (ReplayFast.packedGroup 6 0x1ffe05084528f8322144468ee911011e8e336866711da156447143bd821e23c45b387a31de21bc41de47a39de2043c4788b67004e0da43d186f108a6028437c87c111ce19c433388c31a9e23b23e0cb6711ee19b43318d4f11d51be65b38889110a197c335888d1a9e21e2378c3730a32144c2ae45eb8baa220212ecde10159043e47885eb1de2188410c831706e20c8c017832b04620b6416281230de22cc458b87430f462cec1208533070a097441c87c5021e1be23d1c37306d2161c2bf84fd0ab91bc647885eb1de21884162823504320aa418b837306e20cb40138369064236d418483070c220284606855d0b0e1bc455b89fd15c51bc66d082410de118861b985610a1e24ca2fcc3730a32144c2af45eb9de223c407e8b67065e0cac40b88130b0e17ac40a865f0cd6206440683091a9e1f8c6128283051e0aac15184d90f461ff44088a430ef2242412687fa8bd723c4409881701fa150c1b984ff0a1620442b1880f08fe16cc24a874d0f260ab416c82c50f821ffc2fc8621083a17ac40248fb90260aa444048f78cda19bc45f48f181fa2d822ebc31318c103f677880fc840315c426840fd8bae080407e84db16ce0cbc19588f111ee134426a857111f6243427588d10cbe234a486c28705062d9c47388eb0cc60c8444244ed89da13bc46748fb84020cac26d832f01fa175c47888f709a215cc2ab88fb1092095441848fb8656136c19780fd0402175c47888f709a215c45b384ef06aa242a47bc32b11ae13ac27788c918da225a478c5d7040203f426d8b6711e2235c41188d91022197c1548c2511b523c6197832b11e2134247ac32f06562324607880e91e30cbc1958c0f0ae2205440b865f1031175e26d832f0656175c26a82830bdd179e40b86631031175e77884db01fa2d9c46c85d711b6198c5fa887c8baf03f410083730baa21f407180230ac5175618e8b6689cf0dcc19783690656113a100c4db01fa0cbc19588d5181e1354141828711ea27442738321110103f607e85d70bce175426d80fd0bae179c44f84b3119a237c44082a91de22d9c1b983690ac223840d9865f1c0a0804471828703a625ca44fc8f711bd179e26d88f5055a22022ebc0fd09b60dcc2f380fd09ce175626e88de89cf237c18b84db16ce0cb42ea86670fae2334471855b0c02361c6fe41bb8c02316a07ec1bb01fa136c27388f309bd111622282a91b6a161226fc4df1d4a225226fc4df11f5139e6e381bb81fa136c19581bb09c2139c1aa88948377136c195880f09be0d5440140fd8aae12cc47884db0c0a23bc2aa832f003e00bc1958593037612b470285a90b9e173407e84e504122174453835900e206643dc80dd018e2be207ec4b309b62d9c1958817102a240c3fe88050cbe19ac27185d71032203444f83090cae111c1ac8071100e01943d180c701f9082627284e7113506ee2538557096623c426d860511de15545b3832f065a06ec66a89b3121a240c1de84e5041221ba486ce0b05463092483c4170fa921b610e8aaa837723c42ab8e0b09b618142aa8b670056009c017857710da0b0c0dd486d92061394473886d11d523c6478890711821554259837306d224342c284db16ce0cac479890b1386138c0fb88e711d6198c6da8884921b06d425385550aae0cbc19689b3088a0ba2479c32b00e60d62478c8c10aae12cc26d832b040623c44798b3091e3136c1018907118215542ab84b316ce23c41a5807311362274336844510e123ce10d88f300e62082478c4db04060dcc1b485851cb20aa44f080731216086c478490b9136227432f88a0920f136c2c944538482114a1dec3bd1075240e43488168c0b0cbc018801f0c0a24062e084ac91f7137444d48f991be235447bc4e5102523d61b986d50bd217042ae482390462362479c83109c620aa478c32b06962cc2477c831105613943fc489f9042200c44d8853112e13940cc8b4490db198c4424869900219b440a482391ae19b443e47ed90e2226c336889c8fcf204c0ce885a8faf238446f866d11011f4e3e98a808f531ea445d47d386560d345a847c986fa30c23d4c8e10cd6237a3c0cd4914fd1dce471866311c11d0e1548db4812f14ac04b412586e20492393c37106d236b422f417582ea1fb40bf87e88e4b075c26c4701843620ba0bac17502e621e2369c7811865059600f802f011e1f6c0b781790fe2220416285df02c91aae23680088d4b17441e446898b5e176231fc5c7095118261cb807b080e39c22f0c0e505421a942ee45df850a30622e9c0591cf5166e2e68822824b00bc08f82cd024915be2518ac28a9f230430244cb83b62fec2bd44c18092011405644978d1232c2243c4051b0d115e2038d8688a708fc571444f850e135443f4067818e019a222c2a9184910262e084a8877b212c3368848867f38ac016810085fb10241cb8ed0844b08946478bec852b03ac074845e83df16bc2ef40fd874a03f436983be83a316ac33585dc822f03bc31f41038a5e3ab206dc09d015103560968dd2819f036c50a8a25147a035408189ed14a2036c50a80cf0ef61d2c5128a3d0ce2294c2d582c905be285c4ae841b1ba5040e52880db142a033c3bd874b144a28f433880d514a616ac0be895d0596285c2fc821f0c3903561718102819f289451e8671053a228444f8d51146a17742f085ad09b6) (ReplayFast.packedGroup 6 0x7c27f80a10046023c6a582dd013a0a0c14082a905b609342bb847d0da10b6e23e8b6708e2209c4068255108102762ef8b6706e20cb41b4832b184a0c8436883071cba11e2011c0a10bbe13fc087809316ce0dc4196836906560b6416d822f00461b442c8809d06420c1c72e847a813b0b6c011802f058a0dc409182d306e6007c013836906560a0c14082a90556035c04e858519721404485807709420bdc6a48a71025229aa04ec24b013a17942f5865f0fea1eec0b787de8bd71f743f9816f0f7117963f087bd02de1fda050c4ff16ce0dc400f802f014236d415582a30bca0b6416282db0246035c1bc87df0fba197c01187e08bcb02846da82a30556024c27f8b6701fa20c42c988330cbe23f441a4593865e007c196802f0bd50286049810f09fe0cbc00f832d004e0da401780a901420c1c1908bc90546164c07e88310bca20cc2f5c2dd0c5e1f0c06b89c08bcb2d9c335865f104e20d4226c44d08f5164e1b983710062007c16282db00461844690823689ff0ab46da810f09fe024c5578cd50b21139e226888284030cbc1958200821f024c0138369021e0b6416e859305520c846da859509cd164e049830316c616541ecc82f119a152447043bd93a22332181c32f0062007c08484a904ea06f2087c10f16c2009c1b48303077a0f641908db509cf0c1c27384958ffe211a1ecc32f06560a0c15484d511f10ef6049859486071dbc15686d504ff3734177410f8126043c2ca87da821f024c0178371058a048c16d82d316c2007c2ca88e110b6043c06b87b706f2030c6cb8af91616042424888cc821f2d9c5f78bc911be0c2432f88e281fb087c5b140e781ae0f22049cb6706e603f408781e104fe039c1818093060a2f24778832108e20ab415183d905b215847058577168a086c2f283bc87b3007c013802f190e035c55980ad16123a4c03b409384fe03f40738ef10606175408781e116ce0dcc1978031003e009c1b4832b08e2024c050830706420a0c15184d50afe161401181bd0dda24cc702844d17ed024e00f8adf015208fc6438141024e024c591430381ce0c0c07e8b7d0482164c42343038df209fa073c3d90b0e0c0c12783030c0a3bc424a83d90b0e09fc08780fd16ce114c41b884b10920a4c2d8865f0cd6213442083090caa19642238d4f0c1a20fc3f2883901ce0be4190832f06560a0c26c8843039a1c22181cef107b209fc08781e1003e009c2f582c506060b1c499808f0a1a0c841558077015917ae1ec858704fe17ac37cc30518d236d22f5c02f06e209fc778837307b2161c24a860516ce043c37c85eb0ac60b64091823503c203f400f802706d202841838d4f179202b406b806506f20bdc3ef87dd0f8a1bbc3f045eb86e60dc4196802706d217ac1908283181a09343088d4f01411be62c386d106123094141824d004611c4376c84104aa209a368c6d10dda231c32f88c28ddb199433588ec8da3239c4758661117d1816778827f05a60a8c49983210bd70dcc1b8832d06120c0c3088c0c8bcb20c432f883489430cac598834d14ed125677883d904fe038c5b3837306e2007c0178563092a316c2e185c505b20b1411a81230bca037c23e8471118a1f5224ac3d904fe038c1b9856306e20b14011861087b30dcc778855d094209fc19683d9092a30322ebc241108d12561b98561058a0dc45ff861087b30dcc2b0827f003e0da401782ab0546316c16c823518be035c1bc87da84ff1754440810f0baa17ac442829f16ce0f643e085d701fa150c2ac85570b0e222443d86f90cd616ac3f488790c0a1bc476c8dc110fa183422381cd08fe218c43a827f0929181601383690ffe20ea2f5c5d707b208c42ea810f01fa150c5b3832b0bd615642ab851709fe222443d887110fa073423f86050b661254428874905920b7c779874f0e26218c3e58d7d0f9e0cd43f48d9910e9181619582930b6e0674598834d0dd9175e1ec82310baa043c07e8b67168a3bc43028851033a21ec2ab85d70fad18162ea80fd07b208d45598371005e0b2416f87cb024604ac59143d98baa043c0f08b67103e095441d88810da23bc449988890c0a221432f83d911191b4640f888104aa20ec2c381e10e8a093c10d832b16623bc410e89330da22a9c1a680a314ed1d16018801f1be509fe17c874d01ce09fa378c32f065615cc5d64199905206640cd88568bf321c42fc85110fad1b462fc87d70a2222622fcc50d0a161fb22ebc373065e15842ae823112010f662bb8592877b20cc42f8557046233a4468410f8baa0ef408788f101fa20041ec85f9110a150c197832d065622042aa851b0a0621ec438887d0b5a11fc24a87450ef6175c3d68d5710ea188619a8b4e8baf0a8436843d9821e3abc1dec3bd021e23c407e854316ce0cbc19587e30c421bc43eb85870a1e146c28187ed1046175c44287c110f6222437c8dc10b6611fc33587e9086a125443c8749088e094443a833501ce0f622ebcb6711e21f8c37886210bae1e8c475866311cd175e1de87e311e22d9c08786f10fae161c2eb47e3877a043c47880fd0a862d9c197832b1002205c48185e70cde2ebc409880d1022161c28b850b1a9e3704401880f0fc610d422385b308fe201c24a833501ce1d2412883d8877b043c4788b67004e0da41de88010ff63bc440b85e70cde204c40685871a9e)) (q (ReplayFast.packedGroup 6 0xd6e46f833991aa137446641b38a2606ca199c32f06561c92145c1d70a121352142c2850516081217bc371065a0da419583e107ca03bc22e42eb865a0cac07783e885c30a842ee42db8b6e16ac42e42cf89be23d444b84e911ad0abe2b48d168233239c08c88d080eb01d41ad41b386e60cbc15785c10366158425442b1865e16a42d985ab095e233a157c32f12010a8e1898e78849b198421d41ef854207ba123c2ab1ba90176123805c837716fc24b40638722018a0cfc2231c35066e1428e6a833311cc237416f870230ea092c3890a61044e197832b1c650446195807106ad043e0cc880f0ffa067c3fc410d8a1e155c064c1b30211030e27081cd075d024e12b883c804b0cbc19588970a06200a011c02510aa030c3d8401596ce024c00a8127021a049408881bb021e0a8c5b1802311da185c58283c70335008e5b3810f00460054331816f012604345b38125021e008c3b9811311a2044442f81bb002a00c400f82b3055e22a41268e730192179c0ce8af880470054093810d021e06ec15181110046024c5b3888910a22d8c30b8b05018603243d682af10e506ee088810d002a049c00f802f03750496088810d002a049c00f802f024a06ee06f82af01ad049601181bb0baa2144444810d002a049c197832d05460bac4d985c310e6107409241bb821a16fc0dd42a386e20cb421881a18b860f220b7c1790f750446639810c821f043c15882a30341043600a812700462d9c08885d5110a222432f866b111a21e416789b1002a049c01181110baa22245b388850cbe22340498b630c2e19ac43c82cf021a11343f4410d90c6049c1b8832d021a2c7c175843102de1db43d642cf86e200bc09184e7023d05960938371065a231435284308223059408882b1812600540118b67024e007c18e82e1103e023c76b4111802a049c0118b67003e00bc0d080df0b920a8c21182b103760442158c8790cca06ec44642a3802a049c00f802f01be09a62e4832d0789068600a812706e2007c017810f1382023c16781230b41066e45580c910c105965b38023063a2212092c0c91609044e19785c10a1612a2088c111118e199c45f41118ce219a4475401596ce0c7400a40e78a2e0d5200ac0150046024c5b38371065e04440738489095e04240b285c70b9e173426d85f9110a22243eb88510856197c3358b630a1e13dc521888d100221f43bc8c07039a111c3a78e850985039e011887b01ce2224087801481cf024c5b180230a92207c088801501ce024c0a6823682230b6c07380310222007c720802310f6024c5b1812510a216ec089888505ee2fca092c2e305be22242a4881e822721ec0ca832f0062007c1958851038636fc281870510fa1d3426e847f093104460ca80e70046024c5b3811105ca0b7c0d9888910a220042db829304d21c0c3bd82db0b2a17e417b8af711090446011809301fa207a00ac0e7004600c400f85d5002a222417182e5022206f40e28c031101044601180151112024c172881f05c62144600887b033e24ea00ac02301262d9c2048015021221ec4f2861716c500565b3809308120ac4011801502ca21ec0888801033a066c23d41118a32220200acb670126102415882a30c26008c1978323065622143eb865f16c6223430b84850a06146c287887d10e221ec19a8333067215242a28875103e366416f82cd024a1fa44288863163e06840cb811102260052242c02316ce221433588790cbe223404986130fae2d8c434848510f617e427b844710f912162a4819d08f7207c16f8850888f0d240118093065a0cac25983350a4a21d424288dc88132d9c04982a30c26008c1978031003e0cb41958409110a1f5c32f85ab0cd62d8c44688790c2e11ec26d84951c8221a42fc84a509ee0a7c4d9887d10c6073419a8875088e36645d387e91d921eb224ac51b03f61f4c438447b96ce024c30980230b2a1f5a204c093065e0b6c17b840905b600c400f8dc71c810bde018801f0a16146472042db80462202158cb390c2e2cd2156c33511a90a8e1958b570c2e2d42133c5cf095d0936158832d065617bc6ab8c150a0e22c444e862111b1059619785c1095d039e011809316ce1f2c07381650fba093433786690fbe1f842df86010c8509360b287dd049a31cc3e3424d8faa05943ee80e70046024c1b9801f065a0da40178267049a1e7c06b82a30fbe16fc1e586430fa2317c30380c705ce2c2c5828af304320fcc21087410a5e1d7a151c26702ca1f7407380230f96024c5b3832f065a184c33187e105d62d8c4d986170b862c1406387d0849b05943ee80e701262d9c018801f17de37ec6f887df0b821f6c5b185190c2e070c17b8b3482cb039c01187cb16ce19c423e87d481cf008c3e580e7021f0cbc196862e81cf2d9c1b8801f065a00bc3ef84310cda1f741578c730b86039a050c031003e2ad462d8227167212940e2409d860a2f2a011c023062e0dc400f802f013a0b6416982c50246028419082ab0fb623ec06b8379045e007c01780d70f6e216c0618af903ca05940518a6a81430dcc0138369014102760118373004e0da404e832101430c1418483070b02125204ec10f012600c400f82ab0546367c04e801f05ba023c6108592813b007c08780311b3e008c04980a11a960272050cc21105d02765b38023055a11f43d4402396ce) (q (ReplayFast.packedGroup 6 0x20645a78385066a0e8412c8dff1cbd060619588b1102e2d3c19a8259081105d600a865d04a1025e1b4837101420054340868302ea116c0a8864f18b619d433d858d16c6162c00f802706562d942958b4f070a025c03b818116ba00447558b1d02be2b6a0c0c0a1002a162c1b8832f065610ac2e683c30a4a3a546ea409786562d3c00a86810b1a2d8c2c581fd03ea3314229809682eb0cb419584a91aae05d40c087a084a3228444e889b10e2065e2d584dc83031ecc0bb87ac812f0b8456d8b650c8a025a0abc69103a20342089c01516d6162c5b74107802a2c8c2c58b26818316345b040a181420944133832b169e226400f802702e201dc08980c0814300540cb82510d0e19f4133832b169e2264050837306e20da41598171020e2ab405181b316c22b6c2f1827b18b611cc22f82950c222d741868eab051a076c5b2410781ea0054343867d08c20dc41b481811606041c14a8b5f08ee304458e81571809060607a80150d0e19f4230837306e20da41498b5d026e11dc22f81b316c205442f1818118b61b7c308813d0db20adc6288b1c85270dc474e425383ca2cca128c19704a603d4133832b169e118444c80a1002a19741a5837d114a237c45685af0d120e943bc877b04a22a941dd83bf0822366c09a84770e6610d43718d67030109ee1958b4f00a603d4230837116be11dc5f1858284a7099c0cb88990142005432e88a511be22b43db82530b5e1a241d282a101ca1dec39b8aa5086a13541dd426786562d3c0cb84611132007c19680271aae0f9c0b881b300ee2d841be81e103f62ccc3f883a10e621bf43db8173043609920cbc19706d200541b8826708f619cc31382f708b22d745af84631175099e0cb889903660cac05080150cba0cb446f88a5117616bc344877b154a099c4568d5705ee12a43db867902e9099e1d2846d0775065e050819683670cac696419786e210ac45288bb11c2105c5ae40d98c4e316a060c2ad115902860cb832d01820f2405f80d90142104400a865d003e009c62d85f10c4e099c47088ad036601dc409876d10b616dc13d41b391c2019400a865d036601bc46f84c30f6d09ee14982778c3e1a9c6e44197913202840608c5b04ce036400a862706562d3c1a58b6106e618d45b183d9004e0cb40cb8031003e22b419a88d5022601dc3b682698386111c5994267802a0cb41b4832b07c20f94077864f18a5065e00a837306e20b443268611058a1a5a060c0d90142104400a865d06e60c8c196832b0b5217242e685d10b860f0c31a889908722d841688527033201bc0fd83e116c61edc5818b5f169e2ccc1bf803f11c22334456885b0a8a12341e883370182065c6f1869f0bee0d9a0b8c32b0f0103661958781113102861b9832d04d209dc1e283c704ce15742e180a116c60bac1ec80d9032a0ce206cc3730aba007c01782030a3e075c13d817101b1028619683c50b8609dc05082eb93b2149c5b040a1865a0f142e1837304d209dc2ae83c7002a007c017806f01b2028434e82d907b22d8a050c277065a0f142e184770142147c39a8b6081430f1c19683c5003e00bc03780d908c2049c2e1837304d209dc2ae8267040e0ed400a8371065e0cac60783330ca21a5c16c82c705d63a441ec8b2501422ad45f08b6c85e70cbc19682f505e6238c4d9886a812f014c04b44dd853a176c3cb8d2689ab104423b44c38b561782175c01f1a960baa254c32d065611541f044a58fa2008c3cf80c70f8d043e7058109021d12860e9857e8833075445487df0832230a0eac1d5120e1f4224dc32f06560d6c60783bc892f0cbc31f443b887613ac27088d6892b146c479448586560d541ab80730a4111ee2df8c5a88df0cbc73344478fce233221fc141190d043e0878b4488730cbc19584db09da137c16788f5181e13a440a43af85260eba180c8eb11a62184745881885d7051c1e342e186e20da417b845885a3149c199851e855f0cbc196844684a70cbc19584db09de138c129881284f701bc6ca4277865a395a129cc0f11a909362d5829d0936176a0e8c67b002905fe438817f112503464388893114219a45b381d111361a64068817f82fe1eba068c893114200c400f8027005e093444780d102fa1f32126c29d0cd200c400f8027005e35440be87790f9a1e640bb87eb05a221947418db1107a10d464b41d18cd22d9c342889d03a21e6c3a585f30062007c013802f1772223c0be817702fe1f343f587af056603a461141d19a4e093421a84390fd60bac44840d385ee226c2d580150cba224421c82530f3a1df439d81d10bb23594170827b09be214c3d78d3704ee034c44742538be6005432e82af0602191c41e87eb0ace094a180c301087e36f2226c45d055e113441e445d802a19742d58dcb0f39113617a85f3002a1974196832b1a4e192421a856707c2094c448843f0fd5109619685cd08490a2e197832b0515111e2e585a6885310e445643cb8b5a13742ed40d181a2172419684290795067642e819d119d00ae197832b0056134221dc8cf09ca2322211c32b0a020d5220ec32b0b1a0d52204c84b0de223621f4c81509ba203a133c32d0ba20f120dcc1b904cd00ae1b9801f0056009c1b4802f0656076c61f857a8673005432e832f0656216c46f8dc509b6303c19c4267865e099a1c4c32f065a3a8a15dc2f30575) (ReplayFast.packedGroup 6 0x25c0118b0b0b1a03241958b0106fa0dcc00a858d0c4a15742518af9004a0d241b88431160a1064230839d0e521b040708a6b020e3a246188a9e820f0cac58080a319362b32070c02506920cac580837d06e200543128431160a1064230839d0e5a1abc5e7402380ce008c5b140c9804a0cb41e485cd0909008e00a832d0b1a032401183c906e617242e6855c8047008c25240c99abe009204bc32b06aa0092033c0250656025c6368066817f00941a4832b16aa2c246b18ab280cf025c2a180a1004a005432e832f11be20bc0dc885b0192227c3ca877b0e06038423784af11c2173445280670c621edc05f8d5e81c3150c04b88df014220bc0dc80c9113e216c00a865d032a3712064c0250a2a032206cc8f30049035600a832d0b9203641e2409781a612cc01280150cba03840898495027a055c04b80d502e203440128495032a150c05080150cba0a7408c87790e9e1e64083880f102e1fec5d281c904fa0a8c51f8818820f073461984bf0a5a15343ad8be51c6d035625980d101c2044c0ab8025092a028400a865d06e200bc467881511ce20c42498c33033a1d4416f82c90e961f74091886f01aa041a04bc0d102ca025c40a4165802a19740b2817190f61b4c4004165839e005432e8259053a203c1e587551749055e09e80250966038408984950142055c11c881b0ace00940ca832b1a36114c05183568233005432e81190562176a0abc0e10ace02840ab413d804a12cc06880e10226125405080150d0604f42c5816502e1055e0ab81750e55059618b817f02ae1cac39886b70dfa08b4130826503ca05920bfc3170ad2098437d81758de61ce20b8c0150cba20d4169830082cb2adc54480a308a5055e0128349065634241cf837d16b104f600a8683062e00942a1834906e60da41958b550b1e16141be8239188e0e7a089c4850049038606884b3004a0dcc1b4811301c22d14290807306720a940ff81d30afe175c59d40e182260f6406880a10966038429081b1067103861ec822f004a0d241958b55156604f40f0807301c22a1209ec22f06e200c400f802f038639041648273024605943ed411381a2028400a813d168a044c2c58241167504f60188025092a12cc09e80d101420d2400f81c103863904139822f04ea0b240b881571a121cac6148ccd1c8611fc2d984990e9a1e4c00a865d06e60dc41968c5b0be2184430f8681079207520b8c01506e60da42c2864d18b504f6012849501a202841b983710062007c11c81130382070c139822f04ea0b2409e81570aee36da0abc02506920cac5ac8b0d156e04cc6b1413d804a0d241c08d0906e60dc43988747190619146db4113804a0d2400a865d06562d14598858b06fa2cec1cf84bb097a1cac398872918521bf43a3871b199a390c1308da7190616cc2f982f509321d243cc8bb30c9601541e9833a821b0704111893a81a70054197832d0c510346259802506b610ec24a83e8818300541b986250ac5028610c8025002a0dcc07e80a11de203f2050c41d0ac1024e01284950a1a0c0a013c01506e618dc2b04025814200540608093004a1a4434780d0804b0284197832b0226140c0f0802709b60b3c0128555092d009608980a103c2009c26d832f0656140c167810d0182226c04988a1004a005432e889d024217cc429829701a61a54226887081a7030408981e10142227404988a1004a034c449409381820284197832b0226140c0f0802709b60054341867b0d0221c4167817f021a01bc3ac882103a6024a090c0150b9e06d44a44113804e044c0d9802709b6028400a865d0656200c44d8209053e13ac44b88950de20804240883d1142159c2c482ff092e227422e8a3e8227028400a869103a21a3c06880c18366009e01380ad004e05c406084690142005432e88930d161a3c3408695113a226c45088710b5617cc17a829d0bb61de43cc86490b56005432e829d0bb61dec3a58323049a187c1f681208183028400a811301822d8a089c02701420dc409e815702ea224c0cb846d022605342174157802a0cac4e1858b16b20d34544413d870214ac0508015064604f41cf872b0e3e05d4449846d032e22740c281571135065e05080150cea1a340684185802a19742fb85ab0bb21dec3a5861e82eb02840ba8014827b05c4013c02716be0284013832b002a2d842c58721027a2d6423483a10e561ca435b86f30d82056456c80a31d7e2aaa09ecb61014200542c68b630b160cbc191832d08d2360c39587290d6e1b0473a813d030a0fb46948d2b15c618a405188c3156e151c6d54185814204f40c08b5d014200542c68b631b061cac35b87290b16061400a83710c7210bc0938d22830b00541978323065a2adc3148de70a56385c551413d802a16345b18d830e561adc3458181027a2ab20c0c0a315b504f61b8822b1a4a30d40428dab024e2d742188b03163a0f0c09e8c5a82eb1a2c34786810d2a05d204bc2591109009e050801516c216345b1858b086a007c013809705c21184345868f0d2a11cc0ba8b65030201dc0fd832b169e2d74599838507423aac3958adb0d6e028c6548aac83030b842308435065603d4037872702a206040c286e1169e1cbc1c283a083030cac1968d57002a1a3c3458461030222bc40a832b169e0cd412c88d70de221220c0c0150cba0cac0c081971166))))) (q (q (q (ReplayFast.packedGroup 6 0x7560518ad083a707440e9837d01b6366a0e9c0c101462bba0e8c1d1173639345a041d18182073e0518adc839b0df419283a101d21caa060c0c10393024405540c18392030453f41cb84be00140078413075e0332074c6f3185208a40c5852f178a24dc71b8ce31a3e33c424684930c2a08f41f78598818305f40e58eef0e521c6c6b5872b01d21bcc614837d064a0302074c051069a3bbc39686af195e1ca419280e9064a2b5c57d8b191bbe032c5a141cb82fa2d1a0e4cb411bba2a420dcc24119bd05fe29b871e801305fc5ae8aad03720724020846d190e028c0a08aed00122cb20e4c04108da161c7678235190e11f45b389ff05ba0c7451341b994fe05f4599417f82fe2d720d9c0a315a905fe2368b3302fe2d920d8c6c7015902c65b58b0915be02c459141a98e860c841838c54833b0e545ec8112832f03e467f41859cc62dc20bfc0671aed05f677786b3004904b639e812d07e633c421085f50d521e2c30e81758436387a0b8c6410ab9005600a860882df00542a940f1802a03c20b6c01515d5059600a8bd082b3005475d4157802a329209ec0150e2904e600a860282430054685411f802a239208cc0150799044e00a837a8067005401941038452040a088ce6d1c41043e19f827f05e104361398c74820f318c62c8e4281d338fc68440e78eee12442a840e180a60df46ce40db993e1ca206cc72b0e521bcc3608bcd00162f4a06ac3b11b0d02fe00a853915d6161c1cc80791d7602fc77a84c70aba18d46d78be881a7118c09c40d18e32077c34d405b998a016a064c47f1dca084a060c21f0a5e338c49b8bc504260fc41f7861908fe31f205fc0150a720e6403d8a590c5502d61228bbd18c5028614d8bc6812f075c27e8bfa812705246808403016a011c660811f17fa05b407482c901ad01d63be8753079609e468a405599f60562018cc8102dd00be5c880a8805700540ec81dd0065009e00a89dd1dbe195a012c34d179d008e1a883a2803f0d445e140158656009401180e7004600941958015003e233200ac0150b6616e447080d51149007e2888354802b007c0118025002a025c28b88810d2619fc45d82e105ee238c2148b5e803f007c14c829b0522009c01180250a3a145c40940278046009c15387fc804f009424a80750f6d007e0698023004a007c0138517054d009e00f80230b8a316c012801506e60dc4195802b0a2214142ae8b4f16c6009c1ec8b65005e2d7c32782c90c2100be196832b086a0f8401185c518b617c446a82f3115a12f425d83d1199100ae1538022803f025c01180250062007c288851d0a2e09a2013c01506e60da476e4023804a0dcc1958023004e00ac017855d09f60d52017c02b00460054197832b0b121634268402b8046009400a841d0141009e7788023804a009c211802311ae00bc46c85ab004e00ac012849510220a7c1a480150cba0dc41958093062e1a5434188b511b602fc3ec842f08362d441be839f0e621ca437e871b04c20cf42ee81cb05fe015467340bf80560b6441540938046009c0158025092a204443e82591086008c43e802502221ed40bc802502221ed441587d9011a036c0b987ee805f009c011802b10560054346868b116a00bc17287d8805f05f443e402b804a12545b18031003e0864049810c804f008c012802705162352013c0270046009401584fb11a900ae0178031003e070406983d90e022ce2013c02f002a0cbc19580d906060ef401380a1021e0f64268802b0c9a0aba050c02311a900be011802506920cac1ab802f01462d3c56d837d1aa60e1a017c32b169e0864011802506920df40178d53067900be1be8025069200046798aac804f126c5bd40238192034401180a1004a005432e8373065e0cac013802f106220cc0608561024216ac28685cf0ff20d6425681cd053e222c0328195181100be01380d1002a00bc2c4858d0aae2df4012834906e6342405f872b168a1adc3798de11d7e2aca05fc02506921bda033ceeb0e5500be011837301a215741c485f1004e0b4c0688067002a197446f88e1049a2202011c0c91de2008c09380a1004a0d2400a832b01c202340648027005e16345aa85ed156500be01180e1019202fc012801f005e041c08880dc820f0dcc2ae8425020d038605f80c9004a00541b9801f005e0cac06085610a1a12541ac8e0b00e225242e680dc817f008c09380a1004a005419580c9004e038424a858d017e0d64584808d00e2189440e80c11c161e944a480c70b3503860648027004602840128349002a0dcc196832b01c22c2458086250352157404684a3153e3a2408384610f91041e083801481c30324013802300ce00541b980d10aba1584070810785b21a72070c425004a044400a865d01c2217c42e87a710aa0b6c0f7877b154a1d2c083808d002a197416c814f059a214408582bb109d038604680150cba038445388a90b621e543bd874b02260b640a782cd10e6042c15d88668227005432e84110c4503860128111002a19742de80c70f761ee43ca877b154a1d2c07081078822186c2cb83ba81c30094088808d002a197416c814f059a1eb408582bb0f55034677880c980ce2d8a011c0c90045009e06880a10966009401384950aae23ba013c0d109b60094013889f00e631c2064c025003e00bc08880d68047019c05084b3002a) (ReplayFast.packedGroup 6 0x4b209dc20f04bd046e26d82031d5229c453b813109b60cc41ac81e7125a0234012c21b1349000e0c480031a0e04ea001c04715e60624012832506fa1ddc3958cf107e61cc437e86d9008e29ac1b08d0503da000c5868ce3161632b47678127161e046c18e820d04c9036e729839e804b036c012813b808e0782012c37d19f21cb4357804715f20094535406d8a7203341ca856302260b8c31e840514c60712023c07f008e0d2c7238008808f01b40a4807f1a02086402387750e621bf439686af1c8e0cc403280e909b607b4101806b04ca05e41ae892c81cb119c03440479c8e0df409d839f0e5630a402380e500fe03a426d81d300fe03a41be839f0e5630a40368d01043214bc5dd8a768277039402381dc81cb33ac023806d1a02086403f823f1c8e014c1be80e91a8e2d1a023c06d008e3b4a036c07f066201b4050c34b001d01b609d81891a222b743638b6d00da1ddc39686af0e521c6c39886fd0e561bcc614837d064a07b41b08cd71a3a01ac00284b9096a0394297821f19c624dc5e28cdf042e09941d385ff0b6608f4050413b9c8e04ec68881890d8e05f20d1c49103ce068c27a82650b620a5c135831d110d05f60be87770e5630a40e9c0a315c235345e2417d86620d64101810908da05f453b81ed19ae26ec4da84b30b2a1a3c4dc417d8662079c0be81d186b22a1c0848cda839701fc1988d07001d062603f8331001d04ee03f833109b6003a066c39502750326203811280270e5c74b400f81d2003c0098aac816308c4644401396ba004c0eb8b5d002602c474c818908da0df419283a1019a1caa058cb5d00260324058818981462b7a058c37d19f2159c0ca80b1150903265ae837d19f21cac0098325019203362978ce319e21cac6148937043e185c20a81d501462b942c5822f02822502064cb5d002611b410f822f06ae0742058c72b0a5e30a45e28937043e1864394871b0e561bcc0648d6a802703345bd80cd002602441be86c71d9602c206dc37d01b633e209dc4070a82044a009c01315be35cc57740138026033405189c306fa33e45b186c7150a1cb435780511d4e2c22066cd7316c5004e5b68d7316d5003e074800f0026033409d8b5d08da2d9475e8d7682772ba4571837d064a38b4568822f0282391c1278453159a087c09a893e802703a40078013019b2afc54e8eab156d004e5ae801316fa3aac56f401396c6004c75580cb88da0df41928d770a661cac6788ecb15a1004e251846d06fa0c94571845317821b0c0ef8ecb164d003e0fe80e90396003c5638ab107da11b409d8d76801f004c066846d06fa0c940e981f51aee1ca4065846d1aee1cac3798189026a090400741f581462a220e9c37d064a0144777872b0e521cb437986af1d4e074c065818988da2c1c117818883a73bbc395837d064a39445bb413b99461caa066c013019a04ec10481d316c504ee1928eef0e5207d409d80cb16e507d619280cb16e904ee1a6837d1dde014439686af1d4e1cac39e846d064a32b4251812703be04ec23286131bc214a41cd413b964204ec58340cd819a2e040e980a31535074e23681fe819b2e045be80511dde1cb43578ea709462c4c777872b08da0df41928cad03be04ec59740c38482338c21e8c828027004c036c0a31501004e7238b9700a20d341d1872d0d5e3a9c588400f9aee1cc43a3852b0ad61bf439586f300da30a410f8d6f002606e449b825f1b4e00140078413018603320e5c1fd03ea03a40e9846d06fa0c9455b852b1c5a35dc551873102be1d1c6c689c1153e3a6c5348e09047215ac25e8d770e621bf439586f300da30a410f8d6f002624dc0e581b883fb03a40e98abe83eb03a40e98abf08da0df419281f5156e2ad45598a690ade01140fd8d770a661cac6788aa302be38241188c750382275c625827503220c2c71341f586fa0c940288eef0e561cb43578ea7156e2a7c6c68aa30a6633c20c4cd6f037212240c48c8c83a707d40e98b5d01460df41928a891c5a07f20e9c1d31d360df41928e47161a38b47658af283a73a6c0e941f583ea0804104c0a3150908065be8b6b1dde1cac65183f31d962c8a0facc4103ea2d8c0ffc37d064a128c0518a8107421cac0ef81fd9d9629c20fac051069a0df40fa8b6d19f21cb43578ea71c8e2c2a0fac4a300a20d341be832507461cac39686af1d4e074c0ef8ecb1639077e39e8cad024e33c41f985290842184c6f041d39c8e2c120b8c5390b0e05b469e817081d32ab4004c00901d207d40ef81d31c9a014c7708b4283bf07d40fe8b3316be2d8c73a86c50d5e00940ef41fd96c62b6c05f8b6083eb074c0fa8e4d166507d603c815916c507be03c8159168d04861ca83fd00f204842a08149078210b20e6c5390c6903a607481cd03a6334459941e181462b3a0e9cb331bba060453f41cd839a39345a441cd969237740e68a9481d3002407481d317421b245a341d3801203a40e981df94fe07660208ed283a7024453340e981d2074c0ec81dd95de028c54941d99d6a2e820e9cb4701d32ccc11a80e8839b028c57840e9954229fc01286ad0de636845b240699b2601a2060c1b314ed00260e980e90012030423681cd1551074e00480c1157d07464f38e4913d103a60048ac50183074c0e880c101d2075e2368ca681d311b41be83a10e5606cc1be832501d1)) (q (ReplayFast.packedGroup 6 0xc601889dc812b16242ab8e7c810300cc1d880bc80a70e6403d8577004e0c54017403b82da0054243403784362a9a018c28717f621fa004c2311929000600080e680070e64670816c8003000c7588009006200dc06280010256011458e808115b5000601880c5006e0004115837d010a1adc3958c3b1b062d9c5af814b00020df401b822b010a1adc39583a108c21af45fc803b00ca00240ca83250662014c49b8b650c260664219408180f6015c63b4031810200c401b4081806e196c000837d006e02040628009012a0c9456d834900ca0654029804503f6015c03b822b010a1adc3958c3b074211a45b28b5f16ce017438c858b048e0342062c001006e0df41158ded16b902060408000812b000408d8081806e0df401dc22b012900065b180090002043401d40538a66087412080850d7a1ad435b86fd0e8e1bd4386872b04be369c1308e210ada08546bb80c50cd210dc5d586ea8077046c029803706fa006a000c037000200c60998b02803708747604001960600dc029803b066200c4004800101021adc39586b90d9e1ad436085670f1234241a48adb094607ec022807b00ae01dc07a801b006639a40c784d90a4616345b3400180a62d8401b834b096e34240008c8082370d2c5b0410f899e256a029cb630236043c09a80530012128c0fd803706fa04ec10e8d890d861adc677812c8277002425181fb0b0e14e4060855d02760d244e98c73184e112a09dc0090946325410c8d31006e08fc3c6413580122d946378ada82372d8c08d810e825b02c4586411b8012046c5b2834903f6161c4e984a3046231d44f18c72823700dc1be8b5d1d8a33e2087cb6316c2046c3bb872b0d6e341c01b8009186a2d9411886410a7234fc08a84a7093e04b4139814b021d04b6566876902d9046e5b08b5d069600dc7628d30822b08c473b40e982da02a2073c0030159038630c848f0a95032e0f5831b04c903261fb817e811f08c404740c18b120732059c53d019100ae0158c3e8143082c1324009806e2ccc004837d06963ae2047c5891ad1010e6948e0e801300dc599800919521af437a8da0801300245b2403f8d6e1bcc75f400981d2000c1be833100122ccc01e8ca9044e1af435a86b717f21bd45df872b007e10442b38b6102e22d8c5168d8316be11c45b3858b0e320664328815102be2c7411b812b022a0ae44fc89ef0b3a16d469c403f801203a45998c43044e29fc02b8ca90d6e1cac35d873f0d7a1bd41cc807b06fa2d845ae8df516ce37bc5b1808f16be19440078be9047233e42368137199e00fc1a48b0300861dc401980b3198d023e0748b3319521adc707400980122b6a01fc18b007a084463f85fd06ca14d435f841f0b6a0edc38b87910c390026004803780062ab2007c53918b900265998ca11951000e004834b001e000a004c0370012060201bc0cb1d3629fa004cd07000600240a1803f195a00da01fc0031b4a000c004814303920104047821900fe03a4675805317aa32cc5c080e1000607bc5a6403780fe03a2001c03f00063b2c01b405187da118c3ae8d84806f00dc01fc07f0662028201bc03703962b740518009006e00fc0c484db040629ec0968b6d09b60cc41ac89bb1502324c1a786af16de1cb40b28589008f2e8c1d1403f968200de0e58189006e011c02080a3001200fc21f8ae0808f00dc26d8009008e0df41988359040633e439686af192629ac0a0813503ce24b201bc1b3008e2be401b8a76807f124423687770e621a8437e872b185200fc11481e7190a04d40738bbb04ca13d46ed86190c2a14b418d83b704de177201fc37d073e1cc435086fd0e561b9411481a2801f01fc08d40098006369402380091bba3a6c57c4009866201fc00480510a8605240a9813b06fa0e7c39586e5001e0304114803f09223ada0a9c37d073e1ca4360804715e633940f0414989b6080c53b81e703a101460018da50292014403283310006011c03f800909b607b45b18359040626ec0a98af31d4e334c3578b270e5a16247318b2882a70194198807f001207b426d820306b2011c0a68235125a2694094821b15f105260018da5029229c4592807f0012000c03c81d500a62f546598b2102b22c9a0a4c0030292054c0be8da5000505f60ee833100fe002426d81291da605340208359040624b40f38a7682a7052402381e114d50526001807f001e046e6d280e881c3079c070400f99ca1b0439487768007000c023807f06622c1458f800f1d522a043bb87290d8233940e740db8b66122c6f140cb808e2c0a001c0030312032c06d8ea9164a29c467581d481b706243bb87310dfa1cac36c873d00060df41928cf1191630dc17c846d1c62054c1db83b90bfa14d4106820f04be369c3b181e30d45032e0c487770e521b040018ea90196052453840cb81b606243bb87310dfa1cac36c80031d520df41928cf1186e375c53f80a3019608341078ae3189e3b3c5724037806e11b40cb40db8312000c08d80db02772c9458b812d89221b3206dc12d07e60df419280db168d04b63bb872b0db230dc192837d19e21cc437e81e7043604ea08dc1890006046c3bb87290d8204b40a4c0a319362b42096c11b025a375c0d9412d8eee1cac192837d19e214a409883f30a861cc435086fd0e7a079c2368e3108420edc1dc82350c26158c24484f1096a) (q (ReplayFast.packedGroup 6 0x1a41bb800f046202ac02f80190b460ec409e807d05d10066007823100c201a400c80ab00be1b1c1bb8391081e183c174813d01da028200cc00f0462018400c80691d9a029c012827305d2183c03ec10d058101a629c8c7902da0292030c00f046214ec29c807d1956102c206863b1b0e022200cc00f04623b3429c80690ac618f43168139003232ac00bc40f075a0d7c5d480171a260184633826d1dda02ba00cc01900521c1c0e08eed1a1901a600782311d9a01a4316855502d6361c655816f875a39fc05540698362003c1188ecd1a1e01a465584a7015603740b780b7036e06ac142808082df1dbc2f482e90502183c160416b9b761e0a034c0190052153c0b54025804a01a20afca27133205cc48d41398ede306c0df410d861a092205bc9e101a61e14086825b145619ac519407187220164655813901aa361c0d780b7075a01c45d441538aee054a06ec5771d42277206ac059008a00cc06a8caa816f016402284a7016e03741d58e1902de0d0401480730379020603d805f010205b2025ceed0552012a0acc07d0345046602c83910ae204641a3402380c6008a0a9ca2104ae28120a4c39101820922012c02516fd05065068a0b141d04c64ed89cf139104a6498896912ce25ac52086ef128d046e1c883db080a0d1c2b8845e8203119c235821d159503962038dce81af0e442b8819881a727ec5158a5b0cc628a2066c1db04961602062c69d0c9a327205fc36f0b01012e14280bf040900b602581c3005a063c06b8101196d030618a83110b0102fe5da84a081430d7c1a0406995722de45b88b0f06fe034a012c3511515007600e80ff0ecd008e7018cb51751003e007800100d22cc2007c00f00d20004546800100d2008c0c480251a9200e403c8159017e2d4c0f2838b15b100960348001166201a40c48023001e000410189c306b229f4767807902b200945a98ad901ca2d6a012c2350d8e01e40ac8153009e07a40124069831201e40118159072232ac1ff8069039e055c06040698312008c29c8df700f205640078069168a1b1c53b8351166e2c5c36d8af880d3003c0c480230406028429c8235029a1b1c03c8df702b207cc06281e700d229c436d8a6a818b2a6453a86db14dd028600781890046080c29c82351cee12240a686c71bee01e40ac804f06a207a401c821b19ee249c37386b10e6238540bd83a280d32c84583821b0252249a027cb0916e61b5c59140238002008c59881891d9e08d403c8cab009e01a40e7404f838a008c0078a790312008c5a28ecf0d8e003c1a8804f14f62bf45a58471039a0e8a027c18900462d141a88079195608d4007853908da0e8c0278731019a101435089af0966133476384f10b4e1224044c63d0ac5013e0c48ecf08f2008c2368b4506a2003c101805f1d8e013c23686c7018a02245268930809f0e8c39686af00d6202c39886fd0e561b1c0a0893101f22bfc69481790141008e0078001009e29f40278189046a008c034800f0002270c5a886c716aa2f0c39686af1c2a03e458040c78c7a169a027c04f001e2a4400780ab001e0624011804f046a01a429c8079072a044c20280cd135e07cc23684b3099a169c31e8e1109120e8c39886a1150a025e0f384f0809f008c0c48235009e01a629c8079072a044c2028148809f013c5cc83510366062411a8ecf0046013c0078a9717320d4429c8079072a044c20280cd135e12cc26685a70c7a384424484f10d421cc40c2404f8072062429c807900460e5408983eb02ca3b3c11a86c7001e025c0f9804f03d21b745728acd15a211ac0348c130262002c395872d0e7a1b94357841f0842385430980c71c2212240d3404f95be2dfc0278196812f003c0c480230a7201e41ca8113080a033411a805f135e13342d3863d0ac215cc45b84510391008e0078001004629f400780231502003c0c480231d9e01e465581cf15162a0c5428d850e621bf40f38174804700040118b510046062400081cb012e057c0f28ad9009e046a04bc235192a161c7678539073205b4670847908da025c27d8d4903ca26d20e5c1891d9e072a011c1891d9e01e465581cf0d8e003c0e88a9716d62e8c5828351039a008a0e8c1891d9e01e465581cf0397003c23c81ca839f0e4429c8587099233820e5c46d046a080c76381ca839b03e46ad41cb8436269a0e4c35f1751071600780aa81cb013c07241b386c62b720d1c63b1955067626284f2833311541a3419788d601a20c9c3830d821c8c2218d348313003c05640d186ba11d44da400f966603440518aad030629245b08ca90d6e1cac35e86fd044e30f40f382391b06387c0078b5e830700045a740c580f208d406240d195b602a40208ed301a106062348b5e81a302a409b8180818b14e463c8391018a158c09c80d083032c743558b5c8107089c041417f88e211a45c9417d9a5a2d52068c0d1081e0eb4523400f801e2d9a0b8c6fd1931057e1bf838315cd05761188e0682b718b42074153880605b20a4c0cd181a32520a1c16d0802030424f84a714bd04ee066819c826f010421f4135826e36ac35e86bb0dfa1b84096c31d04c232f40c1412b82b605744eb83d51c72381a08dc23f043633b2062ce05018904364f0825b145e3b5451840e785aa0c146c5824a81a3103c0c983b1006503162d2840f0b3e12b205ec6771a19) (ReplayFast.packedGroup 6 0x158a010cabd171a006409a40038006008403d800f0047129c24f80228043000c054800f072a14e40104027815214e403c813a804714e409d402180f2018408940038a72000c2c4855d001e009c02280210006162400b8539093e129c0d6802300f60e6402b814302da00cc01484ca8047003c01180208053182c31d83b1081d009e0078021046602b2010cd3f0007003c0018da5001e08c4001800f0a72158c24f80208007000c00b800f000214e40138079195a08cc6f080a308f2343c5d18b5b005e038c073803b028200a4098825513ea27dc32f89f2805301cc014402f804e003c5d185391bc211e400b800117d60d540be8a3b144219b451c4027801e08c401385390ac500a60be8028804f003c24f80170a7201940178557015201ec1cc844f004d00be0328883001e129c24f8003008a005c0008539005e02a41cc805708f22e8c5ad8053089e295c1908bc903ee38ea017c5e9196200ba032c01706aa005c0008beb08f22e8c032802916b5019600b800102f9000e00180ad1b4a003a00cc46b1719000e007853904ba005c00083591386000c5ad8479003202ac5d1816d173a00a200cc00f015a11e41198d0f00f2000400b8b5b0006270c1ac84a7093e01942ba811f004e18ec7768ba301a21b1c00c4065819e00a45158a2280772e7408f402f84da0ba2014ca3d1476197c51c4003802e003c4e18359094e32c4460800308f22e8c04a89b504b62882001c00f0a72000c11985608007005c27c85390006029a00bc00f002e00a41c884c917d218042c3853910fe128c29d802f033619440e3852118e616fc6aa89750b4d00be2c383910a72132443f8be909462fc429d8d0d017a34ec33c8e61018a07e40e383dd011500a600b85870a72003c251855c804708cc0544017801e005c29d8539022a3694010c4a70ed203a200ec5df1dda0aa45da8444802f003c29d83910a7208c400b8059003a023c011847d0042013c1908309060e0274040836d0236031a010c00f005207dc11889d700b20084039828d07be2ea2014c00f008a08c44eb815d189607040148025072201640548163198a0a3407983df0f1d0096118806d1959008e29c800f003a0094034804f011e2e8c23c801700ca0e446da803b00460c1c0174069995a0b746f0403b809e023c11881950a7206fc0588c4b0ede0b5c16182d51bc238442b28123184a23140944025803a005c0448025004301641c8807317ce2ea401083ad195605b46dc4021801e08c429d80690ae600840078231072214e46f080a9005e04ac08682e91b660bb2012c391001e08c4044801d189602c40df8025011e2e8c23c801700b201140508347078e2d9c038862d05c635c465683b30152102c68180dd007502860078231008a070401482890a720f8c1d68c788113007400b80890047003c118839100b238e40fb853b0a7201cc5f38ba900460f740348573005e01e47658de102b632aa044c00f0462005c00e89d7072201640ae828d011203ac3c74089801e005c00e80b1008a08c41e389d7072201640ae828d189606fc012808f174611e403b834901120d1c050862d05c638046b88cad19ea00ea050c5391bc201c458a8ccb1591022600e800f016208c40df8025011e2e8c23c8017008a0e4429d853901de0f740348d710c5a3784708802f0aee02dc3088b9f05960afc4628a40804b003c118801d011e0092040c5390c5a0af407240718aca15c4069403b918a043c5208b9e803b00740078539007601846dc8c78803b003c1188ecd094e0204658853b02b20e4429c801d06120c1c04e82490aaa2e8c23c8b6715a6267c4ce865f133500760078231002e3b34253808108f214ec0ac839100022e8c2ef832105060a3c6d4826d055600a46558027003a155416e8071015e23144b2401d82d2019411880891b0e0b041d683ab003902260b480650b46081c30783e3003b0074177814f01462b4c4c888ff13260f5c4c14081801e08c400b8081036a06ac04480a1183a0352050c62d057a0ba2044c00f03560e4429c80890c5a155470080bf01a902260078231035606d41748c1d0141020600782311d9a11e400b83910a722fac5d180810112155406081490a76129c0ac8ad3133102260078231002e3b345f580888103003c29d84a702b20204118839100b214e4052862d0aaa38046c381db0b020a3405c82c1015e03341b7816d027a0eac17380ff029d02be29c80a30199029600782311d9a02265d184791a1e022408c80b716cd020602c804504620e441408da904da00a415a8081195618b420783ad0f1d0286655860f01a90226412887704b62022040c231037a0ba401482c10c1e32aa03eca2713e2096c4e340698aca008631e8e0c802f003c034808f08fa005c00782310a7614e4034855f0ac618f431685a707220f6c202845b18f2116401080d680d3005c007803b015501862028456809f0aa40ae40258ede2fcc0df4017801e08c4766847500c2005c00782311d9a14e42b380ad00f232b402486c7015632ac16382dd0bbe2e746f08d0f0102038c0d5802506922e8c0278019139a26ac4d389c9139616ac17d404f803204c2012ce811ab1006600c8a6b14e21b6c541401983da013a00bc00f04623b3423a8061001e08c429c80190ac618b400b80688033018403480190c5a05bc207401980c2)))) (q (q (ReplayFast.packedGroup 6 0x12cc0268c911a1100d60c5821b1d65007601a8a7e8037007400d4035806a02aa030c5a70ca6018201acb63004a020401a8003009201b4255806d0702017c1c980690e621ca439987470e461b8c71084b3068e0f3c6d28381172e020c5b484411d962c7a041c4a3195a049c11989e3010501b61c08085135e07cc0364085870232b4093823300be0e4c03487310e661d1c3718e2109660d1c1ed8bdb1b4a2d74041cb67030e1b1c02a40699c2636945ae4035814e00d45b1401b870201a400d403580062d941c0803500362ab201ac38106923b0c55684b3006a35d2040cb63000601f65b280739d6a2cca038cd011b4603b2037c3811c6a368425986f51d861cc46fc406d89660442034c34918c901960008003171501861ca83db0992315a02dc39300be01ec0ab83db1caa356201dc469158100be2998220804b000c5b240058cba162c5b1802f16be001401d80ab16ce0dfc208802508d2360c395872918521c8c2978d6f126e16cc58e8e4f1c2e17cc19483271bc5015607c8b02804b18e46d2800106fe01e4201809b1bce304423083a10e561bcc0128b4f0726044c294821f06fe11841d087310dfa1cac3798d6d04a600045a7839304be2ccc4ea8241033e01545b2402594fa29dc0128da10726067c5448055868a3912029cec7137500ee0568005800a009e0518b5f08d200566538ada800b00ec5af837f005e1044000846907421cac398872918521b6437e87230152001400a8aab15460e4c1fc8c7b1c9e110454f83cf04e6174c07e8ab31ade24dc67180cb091e17cc13b8858802b00041bf83a10e5630a435b8045082208ac5168085000e049c1bc8273004e014c1c985d319fa35bc2ce8b230b66122c00a40539a4a2c6a01fcd25163900162348005155900561bf80c91bca338a002c10b06fe0e8439586f318521adc208822b145a00140038d6f0b3a032400a8d1f0b66187c11e8d331b8500ee01f80a3007e00bc5af805706fe000401d84691b061cac39887290d6e1a843918053154e2aac551839308820f3c1a38d590ba612cc1a48ab31a86025a029ca5d1a4a2c5a01dce8d06fe10440a28237105a11a46c1872b0e5230a402d8055154e2adc01d8e851c860494029405b828a3a34416800100aa2aac5248d431add01565168cdd1d0d00fe054802f16be2a8410c805502ce2b4c01f8453049e25fa01fc05b06d60dd41f5846900020dfc1d0804b0e5229240c9803e80ab2a8410c84030126016c229824f00aa21140a6837f0c7230446f3846107421cac39887290dfa1d1c3608261062e01840a88345013228240618ae280c3388c258830f0176068434b405b80f20dfc23480010742012c3958a4918f230a4294854d194e353202acae5009e2e0a029c3f51d1d013e234804e80a30d24675400b98561d6c0058e3c805f00bc5b1404f80aa35da017cb5d005e2d7a025cca715b100961018109004900fe0848d4d11961c3a012ca77004a2a1201ec3911c8900be6c2872b08c60dfc017403b905a30ba017c3ed005d00c60008b88805f338c23b88b88057000455d4029892206945ee4027917a0ea406f402589223512011c2431cbd008624881e7007a1ba200ec03f0ec9003e01f872a801300f404140038006002400740198446041a004c4a30011005e1c7819a802b14bc1124003800618dc001800f002a005c16e8cac802f000c3208015001e02a403d8021004600bc0078001002e000c054807b0042008c00a8399037614e44e183590032009400e80268043003c00b8003002a02a40108029004e0aa40d44029873214e404e8028804f156416b81be804b012c4ec40218aaa00c200ac03b002a01e40078049004e009200ac0030c8200ec1ca80270002005c001800f0a7202b402280a900f6015c0278b5b1c5e00840158051002a05b420281f103ee18f402d85a709ae392a028c1f103ee015c717804f00f601141ca8e39198a016c0398735090615e4078845f0462340a015c0510ab206fc625816501620b8c01588c502390146451848304620702010cabd043a008200cca8f172a2af400c83a3006a30b2027c6d511d2057201dc0030c82003c0278cad024e000400b8003007623a4309847900a201844e183591dda34345d1805280c3003c0278ba3007601cc00080170006184c65681270a72009c76d805108f208cc474817d00ca054c4f34051972601445c7404f80061904007823108f202a4030803b0002005c0018b5b1746013c0008017000623a4032c07302fa014a030c001002e000c5ad803b11d23bb4686847506b2270c032810100a728e45108667019d00ee0078027000600ec2ac81bf00a60b8c6564053801e009c0008017000600ec2ac8c67189614e4030807b02da014c05680451cd206fc3b785cb022a02c41718b5b08f22e8c087863b118901964e1835913ce27ac33889de80c3003c00b8001000600ec2ac8027014e0d5402281c10322275c0df876f14ca2e1a027cd0d062a0c4c62a403b804e003c1188bd6804f14e4007849f094e00ec09d807b004d00ee00080170006155400784c10ab600c4027806102fa02a4656807300de00ec6d1842702ce05fc0af4061800615542ad864108f22e8c03e404f802e000c2aa80ab006314e41cc816d0062132a01dc479174628da017c0571c5e00a602783208007003c29c80030462) (q (ReplayFast.packedGroup 5 0x8c3b587470dfe1b2c3988261071a05dc1d0400d87b618a418f86990d2e112426988b6801701fc0544005800a29fa003c23f00162f12002c0ad000a001c6d28203001a0d440f680130039001e008800d06a207b400385670002007400b872b0e621cb461486fd0d421abc03580f701f203ec582846d043e14bc5e28c491c3e097c070848b063208ec5d987110ef21d5c2ee819c802f003400f8b5c80230034723814706a207b4002801d0406005c39587310e5a004461486fd0d5e2cd403580f701f603d4236801d043e14bc49b825f1c3e099411e823b167a098c0bc870b12621efc3ce8681008636f449e4017803a007c3b08b348027150c084835f13aa26da008c72d0d5e1cac37281ed045200e4014400d800a2d82003c011003a150c002858f00022d544e1835916b207b43bf800d0e561ca439686af00d603d407c8da516022d4466180071635004600b80ab003a150c002858f06be07cc6ac8ec30966003402484ab16ca39bc11c88b70892310451b400d8406014a003c381003a14ac1f98cf1001a001c5ef4005815a02ac0008b4f003a150c0088013000a363c1a480311b4a00740c0803d166500c60088013003a150c002856700621cac6148b5d1cb62d9a01ecb670452079418e8c488027004c00bcda500f9004e03e81950022360426d8001003a2e5c1d0872b0e6230a43798747008e2d92008c0ad015600446d2818300be01e400883fd071e044c00e807316ca13246c7853f007a0f6c10f8b3303ca040c11c88b7022e11540908cd90afa041402a808d0a362412008c0ab0306017c00884c90f0e058c01e8017002601740e3828d093a0f6c1178e2504e21434030401380222ccc0f28039003a08a40c1805f007a0f6c3c3834902c613242b3838f02061ba411c88b70026045c22a85850afa15042c5851b0a2e0b0461c89c9135631244e289cd0bf6199c03a8de88023060c0088b6516ba0e040ca84db00020074709872b0e6230a43798747008d004602f801d16ca2ccc11481e516ba384c008873102e2004a008c1e5003a08a41c0852b1c261cc437e825f047222dc0a880111639011e5e289370b6606e4710818d1dce35ea018c031000a363c1a4804680632dbc6c28b76803b0004018801d151900c600e8031000200740018b8b00d20194000801d1b4a01b2032c01d00ca01a4040801d13863424000872d0d5e2d540f6806b01f21b1c5804081800200745c2808100d200742518cad024e08cc1c080011b361ccc37186c713c62c046ae8b5a81030074000806d9d6a2cfa034c01d00022aac0018b59070221b46a48e9e806b079c01a404d8706086c71a80b501b2) (ReplayFast.packedGroup 4 0x1c1c1809100060e3c22985d3068612cc667800d00f20104019807104321c72006c0370019006601a8b60802b00940034013805e2cca006c00700062a9c38e8ab6800f2d8c002800700322b6c006801f030629245b2400d800e006456d8013000a015c03d801d030600340108b0316ca009c35b872b074600541a48022804f0014022822b1b5600fc63b8b5c804735640318c451c5e3872010c00500ae11b42388b5d03022c0c5b28b67027e1c64717803f02c21af471c8bf9029609cc697802c801b001402b8183072601141158c3502661af435d86b70dfa1b843958d8316be2d845b28e2f00420e8c096834916ce35647618d7900c619441ef828d1c7201dc159800c804330d435a8bbf0d7a2fe4099846108da11c45ae8b670ca21c6417e8151163a04bc60b85ff07f6021c06d859c803f006c0c14013800a060c0098a4916ca00760c180070032006c56d40198122002c003401784860e340bb8260802b360c5af4013800e2ccc0108b608023028c0024007800e2ab40138004800f001c00280a31559001e0038b5d08da0052003c011155a00146d280a315b600040028383169e29244ea800680232ab45b28da5000a2a840a6821901460004009838f15b6001400884b300a22f9a009cb3100962b6423080190c26027a008c3810486))) (q (ReplayFast.packedGroup 3 0x16c1ed806f155201140fd82311ae1000600a8009001e003400480011a12006c0be400980122ab40088ada801b2b6c004c007004a02440058009001a2ab404880070006114c1c180050e521b0404c8155026e2c72004c009155a2a8400240098012001c1198aac801b384c5ae4009802a00340048b32801b00341c18007000a004c5cb83a10e521b04027838d02aa2b0409b8b2a802700341c180170026019c6cd40138002004c5c24017801a001c0028aa900822d04355843f163100260048ca9044e1af435a86fd0d82005a009c38f009900361c18013000e00145998183003200340ec804f15610036002805906a6) (q (ReplayFast.packedGroup 1 0x343198381001e0002004c005001a028c002800d07020004004803b001f0e84398874700560d4c6324009800e003403d8001000a0e5c059802b0ba6) (ReplayFast.packedGroup 0 0x700062d94002801f000100160058001800a00340518009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19978 : (runProg 6 (evenMask 217) (s19978,get4 s19978 0) p19978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h34 h38 h44 h56 h72 h80 h85 h94 h98 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6541 u34 34) u44 44) u98 98) u108 108)
  have u89 := (R (R (R (R Z6542 u34 34) u44 44) u98 98) u108 108)
  have u59 := (R (R (R (R Z6543 u34 34) u44 44) u98 98) u108 108)
  have u123 := (R (R (R (R Z6544 u34 34) u44 44) u98 98) u108 108)
  have u40 := (R (R (R (R (R Z7741 u34 34) u44 44) u98 98) u104 104) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s19978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4272,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1037 u88 88),Z5527,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4540 u56 56),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),(R (R Z6842 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2516 121),Z3298⟩,⟨⟨Z605,Z4931,Z605,Z605⟩,⟨(R u27 Z1572 27),(R (R Z7248 u34 34) u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2679,Z3563⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5235,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z7766 u34 34) u98 98),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,Z2856,Z3862⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4332,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1101 21),Z5710,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2353 u38 38),(R Z3183 u30 30)⟩,⟨⟨Z352,Z4588,Z352,Z352⟩,⟨(R u27 Z1404 27),(R (R Z6910 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2578,Z3326⟩,⟨⟨Z668,Z5064,Z668,Z668⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7357 u34 34) u98 98),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2695,Z3663⟩,⟨⟨Z903,Z5300,Z903,Z903⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R Z7830 u44 44) u108 108),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,(R u121 Z2939 121),Z4056⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4396,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5775 u56 56),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,Z2404,(R u94 Z3204 94)⟩,⟨⟨Z462,Z4666,Z462,Z462⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7017 u44 44) u108 108),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R Z2618 u59 59),Z3382⟩,⟨⟨(R u94 Z705 94),(R Z5098 u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1813,(R (R Z7546 u44 44) u108 108),Z1813,Z1813⟩,(R u101 Z2740 101),Z3747⟩,⟨⟨Z932,Z5383,Z932,Z932⟩,Z2150,(R u121 Z2974 121),Z4128⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4468,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5853 u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,Z2435,Z3267⟩,⟨⟨Z511,(R Z4716 u56 56),Z511,Z511⟩,⟨(R u94 Z1544 94),(R (R Z7134 u34 34) u98 98),(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2651,Z3472⟩,⟨⟨Z768,Z5172,Z768,Z768⟩,⟨(R u37 Z1879 37),(R (R (R (R Z7750 u34 34) u44 44) u98 98) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2803 u102 102),Z3817⟩,⟨⟨Z989,Z5461,Z989,Z989⟩,(R (R Z2217 u108 108) u123 123),(R (R Z3077 u44 44) u59 59),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4286,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1044 21),(R Z5562 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨(R u72 Z284 72),Z4548,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1388 91),(R (R Z6846 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2541,Z3303⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4948 u56 56),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1586 91),(R (R Z7253 u34 34) u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2683,Z3572⟩,⟨⟨Z830,Z5244,Z830,Z830⟩,⟨(R u37 Z1972 37),(R (R Z7779 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2887,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4348,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1108 24),Z5735,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2374,(R u94 Z3188 94)⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4616,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1425 91),(R (R Z6952 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2588 u98 98),Z3341⟩,⟨⟨(R u16 Z672 16),Z5074,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7361 u34 34) u98 98),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2700,Z3689⟩,⟨⟨Z909,Z5328,Z909,Z909⟩,(R u121 Z2093 121),Z2946,Z4074⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4412,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1194,Z5780,Z1194,Z1194⟩,Z2415,(R Z3233 u59 59)⟩,⟨⟨Z478,Z4676,Z478,Z478⟩,⟨(R u94 Z1531 94),(R (R Z7021 u44 44) u108 108),(R u94 Z1531 94),(R u94 Z1531 94)⟩,Z2626,Z3388⟩,⟨⟨Z715,Z5113,Z715,Z715⟩,⟨Z1818,(R (R Z7550 u44 44) u108 108),Z1818,Z1818⟩,Z2771,Z3775⟩,⟨⟨Z936,Z5400,Z936,Z936⟩,(R (R Z2167 u98 98) u108 108),(R u121 Z2978 121),Z4144⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4496,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1329 u25 25) u30 30),(R (R Z6721 u34 34) u98 98),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,(R u40 (R u16 Z2444 16) 40),Z3274⟩,⟨⟨(R u91 Z544 91),Z4726,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1548 94),(R (R Z7152 u44 44) u108 108),(R u94 Z1548 94),(R u94 Z1548 94)⟩,Z2661,Z3496⟩,⟨⟨(R Z773 u80 80),Z5176,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 Z1894 101),(R (R Z7754 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2824,Z3824⟩,⟨⟨Z1005,(R Z5469 u56 56),Z1005,Z1005⟩,(R Z2222 u123 123),(R Z3100 u123 123),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4296,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5591,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2329,Z3155⟩,⟨⟨Z300,Z4560,Z300,Z300⟩,⟨(R u27 Z1395 27),(R (R Z6863 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2554,Z3308⟩,⟨⟨Z630,Z4995,Z630,Z630⟩,⟨(R u91 Z1596 91),(R (R Z7272 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2687,Z3579⟩,⟨⟨(R u65 Z866 65),Z5278,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1996 101),Z7789,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R Z2909 u88 88) u104 104),Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4360,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1139 94),Z5751,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R Z2380 u102 102),Z3195⟩,⟨⟨(R u1 Z411 1),Z4644,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1429 91),(R (R Z6996 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2593 u98 98),Z3357⟩,⟨⟨Z678,Z5081,Z678,Z678⟩,⟨Z1765,(R (R Z7522 u34 34) u98 98),Z1765,Z1765⟩,(R u37 Z2714 37),Z3694⟩,⟨⟨Z920,Z5370,Z920,Z920⟩,(R u121 Z2109 121),(R u57 Z2950 57),Z4088⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4428,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5787,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2421,Z3245⟩,⟨⟨Z498,Z4688,Z498,Z498⟩,⟨(R u94 Z1536 94),(R (R Z7058 u34 34) u98 98),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R Z2641 u123 123),Z3432⟩,⟨⟨Z724,Z5131,Z724,Z724⟩,⟨(R u40 Z1837 40),(R (R Z7735 u34 34) u98 98),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R (R Z2779 u38 38) u56 56),Z3786⟩,⟨⟨(R u91 Z964 91),(R Z5404 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2181,(R u121 Z2982 121),Z4156⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4516,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1348,(R (R Z6769 u34 34) u98 98),Z1348,Z1348⟩,(R u40 (R u16 Z2455 16) 40),Z3283⟩,⟨⟨(R u91 Z558 91),Z4908,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1552 94),(R (R Z7156 u44 44) u108 108),(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R Z2670 u56 56),Z3517⟩,⟨⟨(R u16 Z781 16),Z5184,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u101 Z1898 101),(R (R Z7758 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2837,Z3835⟩,⟨⟨Z1018,(R Z5490 u56 56),Z1018,Z1018⟩,(R u37 Z2284 37),Z3105,(R Z4240 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4312,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z5688,Z1095,Z1095⟩,Z2342,Z3175⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4576 u56 56),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1399 27),Z6874,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2565 u34 34),Z3313⟩,⟨⟨(R Z642 u5 5),Z5037,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R (R Z7313 u44 44) u108 108),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,Z2691,Z3620⟩,⟨⟨Z894,(R Z5294 u56 56),Z894,Z894⟩,⟨(R u101 Z2000 101),(R (R Z7819 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4376,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,Z5771,Z1148,Z1148⟩,Z2388,(R u94 Z3200 94)⟩,⟨⟨(R u65 Z447 65),(R Z4659 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1461 21),(R (R Z7000 u34 34) u98 98),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2604,Z3375⟩,⟨⟨Z689,Z5085,Z689,Z689⟩,⟨Z1775,(R (R Z7528 u34 34) u98 98),Z1775,Z1775⟩,(R u101 Z2729 101),Z3718⟩,⟨⟨Z927,Z5377,Z927,Z927⟩,Z2136,(R u57 Z2954 57),Z4112⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4455 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1206 24),(R Z5848 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2429,(R Z3262 u123 123)⟩,⟨⟨Z507,Z4704,Z507,Z507⟩,⟨(R u94 Z1540 94),(R (R Z7128 u34 34) u98 98),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R Z2646 u123 123),Z3443⟩,⟨⟨(R u16 Z733 16),Z5136,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z7739 u34 34) u98 98),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2794,Z3799⟩,⟨⟨(R u91 Z977 91),(R Z5412 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z2195 u44 44) u59 59),(R (R Z3073 u44 44) u59 59),Z4172⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4528,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1364 27),(R (R Z6799 u44 44) u108 108),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R (R Z2485 u80 80) u104 104),Z3294⟩,⟨⟨(R u16 Z576 16),Z4921,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1565 27),(R (R Z7205 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2675,Z3545⟩,⟨⟨(R u16 Z789 16),Z5196,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1903 101),(R (R Z7762 u34 34) u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2850,Z3858⟩,⟨⟨Z1030,(R Z5505 u56 56),Z1030,Z1030⟩,(R u37 Z2291 37),(R u57 Z3112 57),Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4276,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1038 u88 88),Z5529,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4542,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1380 91),(R (R Z6843 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2529 121),Z3299⟩,⟨⟨(R Z612 u80 80),Z4932,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1580 91),(R (R (R (R Z7250 u34 34) u44 44) u98 98) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2680,Z3564⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5240,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z7768 u34 34) u98 98),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,Z2857,Z3863⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4336,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1102 21),Z5714,(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2367,(R Z3184 u30 30)⟩,⟨⟨(R u72 Z380 72),Z4596,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1421 91),(R (R Z6922 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2580,Z3327⟩,⟨⟨Z669,Z5065,Z669,Z669⟩,⟨Z1659,(R (R Z7358 u34 34) u98 98),Z1659,Z1659⟩,Z2696,Z3665⟩,⟨⟨Z905,Z5304,Z905,Z905⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),Z7836,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,(R u121 Z2940 121),Z4060⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4404,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1158 24),Z5776,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2406,Z3205⟩,⟨⟨Z471,Z4668,Z471,Z471⟩,⟨(R u94 Z1527 94),(R (R Z7018 u44 44) u108 108),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R Z2619 u59 59),Z3384⟩,⟨⟨Z706,Z5103,Z706,Z706⟩,⟨Z1814,(R (R Z7547 u44 44) u108 108),Z1814,Z1814⟩,Z2753,Z3749⟩,⟨⟨Z933,Z5388,Z933,Z933⟩,Z2162,(R u121 Z2975 121),Z4132⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5854,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,(R u40 Z2437 40),Z3268⟩,⟨⟨(R u27 Z518 27),(R Z4720 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1545 94),(R (R Z7135 u34 34) u98 98),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2655,Z3475⟩,⟨⟨Z770,Z5173,Z770,Z770⟩,⟨(R u37 Z1880 37),(R (R (R (R Z7751 u34 34) u44 44) u98 98) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2804 u102 102),Z3818⟩,⟨⟨(R u24 Z996 24),Z5462,(R u24 Z996 24),(R u24 Z996 24)⟩,(R (R Z2219 u108 108) u123 123),Z3089,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4287,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1046 21),Z5569,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨⟨(R u72 Z285 72),Z4550,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1390 91),(R (R Z6847 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2542,Z3304⟩,⟨⟨Z618,Z4979,Z618,Z618⟩,⟨(R u91 Z1590 91),(R (R Z7254 u34 34) u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2684,Z3574⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5251,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1973 37),(R (R Z7780 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2890,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1111 24),Z5736,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R Z2376 u102 102),Z3192⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4620,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1426 91),(R (R Z6992 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2590 u98 98),Z3351⟩,⟨⟨(R u16 Z673 16),Z5076,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7378 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u37 Z2703 37),Z3690⟩,⟨⟨Z913,Z5356,Z913,Z913⟩,(R u121 Z2096 121),(R u57 Z2947 57),Z4076⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4416,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5782,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2416,(R Z3234 u59 59)⟩,⟨⟨Z480,(R Z4679 u56 56),Z480,Z480⟩,⟨(R u94 Z1532 94),Z7022,(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2627,Z3390⟩,⟨⟨(R u94 Z716 94),Z5115,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u40 Z1824 40),Z7556,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R (R Z2774 u38 38) u56 56),Z3776⟩,⟨⟨(R u27 Z941 27),Z5401,(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2168 u98 98),(R u121 Z2979 121),Z4148⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4500 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1330 u25 25) u30 30),(R (R Z6754 u34 34) u98 98),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,(R u40 Z2449 40),Z3276⟩,⟨⟨(R u91 Z548 91),Z4728,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1549 94),(R (R Z7153 u44 44) u108 108),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2662,Z3508⟩,⟨⟨(R Z774 u80 80),Z5177,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 Z1895 101),(R (R Z7755 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2829 u56 56),Z3825⟩,⟨⟨(R u24 Z1007 24),Z5470,(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2276,(R (R Z3101 u108 108) u123 123),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4300 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5595,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2335,Z3158⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4564,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),(R (R Z6866 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2559,Z3309⟩,⟨⟨Z634,Z4999,Z634,Z634⟩,⟨(R u91 Z1597 91),(R (R Z7276 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2688,Z3589⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5285,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u101 Z1997 101),Z7790,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z2910 u88 88) u104 104),Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4364,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,Z5752,Z1140,Z1140⟩,(R Z2381 u102 102),(R u94 Z3197 94)⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1430 91),(R (R Z6997 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2594,Z3359⟩,⟨⟨(R u16 Z682 16),Z5082,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1771,(R (R (R (R Z7524 u34 34) u44 44) u98 98) u108 108),Z1771,Z1771⟩,(R u37 (R u21 Z2716 21) 37),Z3696⟩,⟨⟨Z922,Z5372,Z922,Z922⟩,Z2112,(R u57 Z2951 57),Z4096⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4432,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),Z5788,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2424,Z3251⟩,⟨⟨Z501,Z4692,Z501,Z501⟩,⟨(R u94 Z1537 94),(R (R Z7061 u44 44) u108 108),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R Z2642 u123 123),Z3433⟩,⟨⟨(R u16 Z725 16),Z5132,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1854,(R (R Z7736 u34 34) u98 98),Z1854,Z1854⟩,Z2784,Z3787⟩,⟨⟨(R u91 Z967 91),Z5405,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2188,Z2998,Z4160⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4520,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u94 Z1350 94),(R (R Z6772 u44 44) u108 108),(R u94 Z1350 94),(R u94 Z1350 94)⟩,Z2464,Z3291⟩,⟨⟨Z560,Z4909,Z560,Z560⟩,⟨(R u27 Z1554 27),(R (R Z7178 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2672 u56 56),Z3519⟩,⟨⟨(R u16 Z783 16),Z5190,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1899 101),(R (R Z7759 u34 34) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2839,Z3837⟩,⟨⟨Z1019,Z5491,Z1019,Z1019⟩,(R u37 Z2285 37),(R u57 Z3106 57),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5690,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,Z2345,Z3179⟩,⟨⟨(R u72 Z331 72),Z4580,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1400 27),Z6879,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2568,Z3315⟩,⟨⟨(R Z643 u5 5),(R Z5038 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z7353 u34 34) u98 98),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,Z2692,Z3642⟩,⟨⟨Z896,Z5295,Z896,Z896⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R Z7820 u44 44) u108 108),(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,(R u121 Z2931 121),Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4380,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5772,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,Z2392,Z3201⟩,⟨⟨(R u65 Z450 65),(R Z4660 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R Z7002 u44 44) u108 108),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,Z2606,Z3376⟩,⟨⟨Z702,Z5086,Z702,Z702⟩,⟨Z1787,(R (R Z7529 u34 34) u98 98),Z1787,Z1787⟩,(R u101 Z2732 101),Z3719⟩,⟨⟨Z929,(R Z5378 u56 56),Z929,Z929⟩,(R (R Z2138 u34 34) u44 44),(R u57 Z2955 57),Z4116⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4456 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1212 24),Z5850,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2430,(R Z3263 u123 123)⟩,⟨⟨Z508,Z4708,Z508,Z508⟩,⟨(R u94 Z1541 94),(R (R (R (R Z7130 u34 34) u44 44) u98 98) u108 108),(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2647,Z3446⟩,⟨⟨Z761,Z5141,Z761,Z761⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7740 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2797,Z3810⟩,⟨⟨(R u91 Z980 91),Z5415,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2207,(R Z3074 u59 59),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4532,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1365 27),Z6800,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3295⟩,⟨⟨(R u16 Z582 16),Z4924,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1566 27),(R (R Z7208 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2676,Z3546⟩,⟨⟨(R u16 Z790 16),Z5201,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7763 u34 34) u98 98),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2853,Z3859⟩,⟨⟨Z1031,Z5506,Z1031,Z1031⟩,(R u37 Z2294 37),(R u57 Z3118 57),Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4280,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1040 u88 88),Z5544,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4544,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),(R (R Z6844 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2532 121),Z3301⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4937,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1584 91),(R (R Z7251 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2681,Z3568⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5241,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u37 Z1970 37),(R (R Z7776 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2858,Z3864⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4342,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1105 21),Z5716,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2368,Z3186⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4608 u56 56),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u91 Z1422 91),Z6926,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2582,Z3337⟩,⟨⟨Z670,Z5067,Z670,Z670⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7359 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2697,Z3668⟩,⟨⟨Z906,Z5317,Z906,Z906⟩,(R u57 Z2067 57),(R u121 Z2942 121),Z4064⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4407 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1164 21),Z5778,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2411,Z3211⟩,⟨⟨Z472,Z4670,Z472,Z472⟩,⟨(R u94 Z1528 94),(R (R Z7019 u44 44) u108 108),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R Z2620 u59 59),Z3385⟩,⟨⟨(R u94 Z707 94),Z5106,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1815,(R (R Z7548 u44 44) u108 108),Z1815,Z1815⟩,Z2758,Z3750⟩,⟨⟨Z934,Z5398,Z934,Z934⟩,(R (R Z2164 u98 98) u108 108),(R u121 Z2976 121),Z4136⟩⟩,⟨⟨⟨Z141,Z4476,Z141,Z141⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z5857 u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,(R u16 Z2439 16),Z3270⟩,⟨⟨(R u27 Z522 27),Z4722,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1546 94),(R (R Z7136 u34 34) u98 98),(R u94 Z1546 94),(R u94 Z1546 94)⟩,Z2656,Z3489⟩,⟨⟨(R Z771 u80 80),(R Z5174 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1885 37),(R (R (R (R Z7752 u34 34) u44 44) u98 98) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2805 u102 102),Z3820⟩,⟨⟨(R u24 Z1001 24),Z5463,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R (R Z2220 u108 108) u123 123),Z3096,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4288,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1051 21),Z5570,(R u21 Z1051 21),(R u21 Z1051 21)⟩,(R u101 Z2322 101),(R u121 Z3144 121)⟩,⟨⟨(R u72 Z287 72),Z4552,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6849 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2548,Z3305⟩,⟨⟨Z621,Z4983,Z621,Z621⟩,⟨(R u91 Z1591 91),(R (R Z7255 u34 34) u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2685,Z3575⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5253,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1974 37),Z7783,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2896,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4355 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5737,Z1114,Z1114⟩,(R Z2377 u102 102),(R u94 Z3193 94)⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R Z4636 u56 56),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1427 91),(R (R (R (R Z6994 u34 34) u44 44) u98 98) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2591 u98 98),Z3352⟩,⟨⟨(R u16 Z675 16),Z5078,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7379 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u37 Z2706 37),Z3691⟩,⟨⟨Z916,Z5358,Z916,Z916⟩,(R u121 Z2102 121),(R u57 Z2948 57),Z4080⟩⟩,⟨⟨⟨Z88,Z4420,Z88,Z88⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5783 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2418,Z3239⟩,⟨⟨Z484,(R Z4680 u56 56),Z484,Z484⟩,⟨(R u94 Z1534 94),(R (R Z7043 u34 34) u98 98),(R u94 Z1534 94),(R u94 Z1534 94)⟩,Z2632,Z3413⟩,⟨⟨(R u94 Z717 94),Z5122,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u40 Z1825 40),Z7558,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R (R Z2776 u38 38) u56 56),Z3780⟩,⟨⟨(R u27 Z945 27),Z5402,(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R Z2169 u98 98) u108 108),(R u121 Z2980 121),Z4150⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4502,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u94 Z1344 94),(R (R Z6757 u44 44) u108 108),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u40 (R u16 Z2450 16) 40),Z3277⟩,⟨⟨(R u91 Z554 91),Z4732,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1550 94),(R (R Z7154 u44 44) u108 108),(R u94 Z1550 94),(R u94 Z1550 94)⟩,Z2663,Z3512⟩,⟨⟨(R Z775 u80 80),Z5178,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 Z1896 101),(R (R Z7756 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2830 u56 56),Z3830⟩,⟨⟨(R u24 Z1008 24),Z5472,(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u37 Z2278 37),(R (R Z3102 u108 108) u123 123),Z4228⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4304,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5616,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2339,Z3166⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4568,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),(R (R Z6867 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2562 u34 34),Z3310⟩,⟨⟨(R Z639 u5 5),Z5020,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1598 91),(R (R Z7277 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2689,Z3596⟩,⟨⟨Z883,Z5292,Z883,Z883⟩,⟨(R u101 Z1998 101),Z7793,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R Z2911 u88 88) u104 104),Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4368,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1141 94),Z5760,(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2382,Z3198⟩,⟨⟨(R u65 Z437 65),Z4656,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1446,(R (R Z6998 u34 34) u98 98),Z1446,Z1446⟩,Z2597,Z3372⟩,⟨⟨(R u16 Z684 16),Z5083,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1773,(R (R Z7525 u34 34) u98 98),Z1773,Z1773⟩,(R u37 (R u21 Z2719 21) 37),Z3708⟩,⟨⟨Z924,Z5375,Z924,Z924⟩,Z2117,(R u57 Z2952 57),Z4104⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4436,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1202 24),Z5840,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2427,(R Z3259 u123 123)⟩,⟨⟨Z505,(R Z4696 u56 56),Z505,Z505⟩,⟨(R u94 Z1538 94),(R (R Z7085 u34 34) u98 98),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R Z2644 u123 123),Z3437⟩,⟨⟨(R u16 Z726 16),Z5133,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7737 u34 34) u98 98),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2790,Z3789⟩,⟨⟨(R u91 Z970 91),(R Z5408 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R Z2193 u44 44) u59 59),Z3052,Z4164⟩⟩,⟨⟨⟨Z187,Z4524,Z187,Z187⟩,⟨(R u94 Z1351 94),Z6775,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R (R Z2482 u104 104) u108 108),Z3292⟩,⟨⟨Z565,Z4915,Z565,Z565⟩,⟨(R u27 Z1560 27),(R (R Z7181 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2673 u56 56),Z3524⟩,⟨⟨(R u16 Z784 16),Z5191,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 Z1901 101),(R (R Z7760 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2840,Z3841⟩,⟨⟨Z1025,Z5492,Z1025,Z1025⟩,(R u37 Z2287 37),(R u57 Z3110 57),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z5699,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,Z2348,(R Z3180 u30 30)⟩,⟨⟨(R u72 Z334 72),Z4584,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1401 27),(R (R Z6894 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2571,Z3316⟩,⟨⟨Z665,Z5060,Z665,Z665⟩,⟨(R u24 (R u16 Z1626 16) 24),(R (R (R (R Z7355 u34 34) u44 44) u98 98) u108 108),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,Z2693,Z3645⟩,⟨⟨Z898,Z5296,Z898,Z898⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),(R (R Z7822 u44 44) u108 108),(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,(R u121 Z2932 121),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4384,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5773,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,Z2394,(R u94 Z3202 94)⟩,⟨⟨(R Z455 u89 89),Z4662,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u94 Z1477 94),Z7005,(R u94 Z1477 94),(R u94 Z1477 94)⟩,Z2613,Z3378⟩,⟨⟨(R u94 Z703 94),Z5087,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1788,(R (R Z7530 u34 34) u98 98),Z1788,Z1788⟩,(R u101 Z2734 101),Z3743⟩,⟨⟨Z930,Z5379,Z930,Z930⟩,(R Z2140 u44 44),(R u57 Z2956 57),Z4120⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5851,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,Z2432,Z3264⟩,⟨⟨Z509,(R Z4710 u56 56),Z509,Z509⟩,⟨(R u94 Z1542 94),(R (R Z7131 u34 34) u98 98),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2649,Z3469⟩,⟨⟨Z764,Z5156,Z764,Z764⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R (R Z7748 u34 34) u44 44) u98 98) u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2800 u102 102),Z3811⟩,⟨⟨(R u91 Z982 91),Z5417,(R u91 Z982 91),(R u91 Z982 91)⟩,Z2211,(R (R Z3075 u44 44) u59 59),Z4180⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4536,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1371 27),(R (R Z6839 u34 34) u98 98),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3296⟩,⟨⟨(R Z589 u44 44),Z4925,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1570 27),Z7209,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2677,Z3550⟩,⟨⟨(R u16 Z793 16),Z5205,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z7764 u34 34) u98 98),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,Z2854,Z3860⟩,⟨⟨Z1035,Z5507,Z1035,Z1035⟩,(R u101 Z2304 101),(R u57 Z3123 57),Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4284,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1041 u88 88),Z5550,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4546,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1387 91),(R (R Z6845 u34 34) u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2537,Z3302⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4945,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1585 91),(R (R Z7252 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2682,Z3570⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5242,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 Z1971 37),(R (R Z7778 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2886,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4344,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1107 24),(R Z5734 u56 56),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2371,Z3187⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4612,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u91 Z1424 91),(R (R Z6949 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2585,Z3339⟩,⟨⟨Z671,Z5073,Z671,Z671⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7360 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2699,Z3670⟩,⟨⟨Z907,Z5320,Z907,Z907⟩,(R u57 Z2076 57),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4072⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4408 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,(R Z5779 u56 56),Z1193,Z1193⟩,Z2414,(R Z3232 u59 59)⟩,⟨⟨Z475,Z4672,Z475,Z475⟩,⟨(R u94 Z1529 94),(R (R Z7020 u44 44) u108 108),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2621,Z3386⟩,⟨⟨(R u94 Z714 94),Z5108,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1817,(R (R Z7549 u44 44) u108 108),Z1817,Z1817⟩,Z2762,Z3756⟩,⟨⟨Z935,(R Z5399 u56 56),Z935,Z935⟩,(R (R Z2165 u98 98) u108 108),(R u121 Z2977 121),Z4140⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4480,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1307,(R Z5863 u56 56),Z1307,Z1307⟩,(R u40 Z2443 40),Z3271⟩,⟨⟨(R u27 Z531 27),Z4724,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1547 94),Z7140,(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2657,Z3495⟩,⟨⟨(R Z772 u80 80),Z5175,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R (R Z7753 u34 34) u44 44) u98 98) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2806,Z3823⟩,⟨⟨(R u24 Z1002 24),Z5466,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R (R Z2221 u108 108) u123 123),(R (R Z3099 u108 108) u123 123),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1057 21),Z5571,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z2325,(R u121 Z3150 121)⟩,⟨⟨(R Z298 u102 102),Z4556,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1394,Z6852,Z1394,Z1394⟩,Z2552,Z3307⟩,⟨⟨Z628,Z4986,Z628,Z628⟩,⟨(R u91 Z1592 91),(R (R Z7256 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2686,Z3577⟩,⟨⟨(R u65 Z859 65),Z5255,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1995 101),Z7786,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R Z2908 u88 88) u104 104),Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4356 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1138 94),Z5750,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R Z2379 u102 102),(R u94 Z3194 94)⟩,⟨⟨Z406,Z4640,Z406,Z406⟩,⟨(R u91 Z1428 91),(R (R Z6995 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2592 u98 98),Z3353⟩,⟨⟨Z676,Z5079,Z676,Z676⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7381 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u37 (R u21 Z2710 21) 37),Z3692⟩,⟨⟨Z918,Z5366,Z918,Z918⟩,(R u121 Z2106 121),(R u57 Z2949 57),Z4084⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4424,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5785 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2420,Z3240⟩,⟨⟨Z495,Z4684,Z495,Z495⟩,⟨(R u94 Z1535 94),(R (R Z7046 u44 44) u108 108),(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2639,Z3415⟩,⟨⟨(R Z719 u80 80),Z5124,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1828,(R (R (R (R Z7734 u34 34) u44 44) u98 98) u108 108),Z1828,Z1828⟩,(R (R Z2777 u38 38) u56 56),Z3784⟩,⟨⟨(R u27 Z954 27),Z5403,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2170,(R u121 Z2981 121),Z4152⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4504,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1347,Z6760,Z1347,Z1347⟩,(R u16 Z2451 16),Z3280⟩,⟨⟨(R u91 Z557 91),Z4905,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1551 94),(R (R Z7155 u44 44) u108 108),(R u94 Z1551 94),(R u94 Z1551 94)⟩,Z2667,Z3515⟩,⟨⟨(R u16 Z778 16),Z5180,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 Z1897 101),(R (R Z7757 u34 34) u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2834,Z3833⟩,⟨⟨Z1013,(R Z5477 u56 56),Z1013,Z1013⟩,(R u37 Z2281 37),(R (R Z3103 u108 108) u123 123),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5671,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2341,Z3172⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4572,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),Z6870,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2563,Z3312⟩,⟨⟨(R Z640 u5 5),Z5036,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1606,(R (R Z7310 u34 34) u98 98),Z1606,Z1606⟩,Z2690,Z3613⟩,⟨⟨Z892,Z5293,Z892,Z892⟩,⟨(R u101 Z1999 101),(R (R Z7818 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2924 57),Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4372,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5770 u56 56),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,Z2385,(R u94 Z3199 94)⟩,⟨⟨(R u65 Z441 65),(R Z4658 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,(R (R Z6999 u34 34) u98 98),Z1447,Z1447⟩,Z2600,Z3373⟩,⟨⟨(R u16 Z686 16),(R Z5084 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1774,(R (R Z7526 u34 34) u98 98),Z1774,Z1774⟩,(R u37 (R u21 Z2720 21) 37),Z3716⟩,⟨⟨Z925,Z5376,Z925,Z925⟩,Z2124,(R u57 Z2953 57),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4448,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1203 24),(R Z5847 u56 56),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2428,(R Z3260 u123 123)⟩,⟨⟨Z506,Z4700,Z506,Z506⟩,⟨(R u94 Z1539 94),(R (R Z7088 u44 44) u108 108),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R Z2645 u123 123),Z3441⟩,⟨⟨(R u16 Z728 16),Z5135,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z7738 u34 34) u98 98),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2792,Z3792⟩,⟨⟨(R u91 Z971 91),Z5409,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2194 u44 44) u59 59),Z3070,Z4168⟩⟩,⟨⟨⟨Z191,Z4526,Z191,Z191⟩,⟨(R Z1357 u89 89),(R (R Z6796 u34 34) u98 98),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3293⟩,⟨⟨(R u16 Z570 16),Z4918,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1564 27),Z7182,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2674,Z3525⟩,⟨⟨(R u16 Z787 16),Z5195,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 Z1902 101),(R (R Z7761 u34 34) u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2841,Z3854⟩,⟨⟨Z1029,Z5493,Z1029,Z1029⟩,(R u37 Z2290 37),(R u57 Z3111 57),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5705,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,(R Z2351 u38 38),(R Z3181 u30 30)⟩,⟨⟨(R u72 Z335 72),Z4586,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1403 27),(R (R Z6907 u34 34) u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2574,Z3321⟩,⟨⟨Z666,Z5061,Z666,Z666⟩,⟨(R u94 Z1645 94),(R (R Z7356 u34 34) u98 98),(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2694,Z3661⟩,⟨⟨Z901,Z5297,Z901,Z901⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R Z7829 u44 44) u108 108),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,(R u121 Z2933 121),Z4052⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4392,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5774,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,Z2401,(R u94 Z3203 94)⟩,⟨⟨Z459,Z4664,Z459,Z459⟩,⟨(R u94 Z1483 94),(R (R Z7016 u44 44) u108 108),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R Z2616 u59 59),Z3380⟩,⟨⟨Z704,Z5088,Z704,Z704⟩,⟨Z1812,(R (R Z7532 u44 44) u108 108),Z1812,Z1812⟩,(R u101 Z2738 101),Z3746⟩,⟨⟨Z931,Z5381,Z931,Z931⟩,(R (R Z2141 u34 34) u44 44),(R u121 Z2973 121),Z4127⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5852,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,Z2434,Z3265⟩,⟨⟨Z510,(R Z4712 u56 56),Z510,Z510⟩,⟨(R u94 Z1543 94),(R (R Z7133 u34 34) u98 98),(R u94 Z1543 94),(R u94 Z1543 94)⟩,Z2650,Z3470⟩,⟨⟨Z765,Z5163,Z765,Z765⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R (R Z7749 u34 34) u44 44) u98 98) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R Z2802 u102 102),Z3816⟩,⟨⟨Z985,Z5454,Z985,Z985⟩,Z2214,(R (R Z3076 u44 44) u59 59),Z4184⟩⟩,⟨⟨⟨Z247,(R Z4538 u56 56),Z247,Z247⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R (R Z6841 u34 34) u44 44) u98 98) u108 108),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u57 Z2490 57),Z3297⟩,⟨⟨Z593,Z4930,Z593,Z593⟩,⟨(R u27 Z1571 27),Z7210,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2678,Z3551⟩,⟨⟨(R u16 Z796 16),(R Z5231 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7765 u34 34) u98 98),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,Z2855,Z3861⟩,⟨⟨(R Z1036 u88 88),Z5508,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u101 Z2307 101),(R u57 Z3124 57),Z4268⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19978 ok19978)
