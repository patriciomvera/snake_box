import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s19920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9127223304) (lf 57349) (lf 57349)) (node (lf 12685058197) (lf 882790193923751962) (lf 12685058197) (lf 12685058197)) (lf 7449927751) (lf 3539297)) (node (node (lf 14026924169) (lf 122052099334192) (lf 14026924169) (lf 14026924169)) (node (lf 35738221912093) (lf 130855843250256) (lf 35738221912093) (lf 35738221912093)) (lf 1859763) (lf 1080966175619760156)) (node (node (lf 10404369013426366930962) (lf 891787497708060680) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 125357748953220) (lf 8781650087062056714310) (lf 125357748953220) (lf 125357748953220)) (lf 9335178535360133824700) (lf 900818893063749676)) (node (node (lf 1026919682631073954) (lf 8191291195521168441358) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 14967038163) (lf 3408153) (lf 1080969476167958586))) (node (node (node (lf 4630585349) (lf 693635709898276884) (lf 4630585349) (lf 4630585349)) (node (lf 1466519) (lf 9445615755937240875034) (lf 1466519) (lf 1466519)) (lf 1639378441399517284) (lf 3252619)) (node (node (lf 29139004497941) (lf 1112510067527876678) (lf 29139004497941) (lf 29139004497941)) (node (lf 139101174472885) (lf 990900775847247920) (lf 139101174472885) (lf 139101174472885)) (lf 16980549813) (lf 1080990364875931676)) (node (node (lf 51131384569877) (lf 8191291192222633558024) (lf 51131384569877) (lf 51131384569877)) (lf 936859236700815496) (lf 70927023841401) (lf 131954818514988)) (node (node (lf 1384489) (lf 107762072190996) (lf 1384489) (lf 1384489)) (lf 6376087579) (lf 3375413) (lf 1135012667535917120))) (node (node (node (lf 4765048839) (lf 936833390257528858) (lf 4765048839) (lf 4765048839)) (node (lf 12953526453) (lf 12616958000) (lf 12953526453) (lf 12953526453)) (lf 1648378493627318318) (lf 864776894858919964)) (node (node (lf 7822230220957683957892) (lf 639585917098639368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953575611) (lf 8781532987974186729532) (lf 12953575611) (lf 12953575611)) (lf 8523849851) (lf 7084324435803647606824)) (node (node (lf 52228882915343) (lf 6936669404126758780942) (lf 52228882915343) (lf 52228882915343)) (lf 22549364817) (lf 141304224751809) (lf 1144046258291195948)) (node (node (lf 34637904994319) (lf 7305757411287486660628) (lf 34637904994319) (lf 34637904994319)) (lf 1826911) (lf 3408193) (lf 1035953272043389028))) (node (node (node (lf 92919001325701) (lf 13960110160) (lf 92919001325701) (lf 92919001325701)) (node (lf 1126004373065261234) (lf 140750105870396) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1153054011731837136) (lf 1135039057694261272)) (node (node (lf 1261038683667202056) (lf 693629112627183624) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 11806492703664571351088) (lf 8191345268403510935620) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 141304224768237) (lf 1144024267790204968)) (node (node (lf 1335331) (lf 990869989521489934) (lf 1335331) (lf 1335331)) (lf 64327672045589) (lf 3211529) (lf 9150620984139798331438)) (node (node (lf 434227) (lf 8707800032884510294036) (lf 434227) (lf 434227)) (lf 15504007331) (lf 3195211) (lf 138554572243040)))) (node (node (node (node (lf 548871) (lf 891787497708085256) (lf 548871) (lf 548871)) (node (lf 466967) (lf 1071941381091885082) (lf 466967) (lf 466967)) (lf 1108016365720617126) (lf 3178861)) (node (node (lf 1204243) (lf 1112497972228702268) (lf 1204243) (lf 1204243)) (node (lf 68723570810909) (lf 130856648556636) (lf 68723570810909) (lf 68723570810909)) (lf 8121131093) (lf 131954818383900)) (node (node (lf 102265185861787) (lf 7231970428395444469768) (lf 102265185861787) (lf 102265185861787)) (node (lf 1468229559387742274) (lf 8707854109065387671632) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 70927023726687) (lf 9297969755648862617644)) (node (node (lf 1026919682631073924) (lf 8781641049076476379150) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 9076798001593970114710) (lf 3162395) (lf 131953878368314))) (node (node (node (lf 10000343173) (lf 846758097833058324) (lf 10000343173) (lf 10000343173)) (node (lf 1368215) (lf 8781541976481743814682) (lf 1368215) (lf 1368215)) (lf 139104396091621) (lf 3539321)) (node (node (lf 46732801187861) (lf 1112510068198965328) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100905906333) (lf 990906273405468720) (lf 139100905906333) (lf 139100905906333)) (lf 991351) (lf 9298275991627431346204)) (node (node (lf 14832345243) (lf 8707854069482969071624) (lf 14832345243) (lf 14832345243)) (lf 1827025) (lf 70927023808577) (lf 1080981569856520236)) (node (node (lf 12416524425) (lf 122055723565076) (lf 12416524425) (lf 12416524425)) (lf 53332555767837) (lf 3408183) (lf 1135039060378615872))) (node (node (node (lf 13355786375) (lf 999883785980239898) (lf 13355786375) (lf 13355786375)) (node (lf 12953526441) (lf 14764703792) (lf 12953526441) (lf 12953526441)) (lf 16175194343) (lf 1080949682676662296)) (node (node (lf 5838725143) (lf 8707502788712033533960) (lf 5838725143) (lf 5838725143)) (node (lf 12819325103) (lf 8781641074365243818044) (lf 12819325103) (lf 12819325103)) (lf 17114833147) (lf 783718700582027304)) (node (node (lf 10671579287) (lf 8707556835206096961550) (lf 10671579287) (lf 10671579287)) (lf 1712329) (lf 1157564759124345024) (lf 864786792409727022)) (node (node (lf 104465350049934) (lf 8117450179329202356244) (lf 104465350049934) (lf 104465350049934)) (lf 69825364451359) (lf 3547567) (lf 131956832010342))) (node (node (node (lf 7379454317793297612932) (lf 15839158380) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1548349) (lf 122058944790596) (lf 1548349) (lf 1548349)) (lf 958515) (lf 9371657643955939688476)) (node (node (lf 10268876937) (lf 8707556831907562078216) (lf 10268876937) (lf 10268876937)) (node (lf 17248559293) (lf 8781650085962545086532) (lf 17248559293) (lf 17248559293)) (lf 139105067180221) (lf 1144006672785342504)) (node (node (lf 11611218083) (lf 7305793436785970806798) (lf 11611218083) (lf 11611218083)) (lf 14295916693) (lf 3195149) (lf 9297996781644673400884)) (node (node (lf 1482931) (lf 8781641052375011262484) (lf 1482931) (lf 1482931)) (lf 7315693637) (lf 3211601) (lf 1144052852273938528)))) (node (node (node (node (lf 1335429) (lf 12013649934) (lf 1335429) (lf 1335429)) (node (lf 93696104730989123072213014) (lf 8707709964190497603610) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8120999977) (lf 3162479)) (node (node (lf 14161191059) (lf 1112497972765573188) (lf 14161191059) (lf 14161191059)) (node (lf 106115557187765) (lf 140753327095916) (lf 106115557187765) (lf 106115557187765)) (lf 7852564533) (lf 963856088607408156)) (node (node (lf 1946378261) (lf 8117450172732132589576) (lf 1946378261) (lf 1946378261)) (node (lf 1035945575462789254) (lf 8781650092559614853200) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 141304358985951) (lf 900825490133614636)) (node (node (lf 11745435815) (lf 7305604288900155785236) (lf 11745435815) (lf 11745435815)) (lf 16711852233) (lf 3457315) (lf 131954818678848))) (node (node (node (lf 13221666949) (lf 1062947928283119636) (lf 13221666949) (lf 13221666949)) (node (lf 3825639465) (lf 8707800036183045177370) (lf 3825639465) (lf 3825639465)) (lf 138554573168868) (lf 3391869)) (node (node (lf 117110136283283) (lf 1071971067906097203) (lf 117110136283283) (lf 117110136283283)) (node (lf 9298010295745849426076) (lf 999920069864292400) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 2040055) (lf 774706003769131038)) (node (node (lf 12684861589) (lf 7231790287708884205582) (lf 12684861589) (lf 12684861589)) (lf 1958087) (lf 70926889394241) (lf 131952938844204)) (node (node (lf 59927477755949) (lf 882786895388868628) (lf 59927477755949) (lf 59927477755949)) (lf 12839492374438441861148) (lf 3359035) (lf 9372081002112122585152))) (node (node (node (lf 1188963496369373188) (lf 1466416) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 9150449853405299277976) (lf 17180917808) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 17114718383) (lf 900815593186639896)) (node (node (lf 14429642887) (lf 7231790284410349322248) (lf 14429642887) (lf 14429642887)) (node (lf 17114325151) (lf 8707755023276515573828) (lf 17114325151) (lf 17114325151)) (lf 2072701) (lf 864783493874843688)) (node (node (lf 1302685) (lf 108861181181966) (lf 1302685) (lf 1302685)) (lf 14295916691) (lf 3195139) (lf 1035937877135769646)) (node (node (lf 26941189365801) (lf 7674737328758622568468) (lf 26941189365801) (lf 26941189365801)) (lf 139652943757470) (lf 3260741) (lf 138554572865660))) (node (node (node (lf 147337511141380) (lf 17181335680) (lf 147337511141380) (lf 147337511141380)) (node (lf 33539064504365) (lf 120959567364166) (lf 33539064504365) (lf 33539064504365)) (lf 2007267) (lf 1080958479038251036)) (node (node (lf 10268876937) (lf 108860778528776) (lf 10268876937) (lf 10268876937)) (node (lf 581699) (lf 8707800060372300988486) (lf 581699) (lf 581699)) (lf 141304224653501) (lf 9298275998224501112872)) (node (node (lf 12148121769) (lf 8707745986390446866446) (lf 12148121769) (lf 12148121769)) (lf 14832803989) (lf 3326221) (lf 131954818580532)) (node (node (lf 1482805) (lf 10335158298) (lf 1482805) (lf 1482805)) (lf 15369789637) (lf 3342673) (lf 1144046262183510118)))) (node (node (node (node (lf 89070240841860) (lf 936826795805245454) (lf 89070240841860) (lf 89070240841860)) (node (lf 1515671) (lf 8117450182627737239578) (lf 1515671) (lf 1515671)) (lf 8255299691) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 936857579513495603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021045) (lf 999906875724562480) (lf 139100906021045) (lf 139100906021045)) (lf 16712114389) (lf 1116978477548699676)) (node (node (lf 6241361947) (lf 8117459179931387346952) (lf 6241361947) (lf 6241361947)) (node (lf 13490512009) (lf 8781650099156684619868) (lf 13490512009) (lf 13490512009)) (lf 9445881521099733975230) (lf 9150449846254446313516)) (node (node (lf 11745419399) (lf 8781343814799604269076) (lf 11745419399) (lf 11745419399)) (lf 136353804779672) (lf 3211569) (lf 1026926274868412480))) (node (node (node (lf 1543626759) (lf 846761396367941658) (lf 1543626759) (lf 1543626759)) (node (lf 4362543129) (lf 8707854079378573721626) (lf 4362543129) (lf 4362543129)) (lf 138554371768492) (lf 3441023)) (node (node (lf 6641530511650192507012) (lf 1071986465699643500) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592287) (lf 1071978764487606320) (lf 4362592287) (lf 4362592287)) (lf 2039929) (lf 1080959578684112926)) (node (node (lf 990895282651873428) (lf 8707529813608332689422) (lf 990895282651873428) (lf 990895282651873428)) (lf 1958031) (lf 141304359002361) (lf 8486529189186280128556)) (node (node (lf 15906349229) (lf 999880487445331988) (lf 15906349229) (lf 15906349229)) (lf 14832795804) (lf 3277117) (lf 16107765856))) (node (node (node (lf 11342520455) (lf 13154803780) (lf 11342520455) (lf 11342520455)) (node (lf 94905178124558541550665754) (lf 120958896275516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 141303419363537) (lf 109961364111384)) (node (node (lf 1261021641035644936) (lf 8191020976244990836744) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 96718788228421268288241712) (lf 8191291225207982391364) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 70926889361469) (lf 1026930677478359080)) (node (node (lf 12953297049) (lf 129751902421006) (lf 12953297049) (lf 12953297049)) (lf 51132995625029) (lf 3514795) (lf 1116988373153349678)) (node (node (lf 1369121227842879528) (lf 8781541973183208931348) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 70925010313297) (lf 3211591) (lf 131955757416534))) (node (node (node (lf 148437157003279) (lf 108859637678128) (lf 148437157003279) (lf 148437157003279)) (node (lf 68723570860061) (lf 140750776959046) (lf 68723570860061) (lf 68723570860061)) (lf 2056419) (lf 810733701276532764)) (node (node (lf 12416393353) (lf 129751499767816) (lf 12416393353) (lf 12416393353)) (node (lf 1459221259480481796) (lf 8707854103567829532742) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 139104127525053) (lf 8486285994806401679404)) (node (node (lf 15369314437) (lf 8707754993589701623822) (lf 15369314437) (lf 15369314437)) (lf 121510330671253) (lf 3293455) (lf 1135006070466150452)) (node (node (lf 11363716797751741530132) (lf 114359544709146) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 16443547845) (lf 3342685) (lf 806222407751811080))))) (node (node (node (node (node (lf 155653) (lf 12013600776) (lf 155653) (lf 155653)) (node (lf 134702859460757) (lf 936833390257504282) (lf 134702859460757) (lf 134702859460757)) (lf 1108016365720846534) (lf 3309929)) (node (node (lf 1712271) (lf 129754385449008) (lf 1712271) (lf 1712271)) (node (lf 68723839311917) (lf 140751448047696) (lf 68723839311917) (lf 68723839311917)) (lf 9224480056518695862450) (lf 900825489059872796)) (node (node (lf 102815008792731) (lf 936823494652854280) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026937276696404100) (lf 9445732873716808532038) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9445872510601273245884) (lf 7822230229749414133804)) (node (node (lf 1026915284316078212) (lf 8707800029585975410702) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 14430134471) (lf 3424537) (lf 9298023806540972556346))) (node (node (node (lf 172037) (lf 9932529684) (lf 172037) (lf 172037)) (node (lf 1564839) (lf 7674737332057157451802) (lf 1564839) (lf 1564839)) (lf 1639370194860933164) (lf 3408249)) (node (node (lf 46731190542357) (lf 1112511167039520838) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472877) (lf 999907975236206640) (lf 139101174472877) (lf 139101174472877)) (lf 16443547861) (lf 1117024659453181980)) (node (node (lf 6241624093) (lf 8707800026287440527368) (lf 6241624093) (lf 6241624093)) (lf 876635) (lf 70927023841377) (lf 1144024268058640428)) (node (node (lf 3825606697) (lf 108861583835156) (lf 3825606697) (lf 3825606697)) (lf 1810525) (lf 3391797) (lf 1144019866924875840))) (node (node (node (lf 9597689991) (lf 936847139119169562) (lf 9597689991) (lf 9597689991)) (node (lf 12416622761) (lf 13153894448) (lf 12416622761) (lf 12416622761)) (lf 1648386740300103726) (lf 131954280783936)) (node (node (lf 7822230220957885309060) (lf 7231763262812585050120) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953575599) (lf 8117459208518689669180) (lf 12953575599) (lf 12953575599)) (lf 8389615675) (lf 774711501327269928)) (node (node (lf 52228882882575) (lf 7231817309306648477710) (lf 52228882882575) (lf 52228882882575)) (lf 2752593) (lf 1157564759124410608) (lf 9298276000423524368428)) (node (node (lf 61027123601455) (lf 8117414150532183326740) (lf 61027123601455) (lf 61027123601455)) (lf 69825498701911) (lf 3440961) (lf 131956697792612))) (node (node (node (lf 11342651529) (lf 13959618640) (lf 11342651529) (lf 11342651529)) (node (lf 9224227824150620029082) (lf 108864805060676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140753663541456) (lf 7895918118056491204636)) (node (node (lf 10268893333) (lf 6936669400828223897608) (lf 10268893333) (lf 10268893333)) (node (lf 12953575613) (lf 8707854102468317904964) (lf 12953575613) (lf 12953575613)) (lf 141304224768221) (lf 131952670408744)) (node (node (lf 1306097771362959395) (lf 1062927584633159694) (lf 1306097771362959395) (lf 1306097771362959395)) (lf 64327135043605) (lf 3227913) (lf 7084387492795500675124)) (node (node (lf 483379) (lf 8781587009179482718228) (lf 483379) (lf 483379)) (lf 126459139874978) (lf 3260747) (lf 139654083887200)))) (node (node (node (node (lf 9518817198302440767492) (lf 1062947927477813256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 516147) (lf 7231970438291049119770) (lf 516147) (lf 516147)) (lf 8121016421) (lf 3195245)) (node (node (lf 1812111379) (lf 990895278289027123) (lf 1812111379) (lf 1812111379)) (node (lf 95507501207548606221221916) (lf 129757271130206) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8121131061) (lf 1135017067730141212)) (node (node (lf 102265051635858) (lf 8117414143935113560072) (lf 102265051635858) (lf 102265051635858)) (node (lf 1468220762288046086) (lf 8781641085360360095824) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 69826438225983) (lf 7084387488397454164012)) (node (node (lf 3154452519) (lf 84672327663636) (lf 3154452519) (lf 3154452519)) (lf 14430150857) (lf 3195163) (lf 1135009369001033786))) (node (node (node (lf 1122437) (lf 1112497969544347668) (lf 1122437) (lf 1122437)) (node (lf 2023591) (lf 9445624763136495632410) (lf 2023591) (lf 2023591)) (lf 132507057823917) (lf 3187075)) (node (node (lf 83418980732527781374738436) (lf 999913472794427443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7084401006900703232156) (lf 999913472794427440) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1040503) (lf 9372062967922403770396)) (node (node (lf 103914386186389) (lf 8781641045777941495816) (lf 103914386186389) (lf 103914386186389)) (lf 1958097) (lf 70927023611969) (lf 9371909854331165917228)) (node (node (lf 101166412513416) (lf 129752305074196) (lf 101166412513416) (lf 101166412513416)) (lf 68725718556701) (lf 3424567) (lf 1144046259633373248))) (node (node (node (lf 13356032135) (lf 1071941381696372762) (lf 13356032135) (lf 13356032135)) (node (lf 16711688377) (lf 14898937904) (lf 16711688377) (lf 16711688377)) (lf 132507192058031) (lf 1080956279746527256)) (node (node (lf 5838659591) (lf 5682263782215928414216) (lf 5838659591) (lf 5838659591)) (node (lf 12819325087) (lf 7674737355146901635140) (lf 12819325087) (lf 12819325087)) (lf 16980598971) (lf 8486285992607378423848)) (node (node (lf 10671579279) (lf 9529851918) (lf 10671579279) (lf 10671579279)) (lf 1974481) (lf 1157564758855909568) (lf 1080969475362652206)) (node (node (lf 130853629116558) (lf 8191237155624174780436) (lf 130853629116558) (lf 130853629116558)) (lf 69825364418591) (lf 3178821) (lf 1117019164847833190))) (node (node (node (lf 17985404932) (lf 15972810803) (lf 17985404932) (lf 17985404932)) (node (lf 35738222026805) (lf 129755526299716) (lf 35738222026805) (lf 35738222026805)) (lf 1007667) (lf 900812294920142876)) (node (node (lf 12416393365) (lf 9127198728) (lf 12416393365) (lf 12416393365)) (node (lf 17248559289) (lf 8781713136357328388164) (lf 17248559289) (lf 17248559289)) (lf 141304224719085) (lf 1080989266169593896)) (node (node (lf 12148088995) (lf 7674728318260832927758) (lf 12148088995) (lf 12148088995)) (lf 121510330785941) (lf 3244301) (lf 864790090944610356)) (node (node (lf 1532083) (lf 9445723839029763080212) (lf 1532083) (lf 1532083)) (lf 7852564549) (lf 3244369) (lf 1080990369707769956)))) (node (node (node (node (lf 1204359) (lf 882803942785318926) (lf 1204359) (lf 1204359)) (node (lf 1515699) (lf 8781496940485470027802) (lf 1515699) (lf 1515699)) (lf 197920146898984) (lf 3211631)) (node (node (lf 10403111059) (lf 999906875724562483) (lf 10403111059) (lf 10403111059)) (node (lf 106115557187757) (lf 891820483057057840) (lf 106115557187757) (lf 106115557187757)) (lf 7852433461) (lf 1080981568782778396)) (node (node (lf 33537051025429) (lf 8191237149027105013768) (lf 33537051025429) (lf 33537051025429)) (node (lf 13490512069) (lf 8781713142954398154832) (lf 13490512069) (lf 13490512069)) (lf 141304358887615) (lf 864785692898099244)) (node (node (lf 11342766215) (lf 7674539170375017906196) (lf 11342766215) (lf 11342766215)) (lf 136353804878024) (lf 3375405) (lf 1117002671636545600))) (node (node (node (lf 1613957) (lf 1153002877057654804) (lf 1613957) (lf 1613957)) (node (lf 3825639449) (lf 8781587012478017601562) (lf 3825639449) (lf 3825639449)) (lf 1135039063399366828) (lf 3416479)) (node (node (lf 99516339658901) (lf 1071971068510322768) (lf 99516339658901) (lf 99516339658901)) (node (lf 9298023808193998979228) (lf 1062970465587003440) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2089207) (lf 1080958479172468766)) (node (node (lf 14832345237) (lf 7305577264003856629774) (lf 14832345237) (lf 14832345237)) (lf 1630351) (lf 70926620958785) (lf 1116987273641721900)) (node (node (lf 7315267629) (lf 891794094777827348) (lf 7315267629) (lf 7315267629)) (lf 12839492372788973043740) (lf 3391803) (lf 131955624050772))) (node (node (node (lf 1188972292462395396) (lf 974896) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1531963) (lf 107764756545596) (lf 1531963) (lf 1531963)) (lf 1144046262788341934) (lf 1080959578281459736)) (node (node (lf 7895918115861830975622) (lf 7305577260705321746440) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581121) (lf 8781541999571487998020) (lf 1581121) (lf 1581121)) (lf 70926889607277) (lf 1080969474959999016)) (node (node (lf 1302681) (lf 114358739402766) (lf 1302681) (lf 1302681)) (lf 14430134419) (lf 3227907) (lf 1117002670428586030)) (node (node (lf 35737416622125) (lf 8117459186528457113620) (lf 35737416622125) (lf 35737416622125)) (lf 53332690051153) (lf 3293509) (lf 139654084493438))) (node (node (node (lf 1171471) (lf 103358119960624) (lf 1171471) (lf 1171471)) (node (lf 33539064504349) (lf 122059079008326) (lf 33539064504349) (lf 33539064504349)) (lf 2007251) (lf 900815593455075356)) (node (node (lf 12416393365) (lf 114358336749576) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 8781587036667273412678) (lf 1613893) (lf 1613893)) (lf 141304224522429) (lf 9372062974519473537064)) (node (node (lf 11611218053) (lf 8781532962685419290638) (lf 11611218053) (lf 11611218053)) (lf 16443416773) (lf 3162383) (lf 1135017069340753972)) (node (node (lf 11363464596172608782356) (lf 103364428267546) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 134706081079493) (lf 3408215) (lf 1135043461646352504)))) (node (node (node (node (lf 1089541) (lf 1062947927880466446) (lf 1089541) (lf 1089541)) (node (lf 2023609) (lf 8191237158922709663770) (lf 2023609) (lf 2023609)) (lf 13355992209000642732130) (lf 3359091)) (node (node (lf 1220629) (lf 936857586157355078) (lf 1220629) (lf 1220629)) (node (lf 139100906021037) (lf 1062957271447273520) (lf 139100906021037) (lf 139100906021037)) (lf 16712114357) (lf 1134992876326617116)) (node (node (lf 51131384569883) (lf 8191246156226359771144) (lf 51131384569883) (lf 51131384569883)) (node (lf 14027399365) (lf 8781713149551467921500) (lf 14027399365) (lf 14027399365)) (lf 9445881518900173848766) (lf 9298023798844391161900)) (node (node (lf 15503581351) (lf 9445426601454356086804) (lf 15503581351) (lf 15503581351)) (lf 136353670561944) (lf 3260721) (lf 1035933474257371200))) (node (node (node (lf 2617368583) (lf 846775146571595802) (lf 2617368583) (lf 2617368583)) (node (lf 8120705081) (lf 8781641055673546145818) (lf 8120705081) (lf 8120705081)) (lf 1957999) (lf 3277185)) (node (node (lf 7822122132367603810436) (lf 1112519965682810988) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8523358271) (lf 7305793462074738245692) (lf 8523358271) (lf 8523358271)) (lf 13872528070710259515448) (lf 864777996316704798)) (node (node (lf 1302559) (lf 8781316789903305113614) (lf 1302559) (lf 1302559)) (lf 1071978771065127054) (lf 141304359002305) (lf 9150611975841031946284)) (node (node (lf 15839232173) (lf 1062930883168043028) (lf 15839232173) (lf 15839232173)) (lf 138553297895580) (lf 3309885) (lf 136352864600160))) (node (node (node (lf 13490004103) (lf 13288128563) (lf 13490004103) (lf 13490004103)) (node (lf 105016045559963) (lf 122058407919676) (lf 105016045559963) (lf 105016045559963)) (lf 141303419347153) (lf 131954818351128)) (node (node (lf 1261038683667218452) (lf 8707529810309797806088) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11806492703664705601592) (lf 8707800059272789360708) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 68726792364093) (lf 1035937876733116456)) (node (node (lf 1581213) (lf 130851414065166) (lf 1581213) (lf 1581213)) (lf 46734814781461) (lf 3547567) (lf 1135002771931267118)) (node (node (lf 1369129474381430828) (lf 9445624759837960749076) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1585337444088922204) (lf 3227975) (lf 131956696973408))) (node (node (node (lf 11745353871) (lf 135802974158896) (lf 11745353871) (lf 11745353871)) (node (lf 35738221977645) (lf 120960238452816) (lf 35738221977645) (lf 35738221977645)) (lf 2056403) (lf 1080962877084827676)) (node (node (lf 32437673631771) (lf 130851011411976) (lf 32437673631771) (lf 32437673631771)) (node (lf 11953940565910645915652) (lf 8781641079862801956934) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9445872513900345131228) (lf 1080959579623637036)) (node (node (lf 15369412781) (lf 8781541969884674048014) (lf 15369412781) (lf 15369412781)) (lf 9003002017000365523092) (lf 3326223) (lf 1117024661063794740)) (node (node (lf 12685090997) (lf 120956614574106) (lf 12685090997) (lf 12685090997)) (lf 1099008066820260036) (lf 3162463) (lf 666607515064238088))))) (node (node (node (node (node (lf 548869) (lf 16577003528) (lf 548869) (lf 548869)) (node (lf 9002857885867424759956) (lf 990876586591256602) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108016365720846502) (lf 3441003)) (node (node (lf 1712265) (lf 130853897093168) (lf 1712265) (lf 1712265)) (node (lf 68723839311901) (lf 122060555403356) (lf 68723839311901) (lf 68723839311901)) (lf 8389599349) (lf 864776896805077020)) (node (node (lf 837756402579759250) (lf 990866690986606600) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125358554259588) (lf 9445795924111591833670) (lf 125358554259588) (lf 125358554259588)) (lf 2089087) (lf 810742497369554988)) (node (node (lf 1026919682362589316) (lf 8781587005880947834894) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 14430134423) (lf 3490073) (lf 1135017069743407162))) (node (node (node (lf 565253) (lf 12013699092) (lf 565253) (lf 565253)) (node (lf 1564823) (lf 8117459189826991996954) (lf 1564823) (lf 1564823)) (lf 1639378441399517228) (lf 3449251)) (node (node (lf 46730922074117) (lf 1062958375723958342) (lf 46730922074117) (lf 46730922074117)) (node (lf 139101174472861) (lf 1062958370958917680) (lf 139101174472861) (lf 139101174472861)) (lf 16443547829) (lf 1135039057962696732)) (node (node (lf 10537361557) (lf 8781587002582412951560) (lf 10537361557) (lf 10537361557)) (lf 181426532859970) (lf 70927023841345) (lf 9298113870836938735660)) (node (node (lf 3288670217) (lf 114359142055956) (lf 3288670217) (lf 3288670217)) (lf 51133398294557) (lf 3506485) (lf 1080989267780206656))) (node (node (node (lf 10134560903) (lf 1112503467505221658) (lf 10134560903) (lf 10134560903)) (node (lf 12416622745) (lf 13288128560) (lf 12416622745) (lf 12416622745)) (lf 1648386740300070958) (lf 16106913859)) (node (node (lf 2080579607) (lf 8117206978352254140424) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 8781541995173441486908) (lf 12953575583) (lf 12953575583)) (lf 8523833435) (lf 8412490009113151242280)) (node (node (lf 10551816850382935736334) (lf 7305604285601620901902) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 22549364817) (lf 9482770506747171700928) (lf 9372062976718496792620)) (node (node (lf 61026184060943) (lf 7305793440084505690132) (lf 61026184060943) (lf 61026184060943)) (lf 53332690001951) (lf 3506497) (lf 1117018065336205412))) (node (node (node (lf 13490135177) (lf 14764703795) (lf 13490135177) (lf 13490135177)) (node (lf 1126003273486450842) (lf 114362363281476) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 140753663525072) (lf 711654509474201628)) (node (node (lf 84122774184073) (lf 7231817306008113594376) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559295) (lf 8781641078763290329156) (lf 17248559295) (lf 17248559295)) (lf 141304224768189) (lf 1116985074618466344)) (node (node (lf 1368227) (lf 7231970431693979353102) (lf 1368227) (lf 1368227)) (lf 14832804051) (lf 3326217) (lf 900822192135553076)) (node (node (lf 417827) (lf 9445669795834234535956) (lf 417827) (lf 417827)) (lf 1876069) (lf 3342667) (lf 1135043453861691488)))) (node (node (node (node (lf 1106053) (lf 1071955126732570632) (lf 1106053) (lf 1106053)) (node (lf 417815) (lf 7305757414586021543962) (lf 417815) (lf 417815)) (lf 6913040425) (lf 3309933)) (node (node (lf 10134659219) (lf 891820483057057843) (lf 10134659219) (lf 10134659219)) (node (lf 95509714830349899919687724) (lf 130856782774366) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 8389566549) (lf 1144024266984898588)) (node (node (lf 102265185853586) (lf 7305793433487435923464) (lf 102265185853586) (lf 102265185853586)) (node (lf 1468229558381068294) (lf 9445723872015111913552) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 115457138711704186634616894) (lf 900822191598682156)) (node (node (lf 6912598055) (lf 6936669407425293664276) (lf 6912598055) (lf 6912598055)) (lf 16711868629) (lf 3359007) (lf 1117024661466447930))) (node (node (node (lf 13221568645) (lf 936830091722645524) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361316282518) (lf 8117504225823265783834) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 139104396091565) (lf 3219847)) (node (node (lf 83418980840616371454885892) (lf 1112511167710609488) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9298023808194401697964) (lf 1062963868517138480) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 974951) (lf 9372080982320913285148)) (node (node (lf 121506572230805) (lf 81373390077966) (lf 121506572230805) (lf 121506572230805)) (lf 1712271) (lf 70926889590881) (lf 1026915279752134700)) (node (node (lf 1417261) (lf 130851816718356) (lf 1417261) (lf 1417261)) (lf 12839492374438441861204) (lf 3473719) (lf 9298276011418640646208))) (node (node (node (lf 1122313) (lf 1153006175592538138) (lf 1122313) (lf 1122313)) (node (lf 16711622825) (lf 15838576688) (lf 16711622825) (lf 16711622825)) (lf 17114734831) (lf 1080958478769815576)) (node (node (lf 14429642899) (lf 81372987424776) (lf 14429642899) (lf 14429642899)) (node (lf 17114325179) (lf 8117459212916736180292) (lf 17114325179) (lf 17114325179)) (lf 17114816699) (lf 9150368779262130241576)) (node (node (lf 12819095707) (lf 103363622961166) (lf 12819095707) (lf 12819095707)) (lf 16174948553) (lf 1157563659344281792) (lf 109962840506414)) (node (node (lf 130854635823246) (lf 8707745989688981749780) (lf 130854635823246) (lf 130854635823246)) (lf 12913288357932669026390) (lf 3195205) (lf 1144040762612105318))) (node (node (node (lf 17985536004) (lf 15973376110) (lf 17985536004) (lf 17985536004)) (node (lf 35738222026797) (lf 130855037943876) (lf 35738222026797) (lf 35738222026797)) (lf 111830139851395718072385586) (lf 1080956280014962716)) (node (node (lf 1253525) (lf 103363220307976) (lf 1253525) (lf 1253525)) (node (lf 1153027620231151800) (lf 8117504250012521594950) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 141304224719037) (lf 1080990365681238056)) (node (node (lf 15369314467) (lf 8117450176030667472910) (lf 15369314467) (lf 15369314467)) (lf 14832804037) (lf 3260685) (lf 1080969475765305396)) (node (node (lf 1466531) (lf 8781650059574266019860) (lf 1466531) (lf 1466531)) (lf 130307497681093) (lf 3260753) (lf 1117024664285020260)))) (node (node (node (node (lf 1335431) (lf 891811142040076302) (lf 1335431) (lf 1335431)) (node (lf 1564857) (lf 7305793443383040573466) (lf 1564857) (lf 1564857)) (lf 7449976939) (lf 3285391)) (node (node (lf 14161207443) (lf 1112518863486812228) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472891) (lf 936856480001851440) (lf 139101174472891) (lf 139101174472891)) (lf 16980582645) (lf 9371909845535072895004)) (node (node (lf 51129237069845) (lf 8707745983091911983112) (lf 51129237069845) (lf 51129237069845)) (node (lf 110514274869385) (lf 9445804936808404729936) (lf 110514274869385) (lf 110514274869385)) (lf 9445881521099734106334) (lf 8486367059599694495788)) (node (node (lf 15503532199) (lf 8117261028144852451348) (lf 15503532199) (lf 15503532199)) (lf 117661972889752) (lf 3457327) (lf 1144024269400817728))) (node (node (node (lf 1006706695) (lf 10335182874) (lf 1006706695) (lf 1006706695)) (node (lf 8120639541) (lf 9445669799132769419290) (lf 8120639541) (lf 8120639541)) (lf 131957302001836) (lf 3539325)) (node (node (lf 117110136316053) (lf 1153035865829670992) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592315) (lf 1071977664975962160) (lf 4362592315) (lf 4362592315)) (lf 2023655) (lf 9297933719155262193694)) (node (node (lf 14832607389) (lf 7674512145478718750734) (lf 14832607389) (lf 14832607389)) (lf 1958111) (lf 14167680482238421270592) (lf 1135001672419639340)) (node (node (lf 7315365933) (lf 936830091722620948) (lf 7315365933) (lf 7315365933)) (lf 139103053717661) (lf 3440955) (lf 1144030867007455316))) (node (node (node (lf 1188972293469052934) (lf 12616958003) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 67624059232283) (lf 108864268189756) (lf 67624059232283) (lf 67624059232283)) (lf 141303419363565) (lf 900818891721572376)) (node (node (lf 1253401) (lf 7674512142180183867400) (lf 1253401) (lf 1253401)) (node (lf 35738222010417) (lf 9445624786226239815748) (lf 35738222010417) (lf 35738222010417)) (lf 70926889492573) (lf 9150449844055423057960)) (node (node (lf 1581215) (lf 120955809267726) (lf 1581215) (lf 1581215)) (lf 117661972979858) (lf 3252619) (lf 1144024268192858158)) (node (node (lf 35737416622121) (lf 8191246162823429537812) (lf 35737416622121) (lf 35737416622121)) (lf 70925010329693) (lf 3342661) (lf 1144050658216755320))) (node (node (node (lf 148436083138566) (lf 107764152565808) (lf 148436083138566) (lf 148436083138566)) (node (lf 68723570860085) (lf 129755660517446) (lf 68723570860085) (lf 68723570860085)) (lf 2007219) (lf 1080959578549895196)) (node (node (lf 12416393353) (lf 120955406614536) (lf 12416393353) (lf 12416393353)) (node (lf 1459221260487139394) (lf 9445669823322025230406) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 139104664527069) (lf 9372080988917983051816)) (node (node (lf 15369347241) (lf 7674737325460087685134) (lf 15369347241) (lf 15369347241)) (lf 14295802005) (lf 3211535) (lf 1144024268595511348)) (node (node (lf 11363716799950966136882) (lf 107762474844186) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16443613413) (lf 3195229) (lf 1144050660901109880)))) (node (node (node (node (lf 73733) (lf 1071955127135223822) (lf 73733) (lf 73733)) (node (lf 1564851) (lf 8707745992987516633114) (lf 1564851) (lf 1564851)) (lf 1941613) (lf 3391859)) (node (node (lf 15944596496403) (lf 936857582130823238) (lf 15944596496403) (lf 15944596496403)) (node (lf 139100906021021) (lf 1071964470836232240) (lf 139100906021021) (lf 139100906021021)) (lf 16980549861) (lf 1144000075715575836)) (node (node (lf 4093878293) (lf 8707754990291166740488) (lf 4093878293) (lf 4093878293)) (node (lf 114912455598217) (lf 8781713150650979549278) (lf 114912455598217) (lf 114912455598217)) (lf 9408965512754617893054) (lf 9371810775139363586092)) (node (node (lf 15503515783) (lf 9932505108) (lf 15503515783) (lf 15503515783)) (lf 6376104027) (lf 3309873) (lf 131954281021504))) (node (node (node (lf 4764852231) (lf 1112492472388780058) (lf 4764852231) (lf 4764852231)) (node (lf 3825541145) (lf 9445723842328297963546) (lf 3825541145) (lf 3825541145)) (lf 69826438324271) (lf 3309953)) (node (node (lf 7822230220957885309074) (lf 5460875831733246869512) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228341791) (lf 8117450201319434911804) (lf 4228341791) (lf 4228341791)) (lf 17249018041) (lf 1144024267119116318)) (node (node (lf 17044242358287) (lf 84671925010446) (lf 17044242358287) (lf 17044242358287)) (lf 1712209) (lf 141304358969537) (lf 1117024660526923820)) (node (node (lf 1433647) (lf 1071938082557001748) (lf 1433647) (lf 1433647)) (lf 16913244316) (lf 3350935) (lf 138551887888480))) (node (node (node (lf 92919001325703) (lf 13289021510) (lf 92919001325703) (lf 92919001325703)) (node (lf 138001394393243) (lf 129754989428796) (lf 138001394393243) (lf 138001394393243)) (lf 140753663541484) (lf 1144024266716463128)) (node (node (lf 10330428896601853558792) (lf 8781316786604770230280) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806492703664705601584) (lf 8781587035567761784900) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 114852675792889672658419804) (lf 131954818482216)) (node (node (lf 1581209) (lf 882783596853985294) (lf 1581209) (lf 1581209)) (lf 64327672045637) (lf 3383707) (lf 1144009971320225838)) (node (node (lf 1369129474381430824) (lf 8117504222524730900500) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1585337444088922192) (lf 3342663) (lf 131956831207520))) (node (node (node (lf 1302671) (lf 114354578415664) (lf 1302671) (lf 1302671)) (node (lf 35738221977629) (lf 122059750096976) (lf 35738221977629) (lf 35738221977629)) (lf 2056371) (lf 900822190524940316)) (node (node (lf 10404224882845128286226) (lf 140746616209416) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 125358554284229) (lf 9445723866517553774662) (lf 125358554284229) (lf 125358554284229)) (lf 9445872513900345000124) (lf 6862999537914772619308)) (node (node (lf 15369412741) (lf 9445624756539425865742) (lf 15369412741) (lf 15369412741)) (lf 1761367) (lf 3227925) (lf 1135039059573309492)) (node (node (lf 103916265447573) (lf 129752707727386) (lf 103916265447573) (lf 103916265447573)) (lf 1892455) (lf 3318163) (lf 806225706286743560))))) (node (node (node (node (node (lf 155655) (lf 882803942382665736) (lf 155655) (lf 155655)) (node (lf 516153) (lf 1062934181702926362) (lf 516153) (lf 516153)) (lf 1108012517094375590) (lf 3539307)) (node (node (lf 13959807112) (lf 891816085010481203) (lf 13959807112) (lf 13959807112)) (node (lf 68723570810925) (lf 129757136912476) (lf 68723570810925) (lf 68723570810925)) (lf 8121131109) (lf 1080969474154692636)) (node (node (lf 86871888846994) (lf 1062924286098276360) (lf 86871888846994) (lf 86871888846994)) (node (lf 1630279) (lf 8191345275000580702288) (lf 1630279) (lf 1630279)) (lf 70927023824991) (lf 1080962878158569516)) (node (node (lf 1026919682631024772) (lf 8707854072781503954958) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 14430036119) (lf 3522841) (lf 1144024268998164538))) (node (node (node (lf 4630683653) (lf 81367283400724) (lf 4630683653) (lf 4630683653)) (node (lf 2023615) (lf 8707755000186771390490) (lf 2023615) (lf 2023615)) (lf 1639378441399468076) (lf 3506553)) (node (node (lf 46732801155093) (lf 990906273405468723) (lf 46732801155093) (lf 46732801155093)) (node (lf 139100905971869) (lf 1071965570347876400) (lf 139100905971869) (lf 139100905971869)) (lf 16443416757) (lf 1144046257217454108)) (node (node (lf 12684861595) (lf 9445669789237164769288) (lf 12684861595) (lf 12684861595)) (lf 1712327) (lf 70927023808609) (lf 963864884700430380)) (node (node (lf 11342766217) (lf 120956211920916) (lf 11342766217) (lf 11342766217)) (lf 68725987057749) (lf 3359031) (lf 1117024661869101120))) (node (node (node (lf 11208302727) (lf 990876586591281178) (lf 11208302727) (lf 11208302727)) (node (lf 16711622837) (lf 13959299120) (lf 16711622837) (lf 16711622837)) (lf 140203907735783) (lf 900805697581842456)) (node (node (lf 5838675991) (lf 8190993954647226564616) (lf 5838675991) (lf 5838675991)) (node (lf 17114341567) (lf 8707854098070271393852) (lf 17114341567) (lf 17114341567)) (lf 8255266875) (lf 1080958479843557416)) (node (node (lf 10551960982613777367054) (lf 7674539167076483022862) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 22549364817) (lf 1157564759124410560) (lf 9372080991117006307372)) (node (node (lf 11142328850567662002214) (lf 7674728321559367811092) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 69825498701855) (lf 3522881) (lf 1144039663100477540))) (node (node (node (lf 13490266249) (lf 14898937907) (lf 13490266249) (lf 13490266249)) (node (lf 1126004372998078618) (lf 120959433146436) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1007733) (lf 1080950782456741916)) (node (node (lf 10268893321) (lf 8117261021547782684680) (lf 10268893321) (lf 10268893321)) (node (lf 12953559225) (lf 8707863109667572662340) (lf 12953559225) (lf 12953559225)) (lf 139105067180253) (lf 1134999473396383784)) (node (node (lf 1859747) (lf 7305757407988951777294) (lf 1859747) (lf 1859747)) (lf 14295916741) (lf 3178765) (lf 837768493180338228)) (node (node (lf 417811) (lf 8191345242015231868948) (lf 417811) (lf 417811)) (lf 6778806341) (lf 3178833) (lf 1144050653250650208)))) (node (node (node (node (lf 1204357) (lf 9529876494) (lf 1204357) (lf 1204357)) (node (lf 516119) (lf 8117414153830718210074) (lf 516119) (lf 516119)) (lf 8121016361) (lf 3342701)) (node (node (lf 10403094675) (lf 891820490371940420) (lf 10403094675) (lf 10403094675)) (node (lf 95509714816837451367415836) (lf 130857722298476) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8389566517) (lf 1080980469271134236)) (node (node (lf 1286173) (lf 7674728314962298044424) (lf 1286173) (lf 1286173)) (node (lf 15503909063) (lf 8707863116264642429008) (lf 15503909063) (lf 15503909063)) (lf 141304358985967) (lf 9297996777246626889772)) (node (node (lf 11342766243) (lf 7231817312605183361044) (lf 11342766243) (lf 11342766243)) (lf 16711868617) (lf 3408159) (lf 109964048465984))) (node (node (node (lf 1220741) (lf 990873288056397844) (lf 1220741) (lf 1220741)) (node (lf 1515577) (lf 8191291202118238208026) (lf 1515577) (lf 1515577)) (lf 139104127590573) (lf 3375485)) (node (node (lf 99516339626131) (lf 1062963873282097232) (lf 99516339626131) (lf 99516339626131)) (node (lf 9298023808194401632412) (lf 1071971067906097200) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 974935) (lf 7895981169550786134046)) (node (node (lf 121508719730843) (lf 666610813397794830) (lf 121508719730843) (lf 121508719730843)) (lf 1827015) (lf 70926889590849) (lf 1035922479141093420)) (node (node (lf 4094042157) (lf 140747421515796) (lf 4094042157) (lf 4094042157)) (lf 12839366271999406669852) (lf 3309881) (lf 9372062987713613070400))) (node (node (node (lf 9740061028098481635332) (lf 417840) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16711622809) (lf 15972810800) (lf 16711622809) (lf 16711622809)) (lf 17114718439) (lf 9297933715856727310360)) (node (node (lf 14429708439) (lf 6936642379230459625480) (lf 14429708439) (lf 14429708439)) (node (lf 12819226783) (lf 8191246189211708604484) (lf 12819226783) (lf 12819226783)) (lf 139654890217658) (lf 9371729708147047514152)) (node (node (lf 14966579355) (lf 107761669537806) (lf 14966579355) (lf 14966579355)) (lf 14430150867) (lf 3162371) (lf 1026930677881012270)) (node (node (lf 1071961176664227982) (lf 8781532965983954173972) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12913288357932669026334) (lf 3227973) (lf 136355549610104))) (node (node (node (lf 17985536028) (lf 15972884590) (lf 17985536028) (lf 17985536028)) (node (lf 68723839311931) (lf 114362497499206) (lf 68723839311931) (lf 68723839311931)) (lf 2056437) (lf 900814493943431196)) (node (node (lf 101715094446217) (lf 107761266884616) (lf 101715094446217) (lf 101715094446217)) (node (lf 565315) (lf 8191291226307494019142) (lf 565315) (lf 565315)) (lf 141304224653533) (lf 1117024660258488360)) (node (node (lf 15369412771) (lf 8191237152325639897102) (lf 15369412771) (lf 15369412771)) (lf 16443482325) (lf 3293453) (lf 9298023803242437673012)) (node (node (lf 1466515) (lf 9445795896623801139220) (lf 1466515) (lf 1466515)) (lf 15906676963) (lf 3293521) (lf 1117024664419237990)))) (node (node (node (node (lf 1335443) (lf 936826793187762190) (lf 1335443) (lf 1335443)) (node (lf 1515687) (lf 7674728324857902694426) (lf 1515687) (lf 1515687)) (lf 7449960547) (lf 3309935)) (node (node (lf 14161240211) (lf 1071964475467087940) (lf 14161240211) (lf 14161240211)) (node (lf 103916399665325) (lf 990899676335603760) (lf 103916399665325) (lf 103916399665325)) (lf 16712114405) (lf 131951865102364)) (node (node (lf 4093878299) (lf 9445615746041636225032) (lf 4093878299) (lf 4093878299)) (node (lf 14027399367) (lf 8707863122861712195676) (lf 14027399367) (lf 14027399367)) (lf 9445881521099734106302) (lf 1080969475228434476)) (node (node (lf 15503515811) (lf 8191048004439824875540) (lf 15503515811) (lf 15503515811)) (lf 136353804877976) (lf 3178801) (lf 954868680561950784))) (node (node (node (lf 4764803079) (lf 84665818284058) (lf 4764803079) (lf 4764803079)) (node (lf 4362543145) (lf 8191345245313766752282) (lf 4362543145) (lf 4362543145)) (lf 138554573168812) (lf 3383707)) (node (node (lf 117110136348821) (lf 1062970470351863900) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592303) (lf 1062971565098647600) (lf 4362592303) (lf 4362592303)) (lf 2023639) (lf 9371720695450234617886)) (node (node (lf 121508719730837) (lf 8117234003248553295886) (lf 121508719730837) (lf 121508719730837)) (lf 1826959) (lf 14167680481138641207360) (lf 1144008871808598060)) (node (node (lf 1351139265865973805) (lf 990873288056373268) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 16913244372) (lf 3522875) (lf 1144031966519083094))) (node (node (node (lf 1188972293469052932) (lf 12617932860) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11585104751533025091634) (lf 114361826410556) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 132507192107217) (lf 864774697781821464)) (node (node (lf 31337759285257) (lf 8117233999950018412552) (lf 31337759285257) (lf 31337759285257)) (node (lf 70922862567473) (lf 8117504248913009967172) (lf 70922862567473) (lf 70922862567473)) (lf 70926889492541) (lf 9371810772940340330536)) (node (node (lf 1286297) (lf 122055320911886) (lf 1286297) (lf 1286297)) (lf 1744981) (lf 3318163) (lf 131953073061934)) (node (node (lf 35737416605737) (lf 8707754996888236507156) (lf 35737416605737) (lf 35737416605737)) (lf 70925010329681) (lf 3162439) (lf 1144052857240010876))) (node (node (node (lf 148437156880390) (lf 108863664209968) (lf 148437156880390) (lf 148437156880390)) (node (lf 68723570860077) (lf 130855172161606) (lf 68723570860077) (lf 68723570860077)) (lf 2023603) (lf 900818891990007836)) (node (node (lf 1253513) (lf 122054918258696) (lf 1253513) (lf 1253513)) (node (lf 1459212463387459588) (lf 8191345269503022563398) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 139104664527037) (lf 900815594528817196)) (node (node (lf 15369412777) (lf 8117459183229922230286) (lf 15369412777) (lf 15369412777)) (lf 16443416725) (lf 3244303) (lf 131953475715124)) (node (node (lf 93091568025198314593337364) (lf 108861986488346) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15906676933) (lf 3277149) (lf 1144052859924365436)))) (node (node (node (node (lf 1409359877) (lf 1153019920428040206) (lf 1409359877) (lf 1409359877)) (node (lf 1466535) (lf 8781532969282489057306) (lf 1466535) (lf 1466535)) (lf 68726792478821) (lf 3424627)) (node (node (lf 46731190509587) (lf 1112503470458011718) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115557138605) (lf 936857579513495600) (lf 106115557138605) (lf 106115557138605)) (lf 16980549845) (lf 1080989265364287516)) (node (node (lf 6241361941) (lf 8117504215927661133832) (lf 6241361941) (lf 6241361941)) (lf 13490495625) (lf 2105473) (lf 109962706288684)) (node (node (lf 8486285992611741450374) (lf 103364025614356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6241869851) (lf 3326257) (lf 1116998268757999680))) (node (node (node (lf 4764917767) (lf 891797393312735258) (lf 4764917767) (lf 4764917767)) (node (lf 94300641436780481642561560) (lf 8781650062872800903194) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 1648386740300103782) (lf 131951596429336)) (node (node (lf 7822230218758660702340) (lf 78074452492296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243487) (lf 8707746011679214305340) (lf 4228243487) (lf 4228243487)) (lf 1153058410315284664) (lf 131951999320094)) (node (node (lf 34636696870927) (lf 693632411162066958) (lf 34636696870927) (lf 34636696870927)) (lf 22549364817) (lf 141304358904001) (lf 1135039059036438572)) (node (node (lf 26941189316623) (lf 7231970434992514236436) (lf 26941189316623) (lf 26941189316623)) (lf 138553297895580) (lf 3375425) (lf 139651399532640))) (node (node (node (lf 110512261111943) (lf 13959299123) (lf 110512261111943) (lf 110512261111943)) (node (lf 855787295844221082) (lf 130854501072956) (lf 855787295844221082) (lf 855787295844221082)) (lf 132507124990160) (lf 131951596666904)) (node (node (lf 1261038683667218440) (lf 84671522357256) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 11806492703664705568816) (lf 9445669822222513602628) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 114852675792889672658419772) (lf 1117002670025932840)) (node (node (lf 105563720745112) (lf 936826793187737614) (lf 105563720745112) (lf 105563720745112)) (lf 51132995510293) (lf 3178761) (lf 8486529190285791756334)) (node (node (lf 1369129474381414440) (lf 8191291198819703324692) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 15504023779) (lf 3162443) (lf 136355548954720))) (node (node (node (lf 1171593) (lf 120952453488688) (lf 1171593) (lf 1171593)) (node (lf 68723839311925) (lf 129756331606096) (lf 68723839311925) (lf 68723839311925)) (lf 1859795) (lf 837755299040804892)) (node (node (lf 10404368998033204142098) (lf 882780298319101960) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 116561655931012) (lf 8707863110767084290118) (lf 116561655931012) (lf 116561655931012)) (lf 9445872513899808129212) (lf 7084360466799689891884)) (node (node (lf 810742502202294404) (lf 8117504219226196017166) (lf 810742502202294404) (lf 810742502202294404)) (lf 12618104422856248672278) (lf 3375385) (lf 864793389479493690)) (node (node (lf 12416622741) (lf 130852219371546) (lf 12416622741) (lf 12416622741)) (lf 6913024071) (lf 3440993) (lf 693629112828510216))))))
set_option maxRecDepth 524288 in
private def p19920 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ae092862a87f30fc41fc848297ab0d7c17d4b93805e304a31ec39f0c77022c080463788020c322dbc5b704ad18ce00e806a86f300c41bc83048c6300d403a40eb83662f1a071c0e301d608b2316c03500ed18ae04780ba8c4b01b4000807682c7058c1084621899a0b34130461f838a2cba003c1411732001c03a461d802e02e2221c415038a110a30cc0350ace2cac03b461583d62f9a2aac0250aa918460118b928c0f0bbc5ef42f785de0bda17dc2ef05f50bd617782f485f30bbc17c44bb895212ea286c4ab0a190c261788308861b0bc4186460588161f3a0fac1e103e907e60f081f886170bc418545c9824a2fb22dec1eb17a916de2e485b68b0f17242c3446d8c4a11b22c8c6250b2115ee2de857a8b5718b42d5400b8c5a002a0b1c61902c517f6319861c8bf718cc31845b38c6616ca2c6c6370b1908fe2fe823e8bc717f431e45bb8bfa16ea2f0c6150c75154e31085528bb718842ed45a98c5616a22a7c62b0a9d177e31586108b5f18ac2fd446d8c3e11b220dc607083516b6302841a864b178c19245ab8bc20c922d4c5df064908fe2d7823e842316b410845918b5608422a8c5a90421058e2c881628017154400545538aa6002a2a7c54f00152f0e0168300970712d45c141cd896607320cdc4b503352d2625a8b488a2b12cc28a426783d6099a132c1eb04c91476259851c8a2f12cc28b451b8966146a04cc1ef013108160f48204880f12d42034403896a100a590c4b51641101625a8404881312d42044389896e0e2223bc477178530561ab83b8972704440458b9300e1304e11680eb03fe02e2608c5cd0ac1185e2fe8616981f0db41824c0d805a0db4605c31f05fd302602280470459301e1f28426980b007460145658b7a1592601c343180317a45ffc56900d52ff61b6803305fd2fee26d83b0831300dc5e04181831200440c0458b8c5a162a5fcc017017d2fde0d2805497eb15842b4c62d0ad12fce0d98a5c97e300cc1804bef803a2f822fbc569006e00743168561179917462fb86150ba128de08b8123146d2fb60a58bc89687136c21246f5803a06940368b4303bd1bc637886e70a4e1bd25f5cb4303b52fa60dd873e97cf2f541de426383d6098a5f2c371076d167e2de859e97c70d3c2414be1834a17ca30ec61d08d92f7e01283e90aa9182e2fa85e88ac7182c31685e880af18842b1805580ae000402a4bdd815a15f6310857c84c307ac130460d8c1a01b25edc02d063e0c02306c56f0bfa183459f4bd981aa02ea5ebc1bb0ce12f56265826097a70f541d84bd184920bb2077c0ef045916e630a85b88ae316f42b84bcf86da0ee22fac62d0be92f360d2805297970f641a34bc9811e041a5e3c01d00d92f161a381df0b3a17ba5e1c21f090210125e0c01d00a52efe0ab839a89db00b403444e589ca13b42414bb5976a01b25dec37501752eee26d81b502461094593806e977307bc0f68018976f01ac5dacb2708492d1e00e81a5168d16762fe859c971b00945c64bb3804601c45938422976317f43064baf80660c0a5adc4b3059a2d6a28cc4b30a312eb6016831f06052eae12681aa816707a4059824504092ea602885738ae618ac2af45e58bca0c925d3c5cd0bd12e960128ba380da2e861a08b9f8ae216f42f84b9d8c42158a5cdc62d0c15096624c84be81f7078c07d825896bb2d7416c4b998742050407f4b97971601b25cac5750b9b18b42e64b9381fe2e462c48566971b2e340354b8f86e20ee25c6c2f7171715c42de85d4971317ec31585e68c6b0cf404345c78b8e172431a45b18c6e16c25c3c2cf03912e1608c898e970706542034b7d85862df25abc4b116ad2e0607b815e96ff0d942414b7d832207225bdc399072603c41bd4b7988f613f25bbc13307712dd6258824d16ad2dce1118215035512fe258824d097d2dc625884be96df0b1c17641f783c207da5b6c4b3099214525b5c1e905420904250820496bf12d45af41f383c207ca4c6c98d0232270a5b4c4a109f9156e2ad85c696b32d6406f45838c4a160a5b3c09b01b52d96258849716be085c25f4b638962126c12384be8c37029c06d457f8afe036a2aec55d0c3611b25b0c5a30b012d7e1ef840696bb17042d1c6330b452d6e26685188b4f15742d382109663036c1088b310afd2d662c186250b852d5e24a84be8b0b03dc03440d381a608b22acc5590b092d5607880688a0706d452044c38986095e0f18256839b132428b41cb8396088c0e6419f82ca067a27fc50308de13fa5a9c1eb0996099212fc1eb04bd140624f850096a30adc16f8211166216fa36bc4b5032e0f8420246d58dae1b4429386d4969f1e9c3f985250fe9180e09983790771155e2ab86028b9f18842e74b4d849206ac5a5c22305d9165630c859496930654204419b83360f7c2024b4780da2d160ec8b438ad218b42cc4b4185de0fa401082f88aab01b42b585550b9e0be259fc3e908452cf61d88b3b8ada2ce630a85f6966f03a405c4b3588ae10d2599c1c500ed17ce01b805286ff0dfc23685f30c6618722ebc62b0bad2cc631b85a6965f00f403b4b2d8ace2cae315857281cf039c11645898c561622594c58b0c5a15d2593c60d0bfa15ba107c209041e0b6a592c2b503c609b412b4b2382da05e400c47ef85720b7a377c7ef081a1bba590c19508092c7e0b481730031) (ReplayFast.packedGroup 6 0xc461a45ed82522f3a1d7c3af167217b2626cc9b0ba92f9e1ce85a88dbf0a6c6264403865e0cd420144df811e0412025c04b17cd091626084df0dbd02d625380b504892d66062823916b21b622d0c5b10b41171e16481c889bf171c26f4c7f826a31fa11ac48b0469356661286329a6b0e7c69a8b9100dd0efe1df83e506ae0bea63fc4f30779014e00e803518fe014a6abc3e518d9355601c803b0b21354e12382048b7301c414785b90ad92dbe27c84368a7b092c29e8b6e9aa3125c25f4d4f865e2b426a6c02b03f606a40bf4cc199820d0a6a5c1d9046e076a55fc1af157d35260d7812300dd351601a81a51a8932c660c81c50b2f165c0ec4b31806e32c2305c03d0c6d0ec630583b080eb18b40c5803500ea007402880c5057e2cc23c9c52b0f25351e1ef840299630d0c65880529a8b0d0c6588bc099170d0c65881888be700dc64585f29a8707145a2806e9a8315a46674d3f812605240834d3d840205fa69dc13105d20aca69cc1a702ca05fa69bc08d01ca02fa69ac11901fd34ce59d806e9a630fd41f784829a5f2e846674303805a0c0a696c4db082a2eda695c2a309fd329601085e90bce17ac2e685d7173a329417c4d2989f218e609a83bc8a1b18e42864d278cfe341a692c02105ed348e01282f6985b00dc1864c15836601b230dc10f182908261d88c2d0bf10386119861a81b3038410480d8846b08d425d4d218046300a68fc2290355347600385669a370c9c1948388966308f45984d19822e001a68bc017002202fa5fcc02f17f2061a2f6c5ed068131462b48c509a2b2e84035459586260bf2006c00d0b2931ce0858c73020d344e00b81848e1f07140ec470b828218c2381c1370179122624484ba8dff06bc2818a4c891b1234392848f0e051236249848d0e111bf637e871b0e1209ac38746fd8dfa1c2c13a86fe8dfb09bc13f86fc9a2300940364ba9806a2ea403b4d0f826a343627983ba800f162459580069a1715a4684c5e90685341e1f482f89a0b115421b4c6d804a31b2681c0cd00312d4601580868f0b07540c58b5084e70a2413987849a0306bc67e4cff95b205044b5467f974e0d0a33cc6790cfe09d434d4c679402319c04589b08d43103c3504cfd804a2e5c17b4cfb806a014a67cc11700dd33de2cc8569194d33d601780b899e70bbc08e8b8c98230094608455585de1552633ca9912ba319c5cccb29173133c6604806899df1b743e184110f9d33b620a85a8984b00d4612856699d706cc2124ce982620ba40af4ce782320e7c07f4ce58ad2332a671c11f199e2cec1d74ce1873a16aa66fc56b0b9e0bdc1ab83ba99bb00f41864cd18ad22cac668806a99b704a40834cd9807a0c2a613c39f184d17462e883b299af0bdc66ac5d1075d308e611810683fb07f405c4cd38ade15e40368cd1800201d2667c023023e01aa666c0370615332e08c8cc9804a01aa3e5c2ef004a0d7c08f806b0ace15ac2b685a90b9e2ce460e82fa81bb07e45b080dc8f8b2d8c0bf40df81be0f742c3c5870c011f0606280de8dbf149436dc2bb05b51b6615c82da81670a9c05943cd879a1b7c36d840b0db10f361e68411081e1f021e6c7cb081a1f1219fc33f17120f32663c5eb068533161a185f100ed330e264851897a70e745e94c9d82820e8464e8074998317c45974cbf87a60cfa65ec037197718dc2ed834299730b4428e4cb782520ee265ac125029e2f22659c5530ad517c62bd85f0996315942f84ca5994a0c32657c4ef076d176e2ed85ea995b0074655c343173e01b2654c39f0b55329e011806c994b10342f945979656165a651c5cb19432cac64b4c9f802601a264ec57b0bc9098e2658262993715940294c9998560be264bc03d00e92f6601082f700a20d5c5ec4c9596c60e5a649c1c500f132460e28b2f191f15dc2ed86369883009c6204c8d87da0fcc2414c8b8abe32262eb8636990f2e6c6414c8586da0c4c17f4c83882a108a640c35509050916122820498bf317c0384c7f8ac215a43194c7d82de006263dc165045931e61ba82fe8b2b00540c241c78b2a071a5aac02916a931de0478c7580520dc407880ba98e70b2c130438187020d52638c075165a01aa1bcc3f706f131be01283e918db317c0354c6b97162f52634c1410c21317662e8b2e98cf050403c4c65811e02e40b5801898c710041844c6180da317e5c582f898bb15d42b4806c98b7022c0888b9898b305fc0c183f50409315e21a843909de118a5dec03117793156048835498a7005c0c140c387ee2fc205ec0c3001e02f2628c1ad00d9313e1fa83ef077a0ee42738b7e989b0b242de4c4b97de2fd45e34c49823e0d7c5c64c0f828201d22d6c03307ee303a236c46d0b59311e2758482988b13bc2184c43862a0fdc5e14c4186be0bda61fc5750ad201ba61ec56700e130ee01983f7060913362a6854b09921472166c2cd099a147261cc5fd0b0130de1ef8404986b0dd41824c11834a014c60882f698670d9c1b9848298630e7c08040e781ea039a617c5d5185b15c40354c2b8bae172a605c02d06ea302a5ffcbff0bb130a624f84fc984f022c08a80fe984b2cac03a4c23829a18540854c2189460dea60fc4d5084d307620f83b2983713542124c19806a2cca60bc11900dd304e0928bc88b6716cc2e04bed873a17925f3c16500312f7e08f802300e1)) (q (ReplayFast.packedGroup 6 0x104434f4cdf869e0e225a2cb45182933560788702994b03c41b8839a80ab01546288a4c80ab357c02a420b826a0eea02ac07f1a1623e40d2828b004a01ac0d781ad14ba0d0c01285e90bd617345ce8d2305f201541ab83e50146082c4d54c7d870a120a629c241045931460128d2697f3009469c834307ca17a4628818297bb06c426d8426972304cc05d4b8b81da2d0e0988d68959314ec0e644a5894a0812465c563084d229e16182ec911712c41cc488189a20eea43fc01719e90dfe1ae835906fd21ce163851a8e070dc4381486782ce0f8a212c415084921961f282f490ab030400b8186909b00dc6528342908f0e7c67648419762109a41cc1e903da061241bc1e903da11d424083fb0309039601480e5011a02ea41ac1a9034e08b2419c12b02150a3616b84d7051920be0eb81d30d9120b620087c89053005c0bf470384021c0a413c1b11685024e049810c901f023c0958cf48c5f05f463e45fb801e314a2dccb3b00e116362c68117024628ea2c6ca1302322b2226ec35f19aa3102235c117023a232a158c07117160bda147c3d715090a2e0128caa841b0e842d4420b84022fe40c080d5034201520fec56b173a159c2eb8d5d0311078e1cf839d145d07860f481eb0561051e0f781eb021503f669a880f109e16e40d6802500da15bc2dd85fb01fa215427784d103c60784413828f051a047416b85c9106503f62dc81ad004a01b40f385670b1215bc2dd85fb074607f4106846b041611a40f181e1083a20a442a828f05160b5c26e862f0b1a226441a810101fa0e840a34829804a16e40d6806d0bf6208e0878cde8bf7020c2dc81ad03c60784012806d0ade16ec40785fb114e295c5c88bdd02462104416828b01da052c09282d302bd17ee2dc81ad10ca17ec5ee802500da15a42f48823196a219a407c1b90b7307f440780830b7104be09783bc8b73217c2dc87fb87ca34e22fdc835172221922dcc7fb0b72213c01285fb10aa06bc036856f0b7610e4413c1af03c6078426884ef051e0a3408b82d7109917ee2dc81290ff600942fd856b0b9e0ee41ab82f68bf700946b8806c8b7316e44538b9117ba21042e4882c8b731fec01288270bf62e442dc8839035e01b42b485e919f116e65ee85c9105220dc2dc45fb83fa08340f3846b041611a40f181e1083a009444581af00da15bc2b385bb0b1220bc423811701fa0404147828b07420b5c0a384dd0bf6163a417c025111606bc036856f0b76078c0f085c9105e0474147883789a210e2413c02510e621fc41b8827024632d4440806a8ff731dc3fd4ba7974e0d1a3fdcd730ff62192413c82717ba21fa6b9c131005e08040c3801701da33d241bc837172221fa440c5691ad622022dcc1e303c200940d781230b7135c642781af10a935b659c8bd2819f12dc067822c8fe3100428487f09a7300942a94d3785f22e9c65f4d3583fa203a696c201030133e61a18840848b14941224785836a34b211bc2370f09037611980dc9967046469a4c69874231a2624c1b519f11bfe13486fe97ab06cc281485b85de312241fc02717a920060148d368c7b00ac69c4115822a18f2059c4a1016507f601282ef03ce079465981fd035a01b44008567006a153a0feccb310b6009417781fd09f2200401a883f10d610dc21c845707ca35b2659c85b037232cc1f280851adb00942a9885e9967216c0fe8c7789f210e241fc83f109d21f61f2855290b7215401282ef03ce079442781af00da159c2a7887d109e215401281af00da15a42f4834310b531960968c7697130f9421c41fd83fa219244cc1290779216e042885e909313e41de45538cfe0be20fec7fb0aa6172c2c481fd106a21242a982ef004a079c0f285cb0a9e00f4618885a90fb00d4400483f83ce079441f45538aa6021442445538aa61fee5ee88228aef0e741e9843d197e2e241e7455398ca21243fd886b004a0bbc0f381e51966226401e85530aee2ccc43e4cb3972230c44204c65909203c45c888490052009417b834306ae17a42b48cc9021e048c05d80bd011e35c2618c04906323192424c7fb10d6009417781e703ca200401a85530aee3064427483f8aa615dc59940e3805e038a0fec119186103ce07981fc8ff70cac3fd4821824a053426f82c102bd1fee0128bdd1722217c3fd8cb31ada20fc410832f01e2212465f85e90ad2173466482f7021e048c1ab80bd1ae3080441c4d6d97ba35c44114cb3804a0bbc0f381e5007a153c65985cb0bce35b417b4d718ff6217c0128d6f9ace20261ab87ff8cfe0bda3fdc85f1ade2e445ee87fb10121ffa6b7c02505de079c0f280350a9e32cc2e585e71a4a35b61d483409ad717a465f480990be00946b5803d006a0cc44044d6b996a0bbc0f381e50a9e179c433ccbf10cd319601480e9024a31940344b918232332c5c88c309ad3080405e4d67805203a43154c3183ce078c6184cb383ce07940128cb319912d5618c8b5497bb00940f381e1199e0d7c5ee4d3d805e34f2635c02518d6333a071c2010096038c67a4bdd823e2f742b5461b9a46186c6644b8d85de2e326b2c12d1791358e18a8bc2863b0c745e14d61824e096c0a681048bf317e42b88cce992300f46484bcd8ad62e745e64d5f8366181a6aec40d1859356e0d28c4d16811956054865497e30f945f84c9b803a2fbc5fa8c14986b) (q (ReplayFast.packedGroup 6 0x1aaa302cb830c0a1f0a473c8e7022e242a6d6c1231481356e51b8a5a98a7298452d83d714ad0666161819918a51ab629386ac8d371a6434d85210d39263629686a4917705940c146eb8dd6263408f88ba8fdb047c4df46ef896212cc2a142778d1619f413b866e8d431a8c350866c899f0d5426784828c0b18143e446eb823a263234ac5210dd11a4608e89c88cd31bac37787ec8ccb1f0c36e840d0f91098616082608cc7198c332869107961a72332c3c7078a1a52331c6650cc60f0c3344abf83662afa0c9c1930b650b6615b82d880eb0084029885b00d615ac5ce8567165601d2676c11f1809338e1a185db19b1325608c8daa98bf13545e94c5b807a32ea0feccc903fa31b25ffc487097516ce0c7801885b3074c59285b305b12dde2778caf1b760ef25a7c35f19c51fae012812318bd0eee27783ba8ddb1de413587a08dd71fac375840b0dd91fae208840f0fd52ca601a80211ab51f2e1b88b768ec700745ff8cdc81c7023c6b080e28e5733b46d8472796c60e6a072c1ed06e204cc072836b0712325232acc5b16521c2a323c11f07a636b230acd7502be0ef414a82c10c29029e05380a30ca9029e32380a70ced1ade1ce87ca8987365c08c8d1c819f064406742e1857a130a16ec53916d9081e170820705b91ac614382770ec518560aa815b0c2a0422357c6af0e4e1ac41e587368d5f1cac35783c30d6d1cae1e283c70e551da6136828304f61da2167cdd3169e0b3c3d54315805a0c5402480688dff1bfc6ee4dd38a0a374a6e7c5291b9d36be11c86d8841b0bc41064493806636ba0fcc49303f122be01388ae81c704c40714de386362ff26f0c0351821377e0a08cd1197d00c601880ed06ea18aa6eecbd514b9376e00e8b3099d70c4c0614c79882a33aa5fbc03118f1112e60c857317ed066e225819a967b047c59e8bde9bb3357c5504dd7880210542204dd594022a640a0895c9ba72d3c6e982cf8a520b3a6e9c5210f510b3e29787f6819f0b3c0674dd18a461e7a6e7c5210a4e1e82453c249114d30be0128c2f05f5165e2cb80769b9b0b045e84c79863631e26e5c141184e2ca464b4dc989de0ef26e3c055010d37161f28432904f10544134dc389e234126e0c1190c6536fe00e807087c3065c1f0840683f308cc05381f89b7b00bc10081869b730fdc01981829b2f04640354bf9822e06bc03840cd86a6033404c4baf86ae2eba0f6c13301da07b207fc58b01fd2f2601481e903de03a46cb4027804e36e442c41ed86e202f205cc4f90415009e05c8027043e084c0d581ed005e2fe2013c0b9004e087c10981ab051607a40d6887d03011fee19c81c8804f008401387fc817300ac05c41478252051a05cc1e903de1fec07480b9179236ee087885786ae2e323fdc86910ae07b40f481b90ff6061a42bc825004e300c08e88569b7321a40198dbb0066030c0338db89b77087c10981ab1b7307b40f483f7030907ae0f581ef0296049c08246258bd2179c2b48b2b0c490ab643681c5102101860dc82ac80bb018402e801890470094636882300d936de0d78856966306945984db586460eca6d9cb2d199133462f48cd10bcd36c62f38344994332842b34daf83da07a41fb81869b5b008c68a4b27964e320a6b5c00919d920ce047825d106532160198c8499c32e740c44c898ae201ba306c60d1ae20004644860896932d246a386d7030530ae1fb8c3483130074100802f006e062402881a101aa187630e8d3c97eb33846b54bb99856283a5bcc01d00a22fd46534a0f806e18da39dc0370c6e30ac5a04739805a2ee2362c7390d8a103c39d48bb8222283a45cc8b9117608b2239c47316f126364c68117024626525c4c0250b9a2e2417c412f89f204ba6b4c4f3025d2b1e342869b0a4a1a72155c13104020aaa1b5c36b012202ea42ac20110a9238e3e787c9081e1b72235c46b11c604444674855805e215251cc13109f235a2508ca11022e048c51c4a11942204645634c999932182a060c1810bf6030212dc14d04b635d242ac2f905ee0f941ab88549b5700946014da981da1c0a686c3711a19369e04b810a9b3710cc6cd83bc9b4b0cbc5824da381460bda6d0c119000d367e024831900d212fc1cd45b9804a048c2dc8d9d89b22f4a6cdc10f1aad36660478d97824a02e26cac32f15f9364e1008d3d002e2cda5d3cba705f133e608c8a3096ab01245aa4bc983de33e2095c12b1791314e0f48c529b23048c08b8a2c8c1b10543064b93824a2e4a6b6cd6d0ad9363e26a8424908321042b74d8d96720eca188c049062111ee23d84fa9aef0d5c6bb4d8b89a20ef2210c415084136262598452875b0e741d64d87928e044449a4d8184023602060c2990215004600b8011018136161a185f100f1360e19183ac9727023c5c94d8190fe34f26bfc11d00e131861f28c609afb0e442a6478582461e126bdc11900a5186e2b485cd0c352dfe1b78b7e9af300941db83bd06ae043c158443f895612b421f480f8402203a6bbc4d10415343609b8d0c9ae3105459f4d07804a341a02ac0551ae2291a6bac129021135ce174812702bd35c6012805500fe29fc60a856b0b9e2d044794d6986e20eea6aec2c1052a16f2046c08d07112e46076837117212ede08f84d5176d34d6151815e8be706942f94d2382ce006267cc1e9017d18463088a228d3f) (ReplayFast.packedGroup 6 0x14cc134827b04fa09fc13587230d1a1f5c3c384cb046a188c2d187d3085a055c32e81f90f6a0ed428041038506040c3eb426389961e1a081c26d05021e1c34681030596098a3d1c17b08221f1a276c31f09d91d86685806e8ebf1264125475980ae265229fc53f089a0d2c2314517866a145a3a9c241053e0bb23a8c3f708691d3e1f08018825b04b45c7474786520c9c5674745948607145364613805a0bfa307c6130c1d09661ca825907311d0e25b888a8d9f0f646f28c1e8d9b13c410081b91a751aae0dc8c768023080400885f08a5f1f7c3f0852f0f39112e1b6820a80af015c088844b013611ac364810f109223a44708d5f179e2392225c6c908960444011811d0d56295c5018c0d142e1b3c51886cd03660fa42b7856b1762173c2138d7705f51b3e22586ab0222043c364811d14ae13e410583570d9e303467e8a168d9b280c60a8a308d571b543558d5f02221b344fe46ab8daa1b34364811100463034355470f87ae1be65d08c148dab1b3436481110046281c69386d48d9b043c08e81110d9a1b2236acc0d14011b3642489f288b30d5c22c40a781360d5c053829d0735112e02b8111010a237a004cb2b082a16a40048b3280af044408e810f0d9a112c02b86d50106250236ac8490106252449f8c9b064e251202bc44b0d9a015c088811d0136043c6c38a570daa13e4105835706da285c67e86cf908a210c0d686ce8dab01545e78a168897015c088844b13f11b3e27c8c4f0871112e08e86cf14820444087811d0d9a378c3678a0b107620f401a8d5f1bc229740518c4f08962de450981ad16691b3e08889f102221b343678d2913f91b3e01a8023179a305222ec4f909e61172366c111023e015c5168a05064e2894110832b14751b2e60a8b2d16651b2608f811113f5015e0888057023e27ea02bc10f023a04443648057179e282a02bc11d0d92290401181a500ad1b26364810f179d1b2608788490222008c19e804d010e0cf402a8a010d57287434cc1b3195518663f387e90a5e1e8a309c6130e36148438c46138a5214943a1460f8e8e1c7429787448c1300842a945f1837236f202bc3430ffe17ac05180568bcb009427c8b6f086206b463044238366108a2efc39d041110fe2778d9b035a10fc411459f992e17c41a140ff81fe15d2262c31b0185126e24d86ab0a561a6224dc5290a661a72249c02b00d112060d28cb088fb00d467d8573166511de0488cf48497092c5b840e183f22d84070429d8936354a068c0d11a05098e14e826288eb10ec28f850916da1f4a22cc3e5172d10fe1f28c44869b10542f2421d86ae2eb20f0c15b0f5102061a6841d004e2144430845710da0784193808110ba324440841e1843a06b41a6849310a221646db821f042607a40d5818107ca10a4636810f03c10d36428821d036621a218ec619178d087659b808304390ab636a86f10a4a14bc29887e6844300742f9421d90a2087c10e8459039e2cdc23a8213044211dc156847d063a131445c431d88fa116459b831d08ee0d34193843f055a087c10e81cf10ba11d410984010d961be4240845b08562dc43af84110ec112060158837165e15d46068bf70ad222dc667883088fb116459b831d069a10fc436841d090211d4304847d07f620e223ec41510e110fe59b8477069a0c9c18e821f043a11640e78815055a116440e84010df220e41f2842b1036375c6438612869b0c7410f821d08b2073c59b847d08ea084c2cf834d10361fe422d81a50a2e2dc440f843f0d9e1b3429386c8869b167c23b821f043a11640e78b3708ea084c11085df034a00d42cb88b908b62dc421f834c8bbf167c23b821f043a11640e78b3708ea084c406880b038a131622d8b71069b0d34262459f863a11642cf85df101a201c211c41508461826304860f165615c4599800100d9177e1568b468b3f20743fc8ded164e2f1a23bc45908ed10fe1568850863b2cdc22c8477043e08740e78475063a116c25f843f10a20ab4262c7510dee1d4c215840b0e9d10fe1a68b36863b084c10f81ab063a07bc02c8b22863b116459b81a10426087c0d58327063a10fc44288751106183443b443f863a177c262843f1ae2183430788150b3e1c3a2efc31d043e087410982211172181c44b450d8a42148c3ac44c590262094447443f903620944524079882a18242ef843f0c1e167c59581c508862ccc03c81db1a960aec6b583c91aaa131428644c1882a10fc59581c508862ccc03c81db1a96130415d8d6b079235542864839805620e259bc45910c2009c20e845e904b00f42cbc1c50b2d200e20e8de688b31164430885110060d0c01381e903de17a42b48c1500de329c00d810f166e2092401c45910c232b4401487188460f9418e4459810a116422b885110d2084c10f81ab1bd6200c109847516e2069443880eb0dea15bc5d884270a5e14c4372480787ca0fa46f488069bdb0f941f48de9102537ae1f283e910b237a601988389bcf009c4304de58ac60d12440c56f172e2ec41ab8881084d37760d98a42972f00945cb82fa931b1a5c4c686a29ba70b1c28c4dbb8d1e1a5c1d386a49b6306cc52448bb95c2047c4e5439380560e4a339c32f064119be02a8a9a8727069c45d40cd819a02641a883928cd7046408889ea81f70af407d42778cd609dc339866f03a229023e1c52d0a46)))) (q (q (ReplayFast.packedGroup 6 0x3172254ca9f08022aba253c4b109661512250ca47038a254a24ec2191a3d122614186b0890f009417c40b5892a02d2242c2c715910b060118bb685230b04120829105d911d602b89bf022e263a234c2c30391038606280e088cf37745354425893e0dea201c745129d0fee10b8b4a87bf00745d443b580a61d8c2068c6c870700943ff4381834a11f21b1c0ed101d0d860da84db00e22cec1d94349893a0fea16fc36d0b290b761ed82d98b0e0362165c1ef18e5098e0178201037204c430e41ef83de025c6984235842e081431e40938292024a0acc3f70056056411a82628577069402942638056098c0ac42b797962b820fac6331225073e4f283d513bd066e4f583d713cd05e63648b85139105660ac819b066a05e40e7802f00560fdc21481f5067a0adc15cc3d30f710ade45d82b6852f12d415c41f5803621f20cdc15902f200bc00d83f708520f940cd81f50aa633b44e741f5997a154c1a187b90bd20f4c2b48ccf13960cbc4e2419b82b205e4017802b00360fdc1f2855302fb0d0c4688d410bd105e60ac81cf005605e400d83f708520f940be8553122105f636e81a50aa62a5a0acc1cf033600ac00d83f708520f940ac817d03ea114c19c832b037a25fc56b891f05f22e5431641f582fa05640e7802b00360fdc1f283fd052e2b5c48f82f90b96175c1988c2d15d905f60ac81cf033605f4017802b02f2006c1fb842f085207d41938a7a83eb12741f28d4711c602d40fa8ad712222b94566832d0652283c200896d15c217743e687b90af60f1c31841f5857607d448f8b0b05962bb20fac32d065207d44628919193224aa0fac7b903ea0d8c17d87b30b960dec1a78b2b0bae0b6457b897705be18c216cca0f199a262458c83c50c610aee4e489dd11ae0c9c19582f913a62ee44f44159805e0fdc21481590576271c19382970656271441689ce8577056415d81cf033605f4017802b02f2006c1fb842f093a10a41f282d9065a0c9c14b832b11c602d417c87b903ea172c1ae8b2b0bae1ecc1bd834f05be0b7446988bd0c16237216ec63105b90b7e1e283c70f6d0b764998a0f12750b6601789a4857700bc015801b07ee0f9415d82d911aa277c17c832f0b9627442eb8a0f066a278a16cc32706520cac4ea88d913da0b2e5dc82f88577271c19489ca82b3073c017802b07ee056442d82bb065a0ca419587471176244c4b7826d15d10aee56c890f065e0cdc19a811f159625ac56e826d88021d8a0acc15906ae0e7426885f9023e0eca118c5d1107d05660cd817d02f210bc24e84290f721ecc1b083a902b207d63b887210dba1f4c3c8823103ae14ac13d82bb16ba07d20acc0b50736056434441cf885209b40bc81cf11c60a5c25a84e707de200c5bf8bbf189d0ad61eb87b8852f0c9c1958d4684270e0c69841cf856a09b427384ef005e00ac0bc801b001e0fbc1fb842f093a10a41f284b116ae084c6278d3116fe0e0427c84ef04962d5c10b821505960cac08782d9052e0b7416f81af039e1bda16fccb718cd0b7665b82dd12ba2a644d888ff0caa280216ec6dd035e075438842d9821e31b2165c10f0f720b2c6368a648597154c16583d7056d0b2e6028916856b10a4136832d09ce05e41f783390666351c40182b516fe0ae625888e2856b0ce41fb842904da0cdc27783b90f72043c196802b1aae0adc15a8917180a2b7a15bcad9180a244a15ac47507ae2b7214bca6114b611d4560428194c206bc528427d8e7a1d04293873084db0fdc015823504c70d240434235865a0ccc19042078f4e1e7429387aa83f30b5c38b419b83f200ac0bc83ef07ee10a411a819b06620cac190419b899200bc007820716da32e428e82cd09e213bc086819b0272090e37586a0846b0ca433941f9846a05e41f7842903f108d619a817907de10a420188e3040f14e45ab8215039907e626481f905ba2db428e819b11c507e619881f90a72113c47141f9899207e41118215080e2d5c47141f98a2e330a0f4c6d7186e06120cdc2230a2610120a9c1b30b2e07140008b4482072e6c2fa83d909aa360c60d407980f2109206dc0a104fa07dc2d285a30ab2170410780da819f031415c85a6816b150412540b381661c8c0fc87750faa05c43d186e08167033c3ea81f90eea02d4314855b0f2a1efc299823b02a60a0c14087d701661a32067c7d503f21dd405a86290ab61e543df85330476033c370819b03d21c8c0eb81030fde1af20f4c0cf0dc21f540fc87a30ee9066e06786e10f7e1e543ea81f90eea02d4314855b0a6608ec16d8207056e0ad40eb87550f0e1c8c14b86df0a8e2982067c7bf0f2a19743ea81f90eea02d4314855b0c4e15640f485330476090c0b8872303360b6c6d782b70d7a1d540678398833708ec134828302061f5c35e84a1018a2d9c10240b58f2a1efc299823b09121ed405a865d0976121c3e3819b02ee1b820cdc23b0976121c3e384850fae11a423384a703d212a420787d30f9a12d40cd83df0eaa0adc0ea823702f60b7c06387230b7e1edc2d8834f164a098c24140b58f2a08ec3df853309121ed405a82350dc21e8c39184110f8e09a411d84bb08ce121420787d30fae1f3414c819b0f0e0b643aa42358f2a08ec299817717fe1f1a0fcc7d50f2a07e43df41538db2054c35e41f983f2122c299823b046a188c2d181f483f3) (ReplayFast.packedGroup 6 0x2ef42ed8bad02ee19ca0b1c03f03660e8c14581b6820708ec0b1803f0206008c08f8c0d1b6232aa081c99d007e070c1a18163181a269c2f38163047608fc5958c9701ee0c7c09d803f036604640918103133e26bc6b9898a847f00fc0e186c8847706740b18c0d047634844db423b833a342c667899c843b06cc037856d167215bc5d8821d0db9067604f803e82c700fc0b1819d1362008c6ee8caa833b00fc0ce81c380461a620cec9a102c7314401f409f83661d8201fc03f181a010201fc03f013e0cf40b1803f067a027c1a185e71656187c256416398b619ba020c0410be2043c19e803f013e10ec22f802b060e100465d8001195606b45a487c900ce01946c086fe808300fc04f819d18b601fc49c811f130d00fe11d81c31482010401f8379148600946d581171012058a11dc09f008200fc1bc81c30476294c65d81af000232aa11dc43b067a18741458d3909de06b41f284630869070e0208cd5007f18a42f8803f008206de5338119024627d40548a52807f06dc04f803f149106de012810f0082027c3ff8d3906ae0f940088025195600fc18640ff823a1cb402b404181fe0fdc020809f08760cf465d8001195606b462b40ff808201342f881b7023a08fc07f809f0686179c595861f0c7506de02089a1133a189c0128cab028b06bc4cf40418c5217c404f8041023e01fc62d8954808317c404f8c5b008201fc49b4041934200fe09181190686179c2eb830918c617bc2ab86170b3a17a42e68cbb000232ac01f804118b6100417880fd0ffe121c12a83a506b20f9c2d5841906fe17f42ae858f0b2606dc0e181450aa215dc0d181dd0476104a2f8c09f033b32ec1a180011801027e04f8c0d0be2027c314861b0d0a06745084685950e0464074880f13f9186e2f8809f0c5226ac08f8a868be3027c31485f11a4226ec30a86ff0ec11856078858a8be3027c31485f107fe29722f8c5f10402027c09885da8be3027c3148d211355176e1ba80f10179153e36c8434895710e40d68760893704c42f8820101d221fa236c49b0d09106e08f8119139a32d450e43fd835e294a1c1c1af14bd0c360d78a58813f0c3404f83430bce2cac1c1803d192e04ec536833514d2303c4fa80f7025218521d5c07f12c90e0e5368339129d0c3611f809e837b36ac087803d004a0cf41c18343051606bc1ab8cc1061a17a42f381ad14ba06f41fe85cd1656215464b813b1a1e1194547833508a62d6c6ba8057135508fe1a1861b0bd106366d587ff023a045c1ab899d02c7359c4f8409f813e11b452183430bd2179c2b48b2b192e299c09d841b199e27d460989a0813f11b404f818d1b562acc64a885b0246281c0b189ba831b36ac087802506860a2c0d785e9035a29742e68855150e216c4d5409f9b56027c0c68ab5192a216c0918a0902c626f20c6c343051606bc2f485cd1512216c3a34163948202a6074880e813f027c5248dab0246290442d810f004a34e43ff83e506ae00444ce409f81fa36ac0878025007a0bc41c183430516338c6608d39061a17a42f785e7035a06bc0e881d3095e07040c683e7081617342f18b2b0bb6325c22a80c90756296442a89a70146027c054854f047e058a1d5c85b07520eac29b89af09560a0236cc6d908711d1e4d684ab14bd1b7e03f897088db11b431dc07f129d11b603f802506861ffc2f483570ad22554665885b08d912ae074850a88db24b46b3893c86b728044078a40867f1b4c20887a685eb12ac257833e84ab0fac1ae82f482270d6c089863b04aa11b2325cbe503da0dc427784f503fe2dc41cb43ad87a60eb22c5c3751685087610e8bdc8a1708040988cf5017a005c1ab88650be10976093825d0211131e0078d12888b192c033865a8387070c28584448837046408083ff835e1d8215ec6df180904061a185e90b1615a41788119073e32a46cb800100060c34673810107fe131c15e841a87770dc41dd474587a62e8a397c4f908951b5650089b111fe319454b40ff948203fc606836d0172241a07fc8ff153628e409786d51361039e07f8c9681a7039c069472d825e2902391c119152d1bde20180768dc313842a246df8bda015a36ec4db1b6a2eea367c01d0d3106761ba8d6682070f641a285e90d9e040c1f2819c8d430f5c54c409d8d42261a005c09d00150ec61ce83d3076232fa337c66f12c51b6627884628daf2724488801f16622a5a364c07f1259170601e85c0811b0dac04646c39182015447f46bd83a21d22358c1b91a591a8602a8ae2843b0f9410e468d8392114a256ca6b00aa2562184c4ad095e0c22339c00f193d197628785488ac7363c2b18bca8c530c7c061462789f21872311c0291b25187630e81ad051518765c48d088bf3371463645db8aa617461f284348b832e6460744e3877a138c1dccb7f077116fe0e28cc48b6f0b5c389441b8b6e106a2d8c4db07d2232c1a145a7896a36222d2c2d703bd137e0918bfa83cf049426f41e583ca079c2a745a1832a2d7a2bfc141023231c2251c4a317c50bee01082fa833b0d5c1814197832e067400c40cf8472033c2bf430d861a0d0a24bc49706e60c0a2cbccef16be238a2cac02300ae01c22c3c72f0e5a1034361454180fe257228ec403165d145e2ce81dc861b176c186450180ce06aa0fbc21b044e0bb207dc1f70b4203ea25dc1c5004a)) (q (ReplayFast.packedGroup 6 0x70e03980868227015c08b8992819308440158335057a070c064800b060e10ec60680f7011a0d044b58981022632dc09783571a02295a089c00b1032205c49a841d128e361c12a83a119922e341f283eb07ce159c3558589041a044c52b4341860e08440648335005603dc0468c0d0386002c1a08cb7025e0d5c52b81af19fa2992046c13317220234325434181920cd40e1800b068206bc6948a56868329f44fc8c6913490c260118d7e857f10c422c83b6857b01fc10842558016361c636423f97ca07b4076837109de1c9a108c339010d071e0dc819d002e36f20e1c00b148d032600580c9148d06d608c8992819303246158629038d03260058a7b036a002c0e18a57035e048c625806f0ade159c2ce8b2b0bae2cbc64b81bf11e62994431885f10b61fac66c8cdd134a103406480f10b4a077c54180cf08aa11120e1c1b500e6021c0058a6510b62694078880f13f2332c2b585cf0a1506d60e181b51856071e00589a511e629ec2fb8cce838706d400581c314ae06bc62588f28387002c4798a7b14ca2fbc42d8561134a1734076850a836b002c0c4c07f12a5058e30781d70f5a37443d7416182fa30a461d4137855234d2095cdc318b103160478018813b0614028c3e10cd100fe0108c4d05f1002e01f8cad013a014401f800b0d9e06d4520813703110276028803f013a0af401f800b0d9e2672028c03f018a002c6d88cac801702740058603038e01440628ab280a3058c005c1c7018a00fc00e8037013a322c6028343195606842f485eb035a2e74028800b02560af4559412b803a04aa005c2f10b5a36e44db8161001505f60dc8750818b00fc062817d007e30140918119038600fc602810f031205f20e3cddb007d070e4a685c913e5062601f801d068632ac2f581ad19c1031668580c482fb00fc00e8c05023e2cc44ce412b966226ea080c0ed0b1500fe01f812b068600fc475817d0bce2cac64b813b0312040401e803f0d32008c4668d6511be303c19a88f683130d0c04e8101007e06241bc88f8831317a42b4809d020200fc0c481c30bda11aa0c4c72f11f1040601f8101025723ac0be803d007e16fc47d4101868604040be803f0bd2179c2b48b2b192e04ec0c4812b0422071a095c8f511d6027c08c812b11bd06262f48569007e23d401f8ccf1199058e615809c82030d0c0be803f0bd2179c2b48b2b192e04ec080818b0386329c11f8c13119e048c46b41018bce2cac0be816304d2325c09d843b013a00fc0958c3507ee24a408088e882c717a42b4803f02c6333c47a4163813a00fc0b1417d9a1605f20b1c16311b505f604e803f02fa06240e3810f179e084211fc8df0232239a108c8ed024623d20e3c09f0a0601ba0c4c17d007e071c1088ca7031208040f6823f118a046412a423f807e08040f688f50b92046446f4211807e07960d988ea838f05f401f809f11d5070e037818b838623aa0bec03f11f2027401f817c831300fc466417d82c6333c2d688f482c70fdc61a88cc813b342c04e817d018b0d0c5e3801d006e0bc42f385eb1656175c0f28b9d165e325c1848bc100a207440c580c5057e08f41088cbd038d0276685817d0c6608fc04e816312ba290408b811d140217244d8416382fa2f1c11f83fc813b058c0be8bc7047e119c0be8bc7035a18cc0878189047e02744d0812f00ad08fe426817c83fb0d4c1c441bd87ca36f20bec1fd02fa316c0be823f013a00fc62881bd120d05f601f835b004a0cf41a0817c86b7027401f86271b5623b408e811711be22fc2e488cc847f027401f88eb0c4e00fc14581c3835e23b204ec1c3013a21345334163973a331a04ec09d0386301442681631a8a0dd20b1c1c3180a21340b141c3847e00fc4778dab0246216c01f88cd038623b20fec03f11dd027601f809d03fa0d6c54b8abd122206bc656435b83fa02741ad803f024624246ed8a4086b730140fe809d007e23fc1ff890883fb21346d5809d03f90d0634c86c283fb00fc0fe8905121608ee0d7828a83fb048c476417d80aa232204ec03f013a05f41a081fd023e04641ad823b0d9e0dd6076810286b7234436789b083fb02740be8c0503f90d0654b86cf122107f601f809f11fd05f604e841d007e0cf401280550d321b0c4b0885b03fa070c497409d82fa02740b18a67021e00fc08c823b003a0d0420d8ae708ce1d121a0c1b90d9a06245ce85eb06820f641b18a208477230c2e488e482c700fc36b811f02c6376c4d8409d82fa043c19e80250476070c04e81b90cfe21520e1c025021e00fc08c81c3035a21542ea8565031209561b188de847708ec426823f807e23d211dc03f10b6213446641c399fa0ea45d2417d807e36ac0be81c3180a24420e1c201007e03b4098880f017a0d5c602891511ca1b341cf891707b20eba0becdab007e1b5c6028163807e05f2081c12302320d6a01fc1030476043c074804d007e026c0b181c31482048c08b81b718a21b5211dc03f02c6070c52081b50ec1070e08180e902c600fc0e1858b01d2203c6288a0119aa1c8a0e1c10301d2162c01f8c511bba1d820cec201026233d20b1c103033a043c07481b70206070c01f859f02760d0c2f4856902c606cc1458a671aca33545298c4913e9070e0e18c0d007e06cc145863a8387058c03f895482c7040c074819d021e058c0dbc31f06ea) (q (ReplayFast.packedGroup 6 0x2c41088b6304de2d6c5b181b904de1e843b58289021a2b1c237812904c904365b184b1037200ac25f8b71001a131c10a824f00d2348c1a7838f0722097c2674061837206b41fb83f502f610ac0ba868b01f2018462982d702c61ea45ad85230f550186345852f16e2085c10a86e30f3a07240ea875680870ce4058861b01920cc4058843907ee03e4086821100c2010c31c8c5305ae044438d852d0e31010e21c8437076e11341c8804280c30324198843907ee043421b821100c211342b9406181920cc421c83f701f2043421b8b631aa218f4030844d0b8e09ec12084ac830b2bb41458acc816309e4058821117b60612130cdad154106160648331037206b4015868b048a1a140c2815b02ba098424c82c70a7e1d4c5e8809c8933162c234c469081d09865b1824b08de126413080bd024219e20c2c0c9066206b40dc868b0d0a09140c28b5b0972102a223ca9f174a2a4a205c331019214bc22380f905ae1e6c3cc840b0f3d12e65b1826e830b032419881ad03721a2c12280f90d0a06142b9446982460a2c576440f82462b32159c4c719e90486090828b0b81061616b84b9030a06842d2859b0b3a17842f7853709b20d1c576418596c600ac0c283e1095a1e6c206879882432b344e28121157509ee39b87130a4a1cd213cc0b1087109de02b89a280c309c40308abb14ae09d6070828a848b09e46298aef159616e45764241905e1af2117ca9f1526009468a41d195ea2bf456a8b030cd60f4c1ce8b4f0936276a070c11114a902c61fb8331019202c407081ad037205ec21583e50c961a2c5ad80f905ae058c0ad81550a7a0fec084898d0ac22d7c2ab8279178a066620787dc82c70b5c13a4111835e2912070c0b1089a10da058c3f70662032407080b1035a06e4215868b059e0ce4083c3fb16be034623484528163084403f80e101920cc41f283f701a218ec108806500ce016c01580f9021a058c0ad8155020e05bc3178353072e02c41a88c20820f162c31e85c919ea041c08886eb0b1e0b8c07a81c901a60e2c28681d10e66164c290873682c7032419883f7021a0384068821100ce058a086caf50c3a2b52070c3f506622d945b88217042a038421580ef8ff6114a070c0c906620f941fb83f516e2085c10a80d10c762d8c1c8821100ce00ac3e280ef04b208bc1258065083a01fc0e480f901c2192c147827a81c309a41598151051e0384417824481f32a7c30e8a9281a30cc410880c9008603441fb81ad037210ac0ba868b059e0fec2cb40d186620844021802b01f205b403180d081f3032419883e507ee18ec1088043005603e42c2815b02aa057412082910ce601a4678810d008a066417182770cd6155c6ad83d70cad161606483310422010c2c281630cd70a04336458584220cc402180f902de03241f283f71a7a19ac12ccafd15aa31ac4ed40d184b20e6c66f80d104b10d4e1a9864e82ff285408b8aba81f300ac0bf80150b09010e1fa802b16ca2d8c6a88b71042e085407c8069002a010c0bf842b0d191a2e57a828b15a91a1652b828b157519fe1c88c3a8cdb2bd457e8a6102461d82335c0b30cae373c3c946578f7e1ef429087ba8c77224444f88a10c76228a327c0d10711192e52b8ac314b62aec31dc0251a6d186e0ad83bc8c333444037811714410a3e1478a7d0c1f0f5453d41fb80920c642c240f5835207ec17380f504a117de37885230a5a1bca2fac0ed03390ab656b83d515b1075e02b8d87004a277c4c9857f13b9066e5b184bf030104460888057039e2772088c1d707b21d64088819a83af19ac02b899a82c7183c2b982ad0be2058c0eb8dcf0a5a1ec2147c3d9051d17c62f883d507b22aaa2f8cab107ae2aa2246c7e30fc214943ce4245891a164c39b82450e2513760d284dc8bd7149c3c945db8e221c04135870c8a8b025c0f7850f0a89172600788288b83140c52b42758f021db413a87a88b57048c54b4209804a0822070c76b0d761e5c070865683a71e3c0e9874c8b271c24327872501c21ad213cc3d907ae0a2c57042738b2609cc3b282790ee5167e343866d03aa19d22c9c68b0cfa09d433b450d8eb614343ae458f8de21a5437242b1804a0ac22c5c69b0f861ab435445778666021a1bbc3770179012e017808f00962e4a2b9c6191b9e1f94292879e8a8b1b84623854484ff1a84528426f84de1bb43c5426f84de09fc13a877e84df1d9c137876a8ac31dec3f982750f1915765298117024628622abcd9114ad142e5308123022e28f2281c123023a2772244cc6b039d0a1e3f187df0a521e72141c66d0d3e1a8a138c5030dfa12243b782710f0509ee28582830ef209ec3d04283850e0a0c3b5450b8e0a1cd413f871281df345c40080ee8a070b4c3b486fc8133026400c4487890e27e226ec03519f615cc03b437986f232fa256c4ad0da10b461688cc2890f121c4a944ad8dce14943744487800e29f2233c56b173a33ea22cc3d7178911160908d9c8237046c003441b823e26ca209c12313810ffe197896e87d7045c68e8cc887cf216c4d1423186be08c21d0c11f07410ebe0918d14875b2d7c22943a98232377a1d2c02d063e0d9c17f43a187aa0e7426e43798bd217d41d64375873a04841d7435b824604644a040959812025400c434f8252308a1a0c34f06f509561af8934841b170400380031879) (ReplayFast.packedGroup 6 0x115419a81590a72114c0c88bab00c601640338b2306a60d441ca405f84220cc402e8335083a032413d804307ee0f9427084f109de18ec698805f00c202742898451089e16f4032805b033e0234116838501260e5c1b4826e811b017c10880c90662107413d804300ba13bc1fb8455066a0f9427884e10c7634c4030805b00ca0fbc12881ff011a18ba04ec05d08aa152a046c54504dd01860ac842f07220e3c25e835518aa005c095405f81920cc420e827b0086017422a84f1085e090202ec33900be16b4064833100be0fdc02e841d04f6010c046842d17b60fdc0198c2b16d606040c3824900c212745b98c7a811b05840be847909920fec20380d080bf0ce419a841d01920cc413d8043018213e402e80ef07f6017c2168087011a092417682270a020cc420e80c904f6010c04384e7016a1124433809981ee2dfc1cd408d830217ec5b5815b18e9017e20e80c9066209ec02180c109f2017407784e71ba602d421a8d5d020e00ac0468b7d02e205a45e88453044a0b145c18d7508fe0e240b1805f03da0262046c02b016a03dc04e808d16d5041e1fd8321169a165a077c41d01920cc413d80430182139c02e8dd309f210a408340d3852e165c4718d31042e0594086819681830ce419a841d01920cc413d804300ba021c0778111018210b403381d101a60384122871e81a70324198841d04f6010c02e808701de044401580c1085a13dc27482a105c6126c0c3801702ce09cc0aa8059034e09240698c7d1069030621a81b9114e2f4416380c108a5044607780c90662107413d804300ba021c0158a79022210b40c1818107c20a8407082450b0d044601580b5086a06e41fd8669013a101c23c8b6881df0324198841d04f6010c02e808707ca10a4090863b01de092404a84e905d903be20e80c9066209ec021842900ba0484661815d085210bc1f28087016a0a64335864b022209f2060cb83016711c423c84fc80bb0cd402e4061843608ac0d5405d84ca1074064833104f6010c0608b7500ba02cc0778a7900c210b403f8b7506422dcc661825880c30324198841d04f6010c27c80e100c103be20e80c9066209ec02180c101de021c5ba817302d201640338b1f06a6058a077c0c906620174059841d04f6010c27c80c116ea03843458061886a1074064833104f6010c27c868503f2018422680ee83f316dc22340b3883a0324198827b0086030405981ad037210b419c868b0d0a0914043844705ae019c3c840b3816601fc20e80c9066209ec0218a7901822dd45b98cc306420a3c14440b383f2021c20e80c9066209ec02180c116ea01740e8844d00ce02cc2f582898f761e3c29480b283f3017421a40c18672030402e825e81df0b5c38c85270e39030619c805d083a0324198827b008603bc216818116c6021c015818307c20304070868b0d0a1b1414482d703f10a2638a840d0d81030619880c900ba107413d804301de10b404386ab03a206041538b6317020b44355828f03020a9c3588331019211b4060827681df03bc132c05d0672097e5ed808681df03bc02e8331019210d40d681b90d161a140fc82d7067e1e92077c05d083a0324198827b00862d8c5ab84c7001a085c10a8cc306720cc40e4845316a21d3a02ec335066203bc2d08177083a032413d8043042210a421783f707ca017416184e703de0254132806704bd09965ad82c908a5097e07085db0d0909660598289050d07be448887b057a222202ec0c90662107413d8043042203bc0b683f707ca13e4274863b012a07bc02e8d61033a09620f7c41d04f60f941fb863b1a6207bc048825984b2099204ac0951a6107e6030844681df0cc420e80c904f6010c217842901de08441fb83e501ee0a6416182e5044e313c087825f01c21a2c0fc868485cb0ce466180f70852056421783f5011a08d45af868c858710a421783f707ca192c33580e1048a07e42234299885e0fdc1f2841d04f613e427480f504c6096431d8265024e07bc69f8d61021608b414c863c84cb09940bc8057004a2e9c4e842bd835e1552144c52b0f2103be5ab8b65042e085466180ee84b309641448acb09122bb2144c3d907ae2bda13dc0271135010e19a804284f3283408c8ac284e72244450885b105503e65618abb10b62702021c04308aa03e421841a99a4632020bdc29d048e03a4678412184460b1c16183ac81f3010c0d4821107de0fdc0ba80f901920cc40bd83e5037206b422a827301ee1bbc0ad84e30242143c69882cb08ee09ba090c543072202f40908dbb030909ce22a829705d60b94015815d19e103e60218455094e06a41fb83e503720cc406480f91afa15342a4838f0a1e34c41aa81ef012232bc137c6eb04c903e606483310352010c22a84a7035a06e41fb868502ea05ec108802b0a92144c310827302ae03e20d4cd050085025601581a902da025441a426598da02c4565425f98da2a4a07cc0f90a9909060708720821b024462c40f9897a33c2058cacd159e191c4e24043857a010a030ca9f07ae2a8a021c0c90662010c0d680b101f2186c03040f98b5a1a2a030c0b101f222640648331008606e46298061035a2f94086416381ee0e62086c10d00de12ac2b38aef12ea001c51140f9816216b407c410d822e04744c840f981920cc40218061037206b407c868505ae04342058572821b))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c048851f16da044428380fb083a009c059816100c301fc03041618a3e02743ef80d107f62d3420281990dc503ee04e80fa82bb0e946468bda81f709a43ef80d1054a0a8414a815502ba1a5c3bb87890d7e197c0508233091603ea078c3130f7102461eb80b7001a147c3f0811101e2148428281550fbe02443af824b071e0fcc17e41118a3e0442078c51f01e212320abc0251a2233240d6810f077e10ca088c7e310e62db4078c0af0a5d02de05b8a7d016e03c452d8a4b035e0a2c53440f181e202dc2f28a6881e302dc53e80b714d203c40888a5a81e302dc54280f1016e0f646978363135103c605b8a7d016e03c452d8d5b02ae06bc03785690bd20a2c15b415794b62a64088ca85004a02d2078c0f1016e04440dc815707b22a120abc025068a34542f4810f00ae15a42e6885513ce332c4cb411195c2286c5e581190bd215a403f81f4816f04440ab80b701e20ccc537807f044223ca0acc119142d055e52380b782ae0f5c078851f001a02dc5b6807f06660564010855307ca10cc0d68ba482b3002c478415781e20ccc09cc00b14c502de08883d7016d04ae0058a92824334bc4d84111821a00341eb8a6d068a17a42b48d11035a173401285d105f103c60788110819306bc06441118a3e2184030410d801a2a02078c51f01df10740138060819b00d437b40c997d6344205fc1cb0ce902ee6128bc6816f14243f140b587b20eba04cc06304950226585835f13c5018605b808909ea139c0308087005603dc05f831903f6367c3a18b7506ca120c6988163061e219a044c061010e02dc04c80b501120a0405d8a831862142c3b0408981d200ac04480c8816b02dc0438061016a11cc04c862901ee02ec2128319073502d605b808700c2026427b862901ee02fc18c8110813300ac5ba81fb017502463f186bf07961f62030c0870122018404c8067047d026604880610266021c01580e906d602dc27a84f909ce003404c83fb03ee34c42418867005607ec2044099812203bc05b84f5097e02d2030c0b7012213e42738087001a2db4078806100ce01640688d5d02b605540fb8bd1021208940158099019a348a030c091016e13e4273808700560034086815b07f607dc5b581e900c20ee2086c0f101df003405b8b6d01a30a1c10385330a561fd205ac0ef010d024604380b7001a048408680b50122019c5b680d0812300345aa833a811305740ad84f709d208040e38263033a02f41fb83ef00ce02440448b7a821b04840ae80b7010e043423980b501de019c061812a81df003401580ee821b048405b815d010e13dc1738b57021a019c061811187360d040b1410d8372048405b8b6b03020b9c0438b5709d204442f8810c819304c40dc84e90192071a090c0b701e20482095c425073504860068b6d051e0a1a088c087005607ec05b80f7005606e40068b4916da0a640058a8119221fc44c0410d8c5200ac00683ef021a04440fd831916420c4425b821282232a8420d822e821b002c54a8107936a216c55440f1816e021c015800d16ea03be0fd833a81b7049c6d340d3892a066a068c7cf0fa6149c3dc40c984020aac67a80bd1b32099c1a882271a6103061ec83d715c102fe53c800b150502de00680b7067502ee20e8a7900822a0a05bc431086e021c015817503f502be28d8515042a11bc5b8409d8cfe030a04ac1310c45024e0d8828c801f003c1a9408d81e206da044c4b70945018e18f849680c30fbc433405f895e0dfa02ec23301b5011611582270392169a021c11900ae2642009c12304f1003619c800d07ee097a006c33901920cc402e8455083a09ec02184ef001a02d40098087005614ec275804516fa0cd421a845302d22e0c23f864f00ce2dea022c0c90662017422a841d04f6010c00680b509e213bc21a81ad02b60a0c23486848027017420e80c9066209ec021800d09c213c422a8121010e004c1f2841d04f607bc04a401381920cc420e827b0086017422a84ef09e2138400680b5066a021c0ac842f07ca13ac31d815d083a09ec69880d300b6056c03080630596090a006c33501920cc420e827b00ba115402184f100be084400680e109d618a401584ef0d0a024c0c28089086a004c0788d9901e21344046835700ce0112046c3791596155c5c6401381ee00ac033805900262d4c046401382d2004c58f408982e210d2022c395100207f405f401386a6025c1bd8394801b017422a805f001a19a4227854a801b0844314833501920cc420e827b0086134402e84ef08aa017c27882110056038434284b1008a03dc0af80890026016c006817b053a053405d83570d12364451b83790309022602e805f0422011420e80c9066209ec02184eb01ee057c09d84ef09e200ac070868509c201a41c8838f013a0224263829d0c5611a40c28cb30ec2288a04ec4b10351011602e845501920cc420e827b008613c40ab809d015e011c022805b001a199414e80b7080e0e5423f8388815f0324198841d04f6010c02e802b09621384275806907220e3c0d4409d898e02bc14e409395de0a2c567408d82721bac33e867704d61a0a032caed10b62742031c09106d218bc05f406187de12d4203874f1a62024411a405f86720cc402f805d08aa0cd420e80c904f6010c1fb83e509c213bc31d8061010e0254289854a80c3138469885a102da) (ReplayFast.packedGroup 6 0x32e00680f102c22aac56c8b11160e28bc0f180cb0d9a295a065c119004a0bbc57788ab035e01c42b385d70b52105c20c805f8c6e318c15880cb00bd0586078807f001a1b3452b855702c205a654a8acb142e25ac0d7820c82c3155c4a981479992159c59580071406288c30f8a3281e3049403484b7096622a437784f114ae048c0b088ac80d32f2407b88211ace023c0148d99001a304c0aa8149099a091c1c88c09045a16cc03440a7994201ba00dc147003629440b480f1155a002c5528c85155a19bc54d8dc71536002c5528c7f1482029c1f58a06814f0c6407b8c31025226ec52080a719e507e6556800b154903c60b4801b028e07e45568ab307a6002c0788aa483f32ab43378a9b1b8e2acc54d839d07a62d3c4dd800b154a30c41d48a0683df002c5224165952e191c4d8414782d207bc0b2801b14a231fc0fc8101028e07f20ffcdb11745051e1988a49073a0f4c6978147137907f60058aa10c8e26ca0fcc1f90662314454e8a97073a0f4c0a341f9801607de6288a9283df006c5234181826a0ba45c0813b1946341a0b2c01b02d205940f78181148e07dc6428bd5001632b448041f791fe2f5465641ef8302303403f8181148225740fa8a0102522f5402683a314821b5408e8bd68303291c5208bd5012a32b4482807f12c2290404a81f5140a2f540058aa1186206044db41bb910234420b2c01b18a2291a04acbd5073a0f4c0c8405d80162904550826109b60ec200dc05d03de29ac0fb801b03de017404a81b300160ccc656890c828f19143954111957604744e240958036021a022c61702c5006e03f804503ee07bc00d805d012a002c01581b314c633540fd81a1022216642b48595134104460ec83310805025602281f703de017404a40c58366329a04ac0a90366342c65389a0808b01740f781f7003605a403f800b008a025455f81bb0662044204ac969157607d450a4045957e00ac0a381291a7e06ec04a86b3029a055438b8111008a20d436381d50df62e1c10b804702ca18f41c980c509490446201811083ef01740f78a6483eb34642b38c4883df006c02a8d5f152205ce1458025035e05cc3ff417b81ee04a466d8d751702373433941618d2e1a4c1e186a6812b04ec6ba8cdb0e620f141e387290e82003c19882cc80ab357c53f404b80aa254a00dc05d02d2006c04a8ae302c22b6c457891507a60d1c2f48569034a002c56888950dc612745b986471b8227340258a1c82c32b6c36f800b15a22b8c1e983451a5e179c4e68da11862287204ac01b150e371c0b4816107a60e7400d817b012907a66a48b58812b002c5a789d705161ee40d681af00ce025452e417b86320ae20b0ca7f003701740b4816103d2006c6af800b159a24341e9817a803707a40b0805d02d2357c0d9800b159a0f4c1ce8cbf1a5e1be40c885e9138a006c55d856901d208046cc806f023228520b0cd5f02c207a40b4805d14ce00160d983d3073a32fc69786f90bd200142b4872b1a9201bc08c8331139e2b040548a1e82c3371c0b481e900ba06cc0b08cad122105861e986f9003a23ba004c161001107a602e8d5f14c9065e0d98d110ade2ec41f48b9717ba0d5c0cb419f873a06cc688856d1672159c17785a9134a061e08f8c6b06be307202ec19f00ba061c0dbc00b14e9067e642819f030e01740b48a87073a0f4c1a28d2f0bd2179c2b485af1a92297402680f7036e04044f741b785d21e7432f8b5901b208e41e785590b8a1b6a0cfc05d030e06dc0cf8a5d068a17a42b481d1125206bc5e341d19a9229720dbc187033e01740d4c101150e34bc4d5419f830e01740b483d3150d058622183c9192501760b4818700ba05820cdc1b3068a17a42b4806f0df2008c0cc80e90016352408c89f7101e29520ccc00b134501760d9805d03320d1437c85e9004615a4037810f001602344d1419980ba303400583d314e101760d9802d03f606840cc83450bd217bc2b4859d00de077c07b87310cbe05d40b887db0eee124402e419987a6302c01681fb034201fc60683310332054c5444199981a06cc49b8989194e15bc5d88c8307ca358a0b0c161030e1b3c47e416182d2061c2bb81990bda058430183430bd215a40d98bc708d601ba0ccc00b03321b3c48c419980160f4c0bd88f0830f29fc0c385770332061c4794199993629ba0c1c123030506460918190832f2d0c52b41919a66137a0c3c1b3005a061c0fd8d63063e05d43904187863e2f0c0d9831f0e42061c0dd80f7063e0fc403f874306762a0c430836718660ba4272865c830f0c7c309417d8e621acc1e38740801f005c007416994962a2c0b4817d010d060e5ee86dd07ca2eba0beca7d02d20ccc0d9800b02f906060118caa82d32a2c0c08a7d1516060c0b4802d03f606840a9833115190616091821c830701fc4ab41819abe29a20beccad123505ee5d080ea82e70d5c6878a5c82db06840fd4169801629ca0b3c56f0c2e16742b3889312de13045744163882a07142118153081a11020b0c4f3089504460e586fa81f700940d98841182903760d884db17d1031e074819c8167031c06e4091816e16b4059850901220034307811081670244086409d96ea2d5c12784ec812300341eb81110a0e147c0488b6d016e03ec0598c0d0a3e02740b087df01a20fb45a687db08221b8a059c00d016e)) (q (ReplayFast.packedGroup 6 0x312408b856f0ad2185c2f4834507b617fc2c180d90c9204cc4bb833502c62bea044c05f0016001c65a807f065e0cd40448a5d1576283456282ef19960e7c2b8834c811306bc03cc00b00f20a2c56840798016136c2d8888d12d201e45694065942a3144513406187d208c202fca4700c2001c02f810f00ca34a452b8dc90241019602f8061000e0194586811f023203ea032c13d05d2043c032814f1701019602b86cd036a277202fc061000e017c5418c0d00fe34a427788991b9204cc52b81af001a0cbc0b280f1004613bc0d7800d17f2159c59582bf017d017e541805f00c2001c27882e90dde1524288806510c20572032c065000e017c03082e900fe0f0407b832f09e2003406f8aed01122b5a06fc0df12d604fe42d893481bf00340778269009a07140e580de81df2c2c56e885b13c5019602f86cd00c1017e030800700be18a41978a57035e003403f80f10612159c5958065017d017e52b81af1816001c197809b00c2003403f80ef00be30fc05f405f865e01fc07e810d027e017c158413f95da12ec4bf405f804a01c42b385d7165615bc2ce82ef073e0d741ac85a9065e01fc1e08417083204fc02f8974827f106420b81c509762ccc649889d007600e409f85fd1a961542073c14f01ee35ca001c03d01d204c40af813b01ce000c638413d8aae32d42e04121822e047407dca35196a2792077c165196a03c205fcadd02c22b2a053c3e901f50186003807f065e03bc053806114a22ab45578aa9153e257c6068a950302303454a8bd50c19018605380ef000e03dc03f83c1009a018413481cb15062a04174812080c3295c0d78007065e01fc09e806113062bc458484bb181a2b6a030c00700fe0cbc52b81af027a03dc1e0806112fe25d4606860d12d501860d78061021e01bc022c0450add01860e28061023a02fa030c04d00c2045c0b4861f13a2288c6328aec82d307140d785750af22e6c2ce8c79050a076a09ecb13161630343038adc814f03bc00380f700fe0f0402681cb1506029c55784a1027a09a417480de827b295c091813c814f001c03f8a8301de03dc1e0804d014e09a417481cb1502048625080df8eae1d2c32983dd0472180406f855b041d029e077800714ae01fc19786ff0246029c1848121150104f65578aad14ae04f44da814780461e1209ecbd5065e2a7c1788cb514060e7c644834c814f06bc197807f028e06bc197807f078222c458988b315e626144f18cb500de029c519856f0ace04fc09e839f0b3a2cac0c88b2f07ba06fc2ff859105aa068c0ef40618d2e018432441659466288c4a384bb142d029e57980a71309051e03781218ace2cac2b78bb1104e260c30f8af081e3278c4e889350976271a077c335000d018616c83dc8093080c1bb4007803618a4003801b00c201fc07740078036001c18c804901e213bc11f8c45113201fc1f28caf06ae10dc0d68b97153226c44ae8c69140103c6078800d02420ba42788549059a1b34108810f1b56059454c412181e229040a385ab15322a5c1e98697024201fc61881511baa1afa0a3c0f1004a154c65583e5035a10d2024c01b000e03c407b800d009a012413482e909e21524166821100fe072c0878dab0806194c3a5815116b21ae2024c01b000e03c418c804909de08fc622889907ca32bc1ab8437035a2e5c08dc4750ec1012600d800701e201fc0038319009203dc00d800d023605a40f48213028e25bc1038a5a8427084c3488abc8427048c3f6414781ee01340a38abd12da081e0d78d430342124a0f4cae9139e191c572416981ee01345aa8c31034204ac2ae81e912de05a452d41e9828e2af44b68169835e350a0a3c3d3197e197c34b85e902b605442b4879d03d21afa095c973143e2ba4572858d1bbd046e18c81690f720a2c1e9830c820f00942c68c0281e3291c532831901e213bc63f823f1132295c03f8113004a06bc065807081e3003403482e909e215241668211021e049c03f802500d6032e2438566816326145198b0b1b422c42034ca5700d2170403f81af001a2a0401581fb0342350c4a9406994ae06bc012800d16aa01fc61881a100da15bc2b3859d00d212840ec4069930a28cc585811b1621001e00380cb0083002c53c40078196006c003804118fe1b3400580b08083006c065800709e20ba40068549059a08440878daa800f0104095804100162b3c55d81af000e271408880231a2a0f4c56684ef1132285463480f0800f002c4488acf00d228540bf806f0ace001c078c07f12d1010621f80f11482041c0208aa313662a841e9835f06e9041e07e802501e20bbc07b800d009a026c0208aa310f22a84553826107a60e745fa865f19ae036420b841906ba0d6461c4041883a0102078c41d004a010407881071ade051c1e981698476296a0a3cd151a5e104a083c0f1002636aa078c23b1585032e00d80cb00c322d403040cb819631fc0658a65148e295c0d784ef1af1032e065820701e20ba4278854914ca041c078800d059a0844087807f001a02244ba814715dd022604481ad0bf103c652b86eb01e22b6403f8168840f003410382e9024e13c42a482cd042306e41574207819603c45324161952a187c4b540f1801a03c2032c5c100ca295a078c5c114ae01fc032c107035e0194044ccc90ace2cac15880f10c3e0222078c25512fd) (q (ReplayFast.packedGroup 6 0x10c09a805114c9010e19780790366010c0118bb50646016c1568b3d15ad016e19180c50ada2ce40334019800e295c26b82d7001e000c197851f00ca010c00c80608087029c4e34019823a010a007c0070006147c6188b55001e01240d080730366054c00c4049826203dc024802906e2367a00cc01900de34440ac8ad680330cbc2b383310161003e61880070632147c52b84d700be07b45b18ca4800729fc02d8003001e03dc03581351b1606cc4d280c5004600642b38bb502be2cac191813b029e325c308406b8006001c035807989aa29ea035c1b3134a0314011856d176a2ce4532832300cf061c53d405b800e003c0018a570362135c039805b022601bc2b7856717622cac21383e9066a02fa02dc00714ae135c28f800305ae019402d8a6480cb13fc2e080408007003c07b80650e06003c032800714f606cc0988cb509aa029c50b8acb073e046433886a50546000a032ccb5000e295c26b87cb00bf001c52b82d70a3e13fc2ab8040801f003c53f401980320a8c5b5864d0ce2028438340198cc21cfc35280a1053e1df2007c019001e03dc003804d14f6017c03284d109ae295c09a820b06ae019c26984d70366031402b856f0c921a5c338859d0a621a1c0ed81df02aa0a4c0e0823d0cce1a0404f825680cf277c4e389d1132606cc1778b97007a107c64e406580c204d44d2851f0366015c34b86a50ce20a8c09b868705a214ac353406194ae018403980c50226032a030c9df03ea264a02fc00f14f6299409480518366014202dca57036204a4028c3e90375010e094851f0d2e010c35285310a461a1c353815516b60422021c1290a3e010c52b825b19861a9c2958687008f055414a8108808704a416b868702aa35740844019801e001c28f80431612001c28f8019008700a407b80e4803300a400780f7000e2b5c5768b07004a305401e856f0ace16ec5958c0f192e28b409d8d990086079c0f88a5704a6024a007c3a300e603dc003800f008e135400c81e300a2016c0a8805f00c20ab450b8cff0d7d017e4ef899313a206cc106405180e609dc0bc803d03ad006600c8127000e003c07b805080b7147c02d89df138e073c1ce820880a3011c26a8051023e016e1d1851f0c921a9402d868f06be029415685df15b1016e212849f08f501464ef819f138d011e56d8b0f07422782007c0190746001c02180f7026201241d1851f001e13ec23c834904020acc03384bf0c09003e098809b04d203dc02680c70402003c0238cf909aa19843be80d9046616042d181f2808f1924352867b0d26123c0594043826203dc02480290a3e20cc0478d9909f63584079851900862dc4167404382aa0a440f340198746001c28f8a5709fe136416b80430032140c020404394ae0b5c26c83a30a3e13fc6c8804183c21a9200cc00701ee00a46cc808f0a3e2d8c00c816f02d6014200cc01900b6011c02c8596804f0714544400780be001c06e805f00821074013800700ca017c00580430082001c1978a93004a0d0c2a98b77195617a41f281ad0ad210cc66484f104c1010e003805f00821074013804300cb0c7c016830107da0bfc07b87431866144427085430a920e340aa83d08087001c197805f00160104006800700fe01940cc804312d2216c5bb89768087002c0cc802301ee010c6558343029e35cc0d785e901f22aec2b485cd09de055a032c007196a017c020800d00fe010c0058969128a2ddc1a1897719ca17a2021c00b068617a42f385691656010c0e285bf19261894000813b035e01ac0878dc917020ba413c404380162b4c514843f19962bea020c04100be001c005832f1489010602f80070082002c1978a748083017c0208065000e002c03f804d01ee0cbc606804312fa25dc4998185199e259c19a856701ce0ba44bd8589128a211c613863f16b2190a021c32f001629e4606832f001629c419781b3009a06140218023023e333c697856f0ace15ac2b68bb10b3a185c2c4857d167202240458335001601e407381631451022e1cf808b184e04541d980ab015a0b84119809f8b6a160c3e0408986ae0e9c6038bac80f306cc0058ac5110e130463c4043865e0662020c05f000e0104021800b1a9e002c1978b0502e62be2021c05f0016001c1978d5f14c50106032805f000e0104005832f13ae216c568404180be001c1978041000e0cbc07b805f00ca01fc00580790112010c04f4089829e35ca03cc33500160e8c07c81b300f10196605806500be001c044800b065e2a92044c065000e017c005832f03ed019603281010111037e17382e30459022602f8089000e0376005832f14f1022602f800b00ca001c04480dd065e343457c40dd80160cbc6868d5f15990226003806500be0224074813105d2057c09d800b196a01fc1978a2712f2046466883428113001c197800700be32d4005809f0232357c50a4065800e017c0328a610112180c06e800b1b29037600581851b490226032800700be037c04480dc81bf002c6d240dd80ca017c0038cb501d20f04026832f14c206c430c85690bd2002c04d8a2b15fa045c1a2813305ba1922044c05f000e01940058da5074613fc06e8a6080cb302c003805f00ca2974005832f1abe2aea032c08900be002c003832f00ca2be40b98ad080cb001c03f805f196a002c044832f00ca03a404d83c1009a) (ReplayFast.packedGroup 6 0xe60058c0d003229c4005809500570f4c69789d68033002c6068a5b15fe061457b4013800618a40018c0d1816170452b81af00de15b459c856f17620c7c53f818314f5001e037856d167215bc5d886dd0112137a001c0070006290a003c0070006291c00981b9001a009402085528027000c523800108be002c62883311549001e0038003148200940c64007948e000e009800300020054003801908be31fc277889907fa2f9408d40198662001c09c801394ca001e03f8013000e000c000801508be13bc30e40138006001c0098025000200544048d0e8027003437f828a801f06bc5f9400792a6001c001800f0056000400a801318fe295a009c1af02da0062007c007000a2a02003c00d00a9000e03f800314ce001c001800b001e004c4b4803b007224c469783d307fd00e60008015007206bc36689648077001c4b9800b12d229ac0d98563082a00e44988023199e34bc5da83d3065e059a009c003000e004c09c832f1342191c53440138026003c00180070002005409c832f18622d540d086cd025615741fe8d428027003c0094039801625a41978c3112de250c65f8b9f182d003e0038003066204e2001c0070006000400a851f00722554015800f009a03dc18c81fb0342072c013828b068619446c281af0bde2d6428b40398006001c006800b0662357c57c40298366011403640038002001c00180150052003401c82e900760cbc18c81cb0516216c0e983d3135100ee00583e680730a2c42d81448053000422f80070662357c0db401388be0002001c0070006009409880e90402202405e4003800e000c186828a8007000c00680e90052026c0038013186207ec19783190342009407e8107051606bc52d83d3197e0e7468a85ef0bce0d6c2ce8b2b0b7e0bd432c81c503ba324c01d8039019d004e00582748007000c6af8a868007000422f8331000e002c07080131ace1a141ab80028027004c6288a5c802706bc00580130ec10056232800d08c5001e532807f000e00340008463002a0cbc03481b90d9a00344d28a7b18d601061f2854e803334442b7859d03b212845404015800200342318015035e295c3668019027e25fa00cc00d000a03ba00ac95314de003425d8a80800f29940038d5f1611001e00381b314fd001e07b8a7f1a2215b459c856f1762065c59f89a50646061a001c12305610006003800318860002003c0010006001c19780b6800300040f78a470003000c3148003001a001c000801500fe002c4a88019038a002c69487cb14aa0b5c0d780c903b633dc4e24019801634a45628ad305ae00640644001800e005403f800b000225a44bb802507b202d468a8d2f12ce046449980a912890006001800d000e02dc00a800b000229c400583d91a5e268a000c041001632d453881c500160f645e585e90bce18942b485cd165606b40d78b33000234546cb810f04f2215450a404180162b4c57d802507b202d468a8d2f158a04644ec80a9145100660e28a76802b0624001810d000b32445374003800630340038005002a2ab455983d90006006469780411376136430a8a40803300140fc801580063034003801500060064002802d03f606841978043068a17bc2ce81a914ba06bc2d2404387b20f5c58b4019800630340038015000a000c0058af907b22f2c69785e913ae15a430a81d0802b29fc002c003181a001c00a8003000a006419785f10082135426b8a410c2a26dc01181fe808300b40fd851f00821f845ba8042808313fc3f0401980162a841ec8d2f068a26cc2f486150ad209845ea806e802b0014523400f801629c2002c003000a00b4003851f0016003c26a801500c629c425f81fa802b13540058a71002a06cc39e852d0e61005601681fb063e05d45e1400f800a002c001831f00fe03dc003851f001e1854020801900c613ec2658b75062a02645b88b75013a085c10a8673002a07246a682a9021609dc2cf4043863e03dc28f81a700b21ce43a1839907360e1c1b980df09f61324068401983660c7c07b801880830c7c3e8400f800e147c27f81b317d100160038003001e185418f8a7b036600144d240198a3e0e6c1b984fb099209f469580d0801f001c001851f09fe295c26b82d700ca1ea40ad808c800b00645ef83570ade0c0c5d883e5183d000e0018007000a003c0058aa5065e0c6415a8ab6801f00140078003000e147c2a080f7009a002c549832f153209fc1a285e90bce15a45958ddd00da329c03780011362040c60786d4801f31440014005800a29ac0028003000e06dc07b8319065e009414581ad035e297400783451a2a17a42e6810f0ffe196c42a80a31355003e1eb8a8a800b357c0078003000e147c09c832f000a0124534870f00462682002c32f14ce0014534400f9abe003c1d5800f0006357c55f800705ae00ac020832f03f601fc0d0845912dd003e001800b1abe2afc003851f00862aec1978c5317460d1401185e9137e15a4618800f0aba01ba021c0031abe2afc003851f05ae00ac020832f063207ec0d081df0b3216742b485ef19a631241a2813b01820f5c0bd8a1a8083135c16b800b157e147c020876102fe04b4088404189fe103c0204019823e13545ef82c10ada0c8c6c640038006291a007c31916aa2f940f68ca502ee05c406940038006012c532400394fe000c003800f0032)))) (q (q (ReplayFast.packedGroup 6 0x1a72014ca490027004c0148329149500a600980c700220ca454640138072004c01485ed148500e60098029196e0d5c01c8d6919e6290201cc039002600a444c83c1018e002c5b68a510a120d2c3e940398026031c5274013805200440094029801219540638029002227fa014c0090caa27c2009c3c1018e00240118899025232dc2f684d11a7e0d5c01c8013025e13bc2738515008e04740298567165618c409d80290cc5011e5608a61064e2b1403b82f6807332dc0948d3f11320f040638009018a06cc2b38b2b0c6204ec6ba82cd0052198c357811d0536297a014c3651a35004e0638a8e8023004c004400b8016004400480290146004c18d807915d500a600580090052031c18d831700722a72014c029021e015c08e8cb711322904063825b1ad211740e68a510722011c0684029801600a4063831b153900a618d800b001209b418b8a628017004400482f300f200a402f8a4f001631bc1da83171549002e087800a80bf0294004402990b60bcc03c802901522c6a014c85b00262acc39d83171bb10046004802900be216c00881c5149200a4004805f0022071418b80ff076a291202fc029062e0c6c063800900e6004c549860b0bba15ec0664053823a027201cc01315262a5c200811f0ec500a618d80c7001200a401c885b151100e654e809315c900a618b831b018e0024011807300522b4c54e8be10abe2cac28e4029818e002401c8029025e02e402b885680732a9c07f83b4805300a41c18c4a80532b140d2811d00a50046011862d07be15d42b485cd1b463322004c0a7010a00244778011098a029a008c029004600e421d8010807300a4063802c8053031c02f80390012008c0428915063602cc0148907199e159c595861f064e247201cc0090046026c0428039063602cc05680288167002404d8bfd007102b604d80090072079420a811f17e22eca014c029018e24aa04ac0c711f5002605680ab01920bcc03c8023013601cc04a841d0012004204ac0ab012a0c9c0284095819202ac04a80b3019202ac478818b0196047c02b812f11e9032e6d9861e8193032404282f300f200b2064c2f300f223ea02fc08511f50046000801100bd016608f811900b1031e19580bc818315d431885d9199a0f143dc40bf8002371a05ec073010f000404340b581560cac043403f87ca068401f40b185de2fb2049c11f057501e6049832b00f102960d28de100a60d5c65b805680f3029403c4077804200d42e985cb0baa178c59585d70aca18c403b8cd919f60f141e581d50a69029619580a5015623bc05880b3815623e2058cd5f015b23ac055c085000102a66af8ab4814f000402840a580862ca40254069800201a2051c01d01d6069423340a185de327204fc1b91b0102760d78dbe807300e401188d081230f04048409988ae0032005c00b149901fe0d9807880532414014892880230044014807e812b12ec478403991fe00a448a4009982a15bc2b3861700120ca401c409386560032002c0050aad023600285c0811700142544089800a2c4a040c00514ad01fe002892280f3001453f406f800a2c3a036c00513c101ae0028b0880d300144904067800a2692032c00513c5018e00289dc80c30014588405f800a249202ec0051615016e0028b1480b300144c94055800a28ca028c00511e5012e0028a468093001453d4045800a29ba021c00514c901060028a7c80770014541402d800a2a02015c00515dd00960028af4803f00144934011800a240a005c3e91682174c5d88d8b0841001e1fc84c6800b001419e8000800b004400f800b11e20c4c5fe8005065e00b2002c007003e001437c8345004600ac01888d70ffa001400386f9004606cc1a2802b0076007c01288cd100a038a015c007000a06cc2f48569003e237c60b802a8073231c01c88d88037117c00d400996560022016c01f11ee0f4c47a402b803e23d2012c8ed003f001c3678005800a06dc00f85ad0021007e00280111856002c1a185e90ad2268c6678a708023001400881388027069400f847c8023004c008862700590046012802d00560d0c2a987ff0bd20f941ab85691992043c47a885b00222332016c02b004a062c655402b800a00ac14581ad00160d0c2f48b8909f20382015c005001600841a18cab0c121ffc2f483e506ae15a4319810f01c229c400883e680270cf46e3400783de00161998634800721bc2c8400180020104198833500860004003801518fe000c002800b03fa2a8a001c331008600140068001002a000c003800b01020cd400989f7005a2be40158afe805b002c0d98a71182e15a42f48cbf14e5001603f8a47005a0004001804508be310c579800512e90116016833114dd00b6000802d0083117c3148002805b001c000801518fe01fc016833514f900b60218001002a00b44a98a7b13f2372c4d2402d800e000c00080810027049c174802d01ee0c7c3a18b810292053441a8cf1097a03d2003c003000e00040098c4308bd004e1988007800e000c000862908bd001e0018c0d0026003419a8043008229040018aa9155a2aac2818bd5073a001a021cc0b000501060058aa500ba2a8a01dcbbb0646064201cc0450189004e001862900260004198845e8033151c16682708027000c31480130002000c0058c0d08be302c19a801900722b0c52e83d30335) (ReplayFast.packedGroup 6 0x1424685310a561fda002c48d0f56148c3d440018042008c0008c8500090006000803e800b003c0118001007a00140224001801e008c009836d06ae012c00081ad035e020427c8c77077a0f9408780168003008c009836d06ae00046e4810f0562010a000c02300260db4021802300260d5c00083bd021e36fc2b585cf1a490006005801d013210b45b68023000200c4357800c8027004c00540018016008c0008013995e0052000c01d0016004c1b28389045208641c6838b06de008c0008099003e13bc204800f009a31fc30d8081040a006421583cc803f008c00a800b8046007c01d801d00161cbc05b401f98fe002a006c01d0081002e01185ad009602040d7800b08620f942aa80428017008c277800d0056007c02d8051001500ae0258091009e020416b84f509de00ac1258b75004a1b4a015c00d09de139c01580d1003a1452015c04b010206bc048800d090a09f400e842f016e018416f8051005500260118008809b01340d5400f8156003a029c0010119009e000802680a30884010404f803a01a2023c03904b900de000806c805f00040334025834a0086011804a8003000400980448017004c01240058442326c0444001800a0004615804280030024000800f1896012a002c001001e0bcc05f8021008e03b402782f3017e0c1c000800f004200bc01b86cd01020144315800506420e541be800b061617642b4807080a30c1c000800f004200dc1ab82f70b96175c61680bf0002003c0068c110115013e0998603008602fc1dd8001001e0bcc05f8021008f0034000800f003a005405b8a510be6016a01fc0bf0085000e0f58002807b0ce400140398296000a01ac07b000500c603e800280270ccc00140118a5e0044298852d0f4d00463d485330fe5000e05a8087010a003c0018087002608841938010801f003c0284029860a0f8c619402780ae0164031401f8002007a007c083001d008e196832700220cb41958003010a0cb400782210025007619b8329010d005e61780428007000c4ad40138006252a008c00312a1003e45f80038156000c19480bc801706bc025400980fe012a001c011002627c4008800f0052000c0088a4a8007003c0e180030022002c004801d002e1e14520401781da2fdc5218131073a105417780b1064a15ec2f08631027633a40af8a5105a6142426a83d50a69000e00180111499000e00881c30006005c5fb899c802f004452580170046003c0968011004e2922014c12d1491009e011800f0022009c1b18a40804f003c011812505de00440e1800b001210ec0918cc91ab2159c2b6813b16562f9c59c81e70c5a10f46ce82cd14a2116c353400f8022003a011c011002627c200bca4300230024008800a8027002c00e80090026008c52d801718322cb45fc40178026008c52d81170386002c004800313722fdc54c8cc90ace2cac00b40238012002c0e1801300461c2c2ba8569003a130c00180270052378c1fe84808053378c5214027803a009c5fc8a48804f2af45fb89c280471c2c2ba8569003a130c664810f022e29640018b8f133d004e00580090026159c595870b002f30645254013801600746cb80030026269c004800b003a365c00980230aea17340e18bf714ce03b40058bc7035a2e2c0ce8357002e06f417d402398321c2c55840138386002c00e8009000604d46f18da9002621241c089ba8027002c00e80350012000c20a86cb137202844d84011803a0e02007c0031339002e028800b064e23c2005c03d0012323c004861f11d50026063800b1512031c5468095018e0024096800f017605044ff400f801e06bc527400f949e297c0d98a39151d002e0638003135a031c00989ff012a031c00580130022008c013836300522f1c664800f1b5900a60478125005e00d42b58b9d0b9e2f62013c01d073a2bac50f80ed005e0d8c3158ac106ae048c1b04023812a00d400983a30016031c4358023004e212c03a80ed021e16340e3803f013d009e435886f00ea0d8c0918a5e804701cc50f8363153a100c56081af0639004600980c7147e023c00881230bea296a008c095018e002c5748035199215ac5ce80111781004e04a80c7003a00d42bf8d7b0023069455c400b812a031c00e80350006002c008857f13da2fdc0304011818e00445fb860300b9004600180651bc627a2005c003001601545fb8998801700c4004c9ad00070024001804d0385000e0048013005200446678567165618b40058009002600a40018011199e15ac03980c70b9e030c62084028023031c011802709b9000e0148011018e2a3c0048039018e00a403981b3063a000c02386b70805011e004802903660c740638013004d000e004802903660c7400980c7004e00e4004802901d6159c5958631028606cc18e81bf038215b459c811f18be00a400480eb0ad62e740d980c7002221ac00580350046069437a804f01ae011c16d80030b85011e075856d167215bc5d881828073031c01480110652002458e8c9b064e2c02014c0c7149e00a40048ccf0ace15b459c856b173a047c6ac813b0ae215a419480c70016008c5258655073a050c4f88039008e29040a38a4d08b60c9c0608a44808f147c595884f10a618b46ac813b006a35cc09382e901aa013c11b8641069a293422d86868073294422283d50a122904093825d0a2a)) (q (ReplayFast.packedGroup 3 0x9240044007800a003c00182490a3e001c004c3fb0099001e011851f03720032002c0070046147c00a8003003a003c0028010800f008c28f8018800b093425f804d08de088c28c4003800a00040078023003a000c28f8053004e011c009803d0a290016011851f002a000c008815b1319000e00181550002000c01a80230096147c0a88039004e00542cf4003807a147c00e80af003a008c28f80150002008c01e80050962056c00f80410122002400b817d00a6009c14f82930006011c06d80070209007e05b803e8033005400240178a3e118434b86a50a461a9a009c0250bee163a006c015086d002e08f802e800b) (q (ReplayFast.packedGroup 2 0xc268800f004206cc0208bc70ada2ce40058bd2800b00040118005003a000c268806b006e01bc08f8d6d199d001628f801d0046010400a809080070004004851f003a008c003803f000a056c0078003049200cc026822b043e063c0ca8193007a21cc00b8027008e025c1fc80288013147c002800f0006) (ReplayFast.packedGroup 1 0x4600f40008003009200bc667856b0b9e310402140038006007400d800f000a33ac022400580a200b2001c0010046012400e8023000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19920 : (runProg 6 (evenMask 217) (s19920,get4 s19920 0) p19920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h52 h56 h72 h80 h82 h85 h88 h103 h108 h112
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s19920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5977 u21 21) u85 85),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1350 82),(R Z7333 u88 88),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u52 Z2600 52),Z3764⟩,⟨⟨(R u72 Z386 72),(R Z6473 u88 88),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1514,(R (R Z7610 u21 21) u85 85),Z1514,Z1514⟩,(R u121 Z2943 121),(R Z5134 u56 56)⟩,⟨⟨(R Z643 u5 5),(R Z6820 u88 88),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1761 u97 97) u102 102),Z7789,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,Z3209,(R Z5433 u36 36)⟩,⟨⟨(R u82 Z931 82),Z7147,(R u82 Z931 82),(R u82 Z931 82)⟩,(R u108 Z2197 108),Z3433,(R Z5659 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6169,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1385 91),Z7361,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2774 u38 38) u56 56),Z3854⟩,⟨⟨Z471,Z6580,Z471,Z471⟩,⟨Z1539,(R Z7654 u88 88),Z1539,Z1539⟩,(R u121 Z2979 121),(R Z5183 u56 56)⟩,⟨⟨Z690,Z6858,Z690,Z690⟩,(R Z1867 u116 116),Z3265,(R (R Z5469 u36 36) u56 56)⟩,⟨⟨Z989,(R (R Z7217 u21 21) u85 85),Z989,Z989⟩,(R u37 Z2291 37),Z3563,(R Z5736 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6261,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1421 91),(R (R (R Z7567 u21 21) u85 85) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R Z2829 u39 39) u56 56),Z4147⟩,⟨⟨Z510,(R Z6736 u88 88),Z510,Z510⟩,⟨(R u91 Z1580 91),Z7695,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z3106 57),Z5316⟩,⟨⟨Z739,Z7057,Z739,Z739⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3303,(R Z5505 u56 56)⟩,⟨⟨Z1156,Z7239,Z1156,Z1156⟩,Z2382,Z3615,(R Z5774 u36 36)⟩⟩,⟨⟨⟨Z181,(R (R Z6418 u21 21) u85 85),Z181,Z181⟩,⟨(R Z1495 u85 85),(R (R Z7587 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2909 u88 88),(R Z5052 u56 56)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z6767 u88 88),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1632 u16 16),Z7754,(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z3186,(R Z5381 u36 36)⟩,⟨⟨Z830,(R Z7112 u88 88),Z830,Z830⟩,Z2136,Z3352,Z5578⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7269,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2529 121),Z3663,(R (R Z5848 u56 56) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5993,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1365 27),(R Z7341 u88 88),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2645 u116 116),Z3810⟩,⟨⟨Z406,Z6500,Z406,Z406⟩,⟨Z1519,(R (R Z7621 u21 21) u85 85),Z1519,Z1519⟩,(R u57 Z2949 57),(R (R Z5153 u36 36) u56 56)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6829,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R (R Z1786 u36 36) u39 39),Z7805,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z3219,Z5441⟩,⟨⟨(R u82 Z935 82),Z7161,(R u82 Z935 82),(R u82 Z935 82)⟩,Z2222,Z3441,(R (R Z5689 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6189,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1390 91),Z7368,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2790,Z3864⟩,⟨⟨Z478,Z6608,Z478,Z478⟩,⟨Z1546,(R Z7661 u88 88),Z1546,Z1546⟩,(R u57 (R u27 Z3003 27) 57),Z5190⟩,⟨⟨(R u80 Z701 80),Z6871,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u103 (R u101 Z1986 101) 103),Z3271,(R Z5484 u56 56)⟩,⟨⟨(R u82 Z1029 82),(R (R Z7222 u21 21) u85 85),(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2342,Z3574,(R Z5748 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6273,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1425 91),(R (R (R Z7572 u21 21) u85 85) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u103 Z2838 103),(R Z4917 u56 56)⟩,⟨⟨(R u27 Z531 27),Z6745,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1590 91),Z7721,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z3132 121),(R Z5333 u112 112)⟩,⟨⟨(R u80 Z751 80),Z7065,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u103 (R u72 Z2044 72) 103),(R Z3314 u112 112),(R Z5535 u112 112)⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z7251,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2398,Z3620,(R (R Z5779 u36 36) u56 56)⟩⟩,⟨⟨⟨Z191,(R (R Z6438 u21 21) u85 85),Z191,Z191⟩,⟨Z1500,(R (R Z7592 u21 21) u85 85),Z1500,Z1500⟩,(R u57 Z2918 57),Z5072⟩,⟨⟨(R u80 Z602 80),Z6776,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u80 Z1648 80),Z7761,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z3193,(R Z5402 u112 112)⟩,⟨⟨(R u82 Z910 82),Z7128,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u108 Z2147 108),Z3373,Z5596⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7281,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u52 Z2553 52),Z3690,(R Z5852 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6118 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1377 27),Z7350,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 Z2662 52),Z3818⟩,⟨⟨(R u65 Z441 65),Z6536,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1527,(R (R Z7631 u21 21) u85 85),Z1527,Z1527⟩,(R u57 Z2955 57),(R Z5165 u112 112)⟩,⟨⟨(R u6 Z676 6),Z6842,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R Z1815 u97 97),Z7810,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z3240,(R Z5454 u36 36)⟩,⟨⟨(R u91 Z967 91),Z7179,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2263 108),Z3483,(R (R Z5713 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6222,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1396 27),Z7374,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2800 u102 102) u117 117),Z3874⟩,⟨⟨Z495,Z6621,Z495,Z495⟩,⟨Z1551,(R Z7673 u88 88),Z1551,Z1551⟩,(R u121 (R u91 Z3029 91) 121),(R Z5215 u112 112)⟩,⟨⟨(R u80 Z709 80),Z7043,(R u80 Z709 80),(R u80 Z709 80)⟩,(R u103 (R u101 Z1996 101) 103),Z3280,(R (R Z5490 u56 56) u112 112)⟩,⟨⟨Z1110,(R Z7228 u88 88),Z1110,Z1110⟩,(R Z2353 u38 38),Z3589,Z5752⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R Z6402 u21 21) u85 85) u88 88),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1446,(R (R (R Z7577 u21 21) u85 85) u88 88),Z1446,Z1446⟩,(R u103 Z2852 103),(R Z4969 u36 36)⟩,⟨⟨(R u91 Z558 91),Z6754,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1598 91),Z7738,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3158,(R Z5366 u112 112)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z7098 u21 21) u85 85),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u121 Z2100 121),Z3319,(R Z5546 u36 36)⟩,⟨⟨Z1202,Z7257,Z1202,Z1202⟩,(R (R Z2431 u109 109) u112 112),Z3637,(R (R Z5784 u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R Z6446 u21 21) u85 85),(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1505,(R (R Z7599 u21 21) u85 85),Z1505,Z1505⟩,(R u121 Z2932 121),(R Z5098 u56 56)⟩,⟨⟨(R u108 Z606 108),(R (R Z6809 u21 21) u85 85),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7773,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z3199,Z5415⟩,⟨⟨(R u82 Z920 82),Z7134,(R u82 Z920 82),(R u82 Z920 82)⟩,(R u108 Z2156 108),Z3380,(R (R Z5613 u36 36) u56 56)⟩,⟨⟨Z1307,(R (R (R Z7320 u21 21) u85 85) u88 88),Z1307,Z1307⟩,(R u82 Z2577 82),Z3696,(R Z5865 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z6139,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z1381 91),Z7356,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u37 Z2714 37),Z3830⟩,⟨⟨Z455,Z6569,Z455,Z455⟩,⟨Z1533,(R Z7647 u88 88),Z1533,Z1533⟩,(R u121 Z2975 121),(R Z5175 u112 112)⟩,⟨⟨(R u6 Z680 6),Z6850,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u108 Z1853 108),Z7835,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3260,Z5461⟩,⟨⟨(R u91 Z979 91),Z7186,(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R u108 Z2274 108) u112 112),Z3546,(R Z5732 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6249,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1400 27),Z7385,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R Z2804 u102 102) u117 117),Z3883⟩,⟨⟨Z506,Z6702,Z506,Z506⟩,⟨(R u27 Z1559 27),(R Z7680 u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z3052,(R Z5231 u56 56)⟩,⟨⟨(R Z722 u70 70),Z7050,(R Z722 u70 70),(R Z722 u70 70)⟩,(R u103 (R u101 Z2000 101) 103),Z3291,Z5494⟩,⟨⟨(R u82 Z1139 82),(R Z7233 u88 88),(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R (R (R Z2377 u102 102) u109 109) u112 112),Z3602,(R (R (R Z5770 u36 36) u56 56) u112 112)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z6410 u21 21) u85 85),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1470,(R (R Z7582 u21 21) u85 85),Z1470,Z1470⟩,Z2893,(R (R Z5014 u36 36) u112 112)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z6759,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1628,Z7743,Z1628,Z1628⟩,Z3174,(R Z5376 u36 36)⟩,⟨⟨(R u80 Z815 80),(R (R Z7104 u21 21) u85 85),(R u80 Z815 80),(R u80 Z815 80)⟩,Z2122,Z3337,(R Z5569 u112 112)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z7263,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2449,Z3644,(R (R Z5819 u56 56) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z6459 u88 88),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1510,(R (R Z7604 u21 21) u85 85),Z1510,Z1510⟩,(R u121 Z2939 121),(R Z5120 u112 112)⟩,⟨⟨(R u108 Z611 108),(R (R Z6815 u21 21) u85 85),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7784,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3204,Z5426⟩,⟨⟨(R u82 Z925 82),Z7142,(R u82 Z925 82),(R u82 Z925 82)⟩,Z2161,Z3388,(R Z5636 u112 112)⟩,⟨⟨(R Z1331 u18 18),(R (R Z7324 u21 21) u85 85),(R Z1331 u18 18),(R Z1331 u18 18)⟩,(R u82 Z2587 82),Z3749,Z5958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5978 u21 21) u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1352,(R Z7335 u88 88),Z1352,Z1352⟩,(R Z2641 u116 116),Z3799⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z6482 u88 88),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1515,(R (R Z7611 u21 21) u85 85),Z1515,Z1515⟩,(R u121 Z2945 121),(R Z5138 u36 36)⟩,⟨⟨Z647,(R Z6821 u88 88),Z647,Z647⟩,⟨(R Z1762 u97 97),Z7790,(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z3210,Z5434⟩,⟨⟨(R u82 Z932 82),Z7149,(R u82 Z932 82),(R u82 Z932 82)⟩,(R u108 Z2198 108),Z3434,Z5661⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z6181 u21 21) u85 85),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z1387 91),Z7362,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2776 u38 38) u56 56),Z3859⟩,⟨⟨Z472,Z6584,Z472,Z472⟩,⟨Z1541,(R Z7655 u88 88),Z1541,Z1541⟩,(R u121 Z2980 121),(R Z5187 u56 56)⟩,⟨⟨(R u6 Z691 6),Z6860,(R u6 Z691 6),(R u6 Z691 6)⟩,(R u37 Z1885 37),Z3267,(R Z5472 u36 36)⟩,⟨⟨(R u52 Z1007 52),(R (R Z7218 u21 21) u85 85),(R u52 Z1007 52),(R u52 Z1007 52)⟩,Z2329,Z3564,(R Z5737 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6262,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1422 91),(R (R (R Z7568 u21 21) u85 85) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2830 u39 39) u56 56),(R Z4539 u56 56)⟩,⟨⟨Z511,Z6738,Z511,Z511⟩,⟨(R u91 Z1584 91),Z7699,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z3112 57),(R Z5320 u112 112)⟩,⟨⟨Z742,Z7058,Z742,Z742⟩,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R Z3311 u112 112),Z5506⟩,⟨⟨Z1157,Z7242,Z1157,Z1157⟩,Z2388,Z3616,(R (R Z5775 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z6419 u21 21) u85 85),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1496,(R (R Z7588 u21 21) u85 85),Z1496,Z1496⟩,(R (R Z2910 u88 88) u116 116),Z5065⟩,⟨⟨(R u80 Z592 80),Z6768,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u80 Z1635 80),Z7756,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z3187,(R (R Z5399 u56 56) u112 112)⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R Z7115 u88 88),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,Z2137,Z3353,Z5587⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7270,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2537 u97 97) u117 117),Z3666,(R (R Z5849 u56 56) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z1367 27),Z7343,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u52 Z2649 52),Z3811⟩,⟨⟨(R u1 Z411 1),Z6509,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1521,(R (R Z7624 u21 21) u85 85),Z1521,Z1521⟩,(R u57 Z2950 57),(R Z5155 u36 36)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z6833,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R (R Z1787 u36 36) u39 39),Z7806,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z3231,Z5443⟩,⟨⟨(R u27 Z941 27),(R (R Z7175 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u108 Z2251 108),Z3443,(R Z5691 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z6200,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z1391 91),Z7369,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2792,Z3866⟩,⟨⟨Z481,Z6609,Z481,Z481⟩,⟨Z1547,(R Z7662 u88 88),Z1547,Z1547⟩,(R u57 (R u27 Z3012 27) 57),Z5191⟩,⟨⟨Z703,Z6872,Z703,Z703⟩,(R u103 (R u101 Z1987 101) 103),Z3274,Z5487⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R (R Z7224 u21 21) u85 85),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,Z2348,Z3575,(R Z5749 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6287,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z7573 u21 21) u85 85) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2839,(R Z4948 u56 56)⟩,⟨⟨(R u27 Z532 27),Z6748,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1591 91),Z7733,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z3138 121),Z5335⟩,⟨⟨(R u80 Z752 80),(R (R (R Z7095 u21 21) u85 85) u88 88),(R u80 Z752 80),(R u80 Z752 80)⟩,(R u103 (R u72 Z2047 72) 103),(R Z3315 u112 112),(R Z5538 u56 56)⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z7252,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2401,Z3632,(R Z5780 u36 36)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R Z6441 u21 21) u85 85),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1501,(R (R Z7594 u21 21) u85 85),Z1501,Z1501⟩,(R u57 Z2925 57),(R Z5078 u36 36)⟩,⟨⟨(R u80 Z603 80),(R (R (R Z6806 u21 21) u85 85) u88 88),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u80 Z1651 80),Z7766,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z3195,(R Z5404 u56 56)⟩,⟨⟨(R u82 Z911 82),Z7129,(R u82 Z911 82),(R u82 Z911 82)⟩,Z2150,Z3375,(R Z5601 u112 112)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7282,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u52 Z2555 52),Z3691,(R Z5853 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6130,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1378 91),Z7351,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R u52 (R Z2672 u36 36) 52) u56 56),Z3820⟩,⟨⟨(R u65 Z443 65),Z6549,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1528,(R Z7643 u88 88),Z1528,Z1528⟩,(R u57 Z2956 57),(R Z5168 u56 56)⟩,⟨⟨Z677,Z6843,Z677,Z677⟩,⟨(R u108 Z1846 108),Z7815,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3246,(R Z5457 u112 112)⟩,⟨⟨(R u91 Z970 91),Z7180,(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R u108 Z2270 108) u112 112),Z3527,(R Z5714 u36 36)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z6229,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u27 Z1397 27),Z7375,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2801 u117 117),Z3875⟩,⟨⟨Z497,Z6623,Z497,Z497⟩,⟨Z1552,(R Z7675 u88 88),Z1552,Z1552⟩,(R u121 (R u91 Z3038 91) 121),(R Z5218 u56 56)⟩,⟨⟨(R u80 Z710 80),Z7044,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u103 (R u101 Z1997 101) 103),Z3283,(R Z5491 u112 112)⟩,⟨⟨(R u6 Z1111 6),(R Z7229 u88 88),(R u6 Z1111 6),(R u6 Z1111 6)⟩,(R Z2354 u38 38),Z3591,(R (R Z5757 u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z6403 u21 21) u85 85) u88 88),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1447,(R (R Z7578 u21 21) u85 85),Z1447,Z1447⟩,(R Z2854 u117 117),(R Z4975 u56 56)⟩,⟨⟨Z560,Z6755,Z560,Z560⟩,⟨Z1606,Z7739,Z1606,Z1606⟩,Z3160,(R Z5369 u56 56)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z7099 u21 21) u85 85),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,(R u121 Z2106 121),Z3321,(R Z5548 u36 36)⟩,⟨⟨Z1203,Z7259,Z1203,Z1203⟩,Z2437,Z3639,(R (R Z5785 u36 36) u56 56)⟩⟩,⟨⟨⟨Z300,(R Z6449 u88 88),Z300,Z300⟩,⟨Z1506,(R (R Z7600 u21 21) u85 85),Z1506,Z1506⟩,(R u121 Z2933 121),(R Z5105 u36 36)⟩,⟨⟨(R u108 Z607 108),(R (R Z6810 u21 21) u85 85),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1712,Z7774,Z1712,Z1712⟩,Z3200,Z5416⟩,⟨⟨(R u82 Z921 82),Z7135,(R u82 Z921 82),(R u82 Z921 82)⟩,(R u108 Z2157 108),Z3382,(R Z5615 u36 36)⟩,⟨⟨(R Z1328 u18 18),(R (R Z7321 u21 21) u85 85),(R Z1328 u18 18),(R Z1328 u18 18)⟩,Z2584,Z3718,(R Z5869 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6158,Z35,Z35⟩,⟨(R u91 Z1382 91),Z7357,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2722 u21 21),Z3833⟩,⟨⟨Z459,Z6570,Z459,Z459⟩,⟨Z1535,(R Z7649 u88 88),Z1535,Z1535⟩,(R u121 Z2976 121),(R Z5176 u112 112)⟩,⟨⟨Z681,Z6851,Z681,Z681⟩,⟨(R u108 Z1855 108),Z7840,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3262,Z5462⟩,⟨⟨(R u91 Z980 91),Z7187,(R u91 Z980 91),(R u91 Z980 91)⟩,(R (R u108 Z2275 108) u112 112),Z3548,(R Z5733 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6250,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1401 27),Z7386,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2806,Z3890⟩,⟨⟨Z507,Z6704,Z507,Z507⟩,⟨(R u27 Z1560 27),Z7688,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z3075 u44 44),(R Z5261 u112 112)⟩,⟨⟨Z724,Z7051,Z724,Z724⟩,(R u103 Z2009 103),Z3294,Z5496⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z7235 u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,(R (R Z2378 u109 109) u112 112),Z3603,(R (R Z5771 u36 36) u112 112)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z6413 u21 21) u85 85),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1476,(R (R Z7583 u21 21) u85 85),Z1476,Z1476⟩,Z2899,(R (R Z5017 u36 36) u56 56)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z6761,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1629 u16 16),Z7745,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z3178,(R Z5377 u36 36)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z7105 u21 21) u85 85),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,Z2126,Z3339,(R Z5570 u112 112)⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z7264,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R (R Z2458 u16 16) u44 44),Z3645,(R (R Z5839 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z6460 u88 88),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1511,(R (R Z7606 u21 21) u85 85),Z1511,Z1511⟩,(R u121 Z2940 121),(R Z5123 u56 56)⟩,⟨⟨Z621,(R (R Z6816 u21 21) u85 85),Z621,Z621⟩,⟨(R Z1737 u38 38),Z7785,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3205,(R Z5427 u56 56)⟩,⟨⟨(R u82 Z927 82),Z7143,(R u82 Z927 82),(R u82 Z927 82)⟩,Z2168,Z3390,(R Z5647 u56 56)⟩,⟨⟨(R u82 Z1344 82),(R (R Z7326 u21 21) u85 85),(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R Z2588 u116 116),Z3750,Z5961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5980 u21 21) u85 85),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1356,(R Z7337 u88 88),Z1356,Z1356⟩,(R Z2642 u116 116),Z3805⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z6486 u88 88),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1516,(R (R Z7618 u21 21) u85 85),Z1516,Z1516⟩,(R u57 Z2947 57),(R Z5141 u112 112)⟩,⟨⟨(R Z665 u69 69),(R Z6823 u88 88),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7795,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,Z3211,(R Z5436 u112 112)⟩,⟨⟨(R u82 Z933 82),Z7150,(R u82 Z933 82),(R u82 Z933 82)⟩,(R u108 Z2200 108),Z3437,(R Z5670 u36 36)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z6182 u21 21) u85 85),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z1388 91),Z7364,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2777 u38 38) u56 56),Z3861⟩,⟨⟨Z474,Z6590,Z474,Z474⟩,⟨Z1542,(R Z7657 u88 88),Z1542,Z1542⟩,(R u121 Z2981 121),(R Z5188 u56 56)⟩,⟨⟨(R u80 Z698 80),Z6861,(R u80 Z698 80),(R u80 Z698 80)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3268,Z5479⟩,⟨⟨(R u52 Z1008 52),(R (R Z7219 u21 21) u85 85),(R u52 Z1008 52),(R u52 Z1008 52)⟩,Z2336,Z3569,(R Z5739 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6264,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1423 91),(R (R (R Z7569 u21 21) u85 85) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R Z2831 u39 39) u56 56),(R (R Z4659 u56 56) u112 112)⟩,⟨⟨(R u27 Z518 27),Z6742,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1585 91),Z7703,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z3117 57),Z5321⟩,⟨⟨(R Z745 u16 16),Z7059,(R Z745 u16 16),(R Z745 u16 16)⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3312,Z5507⟩,⟨⟨Z1158,Z7248,Z1158,Z1158⟩,Z2389,Z3618,(R Z5776 u36 36)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z6425 u21 21) u85 85),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1498 u85 85),(R (R Z7589 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R (R Z2911 u88 88) u116 116),(R Z5066 u112 112)⟩,⟨⟨Z593,Z6769,Z593,Z593⟩,⟨(R u80 Z1642 80),Z7757,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z3188,(R Z5400 u112 112)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z7118,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u108 Z2144 108),Z3359,(R Z5588 u36 36)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z7271,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2541,Z3670,(R Z5850 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6022,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1369 27),Z7344,(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u52 Z2651 52),Z3816⟩,⟨⟨(R u65 Z434 65),Z6533,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1522,(R (R Z7625 u21 21) u85 85),Z1522,Z1522⟩,(R u57 Z2952 57),(R Z5156 u36 36)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z6839,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R (R Z1788 u36 36) u39 39),Z7807,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z3234,(R Z5444 u36 36)⟩,⟨⟨(R u27 Z954 27),Z7177,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u108 Z2252 108),Z3460,(R Z5702 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6201,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1393 91),Z7371,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2794,Z3868⟩,⟨⟨Z484,Z6612,Z484,Z484⟩,⟨Z1548,(R Z7664 u88 88),Z1548,Z1548⟩,(R u57 (R u27 Z3014 27) 57),Z5192⟩,⟨⟨Z704,(R (R Z7040 u21 21) u85 85),Z704,Z704⟩,(R u103 (R u101 Z1988 101) 103),Z3276,(R Z5488 u112 112)⟩,⟨⟨Z1095,(R (R Z7225 u21 21) u85 85),Z1095,Z1095⟩,(R Z2350 u38 38),Z3577,Z5750⟩⟩,⟨⟨⟨Z141,Z6289,Z141,Z141⟩,⟨(R u91 Z1429 91),(R (R (R Z7575 u21 21) u85 85) u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u103 Z2840 103),(R Z4962 u56 56)⟩,⟨⟨(R u91 Z554 91),(R (R Z6751 u21 21) u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1592 91),Z7735,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z3144 121),Z5337⟩,⟨⟨(R u80 Z753 80),(R (R Z7096 u21 21) u85 85),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u72 Z2056 72),(R Z3316 u112 112),(R (R Z5544 u36 36) u112 112)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z7254,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,(R Z2403 u39 39),Z3633,(R Z5782 u36 36)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R Z6442 u21 21) u85 85),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1502,(R (R Z7595 u21 21) u85 85),Z1502,Z1502⟩,(R u57 Z2929 57),(R Z5084 u56 56)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R (R Z6807 u21 21) u85 85),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R Z1654 u88 88),Z7770,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z3197,(R Z5408 u56 56)⟩,⟨⟨(R u82 Z913 82),Z7131,(R u82 Z913 82),(R u82 Z913 82)⟩,(R u108 Z2154 108),Z3376,(R Z5604 u56 56)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7285,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2573,Z3692,(R Z5857 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6134,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1379 91),Z7353,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u37 Z2703 37),Z3823⟩,⟨⟨(R u65 Z447 65),Z6560,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1530,(R Z7644 u88 88),Z1530,Z1530⟩,(R u121 Z2973 121),Z5171⟩,⟨⟨Z678,Z6845,Z678,Z678⟩,⟨Z1848,Z7817,Z1848,Z1848⟩,Z3258,Z5459⟩,⟨⟨(R u91 Z971 91),Z7182,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R u108 Z2271 108) u112 112),Z3540,(R Z5716 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6241 u21 21) u85 85),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1398 27),Z7376,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2802 u102 102) u117 117),Z3879⟩,⟨⟨Z501,Z6626,Z501,Z501⟩,⟨(R u27 Z1554 27),(R Z7676 u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 (R u91 Z3040 91) 121),Z5220⟩,⟨⟨(R u80 Z713 80),Z7045,(R u80 Z713 80),(R u80 Z713 80)⟩,(R u103 (R u101 Z1998 101) 103),(R Z3288 u56 56),(R Z5492 u112 112)⟩,⟨⟨(R u6 Z1115 6),(R Z7230 u88 88),(R u6 Z1115 6),(R u6 Z1115 6)⟩,Z2374,Z3593,(R Z5760 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z6405 u21 21) u85 85),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1457,(R (R Z7579 u21 21) u85 85),Z1457,Z1457⟩,Z2887,(R Z4981 u36 36)⟩,⟨⟨Z565,Z6756,Z565,Z565⟩,⟨Z1617,Z7740,Z1617,Z1617⟩,Z3172,Z5370⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z7101 u21 21) u85 85),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R (R Z2112 u97 97) u109 109),Z3322,(R Z5550 u36 36)⟩,⟨⟨Z1206,Z7260,Z1206,Z1206⟩,Z2438,Z3641,(R Z5787 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z6454 u88 88),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1507,(R (R Z7602 u21 21) u85 85),Z1507,Z1507⟩,(R u121 Z2934 121),(R Z5111 u56 56)⟩,⟨⟨(R u80 Z608 80),(R (R Z6812 u21 21) u85 85),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7775,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z3201,Z5417⟩,⟨⟨(R u82 Z922 82),Z7137,(R u82 Z922 82),(R u82 Z922 82)⟩,(R u108 Z2158 108),Z3384,(R Z5616 u36 36)⟩,⟨⟨(R Z1329 u18 18),(R (R Z7322 u21 21) u85 85),(R Z1329 u18 18),(R Z1329 u18 18)⟩,(R u82 Z2585 82),Z3743,(R Z5870 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z6162,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z1383 91),Z7359,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2753,Z3835⟩,⟨⟨Z460,Z6571,Z460,Z460⟩,⟨Z1536,(R Z7650 u88 88),Z1536,Z1536⟩,(R u121 Z2977 121),(R Z5177 u112 112)⟩,⟨⟨(R u6 Z688 6),Z6853,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1857,Z7846,Z1857,Z1857⟩,Z3263,Z5463⟩,⟨⟨(R u91 Z982 91),(R (R (R Z7215 u21 21) u85 85) u88 88),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u37 Z2278 37),Z3550,(R (R Z5734 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6252,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1402 27),Z7387,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2821,Z3891⟩,⟨⟨Z508,Z6731,Z508,Z508⟩,⟨(R u27 Z1565 27),Z7691,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u108 Z3097 108),(R Z5276 u36 36)⟩,⟨⟨Z735,(R (R Z7055 u21 21) u85 85),Z735,Z735⟩,Z2011,Z3297,(R Z5503 u56 56)⟩,⟨⟨Z1148,(R Z7236 u88 88),Z1148,Z1148⟩,(R (R (R Z2379 u102 102) u109 109) u112 112),Z3613,(R (R Z5772 u36 36) u112 112)⟩⟩,⟨⟨⟨Z175,(R (R Z6414 u21 21) u85 85),Z175,Z175⟩,⟨Z1483,(R (R Z7585 u21 21) u85 85),Z1483,Z1483⟩,(R (R Z2907 u88 88) u116 116),(R Z5020 u36 36)⟩,⟨⟨(R Z589 u44 44),Z6762,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1630 u16 16),Z7746,(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z3179,(R (R Z5378 u36 36) u56 56)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z7108 u88 88),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,Z2134,Z3341,(R Z5571 u112 112)⟩,⟨⟨(R (R Z1226 u8 8) u56 56),Z7266,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R (R Z2460 u16 16) u44 44),Z3651,(R (R Z5843 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u103 (R u72 Z335 72) 103),(R Z6461 u88 88),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1512,(R (R Z7607 u21 21) u85 85),Z1512,Z1512⟩,(R u121 Z2941 121),(R Z5128 u36 36)⟩,⟨⟨(R Z639 u5 5),(R (R Z6817 u21 21) u85 85),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R Z1759 u97 97) u102 102),Z7786,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,Z3207,Z5431⟩,⟨⟨(R u82 Z929 82),Z7144,(R u82 Z929 82),(R u82 Z929 82)⟩,Z2170,Z3415,(R Z5648 u56 56)⟩,⟨⟨Z1345,(R (R Z7329 u21 21) u85 85),Z1345,Z1345⟩,Z2594,Z3756,Z5962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5990,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1363 27),(R Z7340 u88 88),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2644 u116 116),Z3809⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z6497,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨Z1518,(R (R Z7620 u21 21) u85 85),Z1518,Z1518⟩,(R u57 Z2948 57),(R Z5144 u56 56)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6826 u88 88),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1765,Z7803,Z1765,Z1765⟩,Z3214,(R Z5439 u56 56)⟩,⟨⟨(R u82 Z934 82),Z7160,(R u82 Z934 82),(R u82 Z934 82)⟩,(R u108 Z2205 108),Z3439,(R Z5671 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6185 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1389 91),Z7367,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2779 u38 38) u56 56),Z3863⟩,⟨⟨Z475,Z6605,Z475,Z475⟩,⟨Z1545,(R Z7658 u88 88),Z1545,Z1545⟩,(R u121 Z2982 121),(R Z5189 u56 56)⟩,⟨⟨(R u80 Z700 80),Z6862,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u103 (R u101 Z1985 101) 103),Z3270,(R Z5481 u112 112)⟩,⟨⟨(R u82 Z1018 82),(R (R Z7221 u21 21) u85 85),(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z2341,Z3572,(R Z5747 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6269,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1424 91),(R (R (R Z7570 u21 21) u85 85) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2837,(R Z4911 u36 36)⟩,⟨⟨(R u27 Z522 27),Z6743,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1586 91),Z7720,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z3123 57),(R Z5323 u56 56)⟩,⟨⟨(R Z749 u16 16),Z7060,(R Z749 u16 16),(R Z749 u16 16)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z3313 u112 112),Z5508⟩,⟨⟨(R Z1170 u21 21),Z7249,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2392,Z3619,(R Z5778 u36 36)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z6429 u21 21) u85 85),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1499 u85 85),(R (R Z7591 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u57 Z2915 57),(R Z5069 u56 56)⟩,⟨⟨(R u80 Z596 80),Z6773,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u80 Z1644 80),Z7760,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z3192,(R Z5401 u112 112)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z7119,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u108 Z2145 108),Z3372,(R Z5591 u112 112)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z7278,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u52 Z2544 52),Z3689,(R Z5851 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6117 u21 21) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1372 27),Z7347,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u52 Z2656 52),Z3817⟩,⟨⟨(R u65 Z437 65),Z6534,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1525,(R (R Z7630 u21 21) u85 85),Z1525,Z1525⟩,(R u57 Z2953 57),(R Z5161 u56 56)⟩,⟨⟨Z671,Z6840,Z671,Z671⟩,⟨(R u103 Z1808 103),Z7809,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z3239,Z5452⟩,⟨⟨(R u91 Z964 91),Z7178,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u108 Z2257 108),Z3462,(R (R Z5710 u36 36) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6209,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1394,Z7372,Z1394,Z1394⟩,Z2797,Z3873⟩,⟨⟨Z491,Z6618,Z491,Z491⟩,⟨Z1550,(R Z7665 u88 88),Z1550,Z1550⟩,(R u57 (R u27 Z3015 27) 57),Z5214⟩,⟨⟨Z707,(R Z7041 u88 88),Z707,Z707⟩,(R u103 (R u101 Z1995 101) 103),Z3277,(R Z5489 u112 112)⟩,⟨⟨(R u6 Z1109 6),(R (R Z7226 u21 21) u85 85),(R u6 Z1109 6),(R u6 Z1109 6)⟩,(R Z2351 u38 38),Z3586,Z5751⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z6401 u21 21) u85 85) u88 88),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1430 91),(R (R (R Z7576 u21 21) u85 85) u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u103 Z2849 103),Z4964⟩,⟨⟨(R u91 Z557 91),Z6753,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1596 91),Z7736,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z3155 u109 109) u117 117),Z5339⟩,⟨⟨(R u80 Z754 80),(R (R Z7097 u21 21) u85 85),(R u80 Z754 80),(R u80 Z754 80)⟩,(R u121 Z2093 121),Z3317,(R Z5545 u36 36)⟩,⟨⟨(R Z1199 u88 88),Z7255,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z2406 u39 39),Z3635,(R (R Z5783 u36 36) u56 56)⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R Z6443 u21 21) u85 85),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1504,(R (R Z7597 u21 21) u85 85),Z1504,Z1504⟩,(R u121 Z2931 121),(R Z5092 u36 36)⟩,⟨⟨Z605,(R (R Z6808 u21 21) u85 85),Z605,Z605⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7771,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z3198,(R Z5412 u56 56)⟩,⟨⟨(R u82 Z918 82),Z7132,(R u82 Z918 82),(R u82 Z918 82)⟩,(R u108 Z2155 108),Z3378,Z5606⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7291,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u82 Z2574 82),Z3694,(R Z5863 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6137,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1380 91),Z7354,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u37 Z2712 37),Z3824⟩,⟨⟨(R u65 Z450 65),Z6562,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1531,(R Z7646 u88 88),Z1531,Z1531⟩,(R u121 Z2974 121),(R (R Z5174 u56 56) u112 112)⟩,⟨⟨(R u6 Z679 6),Z6847,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u108 Z1849 108),Z7834,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3259,(R Z5460 u56 56)⟩,⟨⟨(R u91 Z977 91),Z7183,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R u108 Z2272 108) u112 112),Z3545,(R Z5718 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6245 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1399 27),Z7383,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2803 u102 102) u117 117),Z3881⟩,⟨⟨Z504,Z6662,Z504,Z504⟩,⟨(R u27 Z1558 27),(R Z7679 u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 (R u91 Z3041 91) 121),Z5221⟩,⟨⟨Z716,Z7047,Z716,Z716⟩,(R u103 (R u101 Z1999 101) 103),(R Z3290 u56 56),(R Z5493 u112 112)⟩,⟨⟨(R (R Z1117 u18 18) u21 21),(R Z7232 u88 88),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,(R (R (R Z2376 u102 102) u109 109) u112 112),Z3596,(R Z5767 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z6406 u21 21) u85 85),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1469 u21 21),(R (R Z7580 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2888,(R Z5005 u112 112)⟩,⟨⟨Z579,Z6758,Z579,Z579⟩,⟨Z1621,Z7742,Z1621,Z1621⟩,Z3173,Z5372⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z7102 u21 21) u85 85),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,Z2117,Z3326,(R (R Z5568 u56 56) u112 112)⟩,⟨⟨Z1212,Z7262,Z1212,Z1212⟩,Z2443,Z3642,(R Z5788 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z6458 u88 88),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1509,(R (R Z7603 u21 21) u85 85),Z1509,Z1509⟩,(R u121 Z2938 121),(R Z5117 u36 36)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z6813 u21 21) u85 85),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7782,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z3202,(R Z5421 u36 36)⟩,⟨⟨(R u82 Z924 82),Z7139,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u108 Z2159 108),Z3385,(R (R Z5634 u56 56) u112 112)⟩,⟨⟨Z1330,(R (R Z7323 u21 21) u85 85),Z1330,Z1330⟩,(R u82 Z2586 82),Z3746,(R Z5871 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6166,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1384 91),Z7360,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2758,Z3837⟩,⟨⟨Z466,Z6572,Z466,Z466⟩,⟨Z1537,(R Z7652 u88 88),Z1537,Z1537⟩,(R u121 Z2978 121),(R Z5179 u56 56)⟩,⟨⟨(R u6 Z689 6),Z6857,(R u6 Z689 6),(R u6 Z689 6)⟩,(R u108 Z1859 108),Z3264,(R (R Z5466 u36 36) u112 112)⟩,⟨⟨Z985,(R (R Z7216 u21 21) u85 85),Z985,Z985⟩,(R u37 Z2285 37),Z3551,(R Z5735 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6257,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1420,Z7390,Z1420,Z1420⟩,(R (R Z2827 u39 39) u56 56),(R Z4107 u56 56)⟩,⟨⟨Z509,(R (R Z6735 u21 21) u85 85),Z509,Z509⟩,⟨(R u27 Z1570 27),Z7694,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z3100 u116 116),(R (R Z5294 u56 56) u112 112)⟩,⟨⟨Z738,(R Z7056 u88 88),Z738,Z738⟩,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z3299,(R Z5504 u56 56)⟩,⟨⟨Z1154,Z7238,Z1154,Z1154⟩,(R (R Z2380 u102 102) u109 109),Z3614,(R (R Z5773 u36 36) u112 112)⟩⟩,⟨⟨⟨Z177,(R (R Z6417 u21 21) u85 85),Z177,Z177⟩,⟨(R Z1494 u85 85),(R (R Z7586 u21 21) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R Z2908 u88 88) u116 116),(R (R Z5038 u56 56) u112 112)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z6766 u21 21) u85 85),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1631 u16 16),Z7747,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z3180,(R Z5379 u36 36)⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z7110 u88 88),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,Z2135,Z3351,Z5572⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z7267,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u121 Z2516 121),Z3661,(R (R Z5847 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u80 (R u72 Z384 72) 80),(R Z6469 u88 88),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1513,(R (R Z7609 u21 21) u85 85),Z1513,Z1513⟩,(R u121 Z2942 121),(R Z5131 u112 112)⟩,⟨⟨(R Z640 u5 5),(R Z6819 u88 88),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1760 u97 97) u102 102),Z7788,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,Z3208,Z5432⟩,⟨⟨(R u82 Z930 82),Z7146,(R u82 Z930 82),(R u82 Z930 82)⟩,(R Z2193 u44 44),Z3432,(R Z5656 u112 112)⟩,⟨⟨(R u82 Z1347 82),(R (R Z7330 u21 21) u85 85),(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R u52 Z2597 52),Z3760,Z5965⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19920 ok19920)
