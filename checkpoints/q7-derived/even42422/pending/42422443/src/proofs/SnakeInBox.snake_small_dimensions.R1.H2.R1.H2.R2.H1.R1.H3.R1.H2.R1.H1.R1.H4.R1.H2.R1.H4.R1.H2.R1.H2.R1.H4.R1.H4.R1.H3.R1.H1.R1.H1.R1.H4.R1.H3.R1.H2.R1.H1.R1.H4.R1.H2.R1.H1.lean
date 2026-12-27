import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s45817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 57349) (lf 57349)) (node (lf 7084274890716363292816) (lf 1135030264486920288) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819325087) (lf 720650710592782344) (lf 12819325087) (lf 12819325087)) (node (lf 16711999657) (lf 90169081331720) (lf 16711999657) (lf 16711999657))) (node (node (lf 7379454313395251101828) (lf 3244397) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128655344124076) (lf 1008923973939626070) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646789) (lf 135799082319884) (lf 1646789) (lf 1646789)) (node (lf 140203907735759) (lf 8707745985290935238668) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5704687645) (lf 954870333587488792) (lf 5704687645) (lf 5704687645)) (node (lf 106114751783081) (lf 7084324429206577840156) (lf 106114751783081) (lf 106114751783081)) (node (lf 1745093) (lf 1062947929088426016) (lf 1745093) (lf 1745093)) (node (lf 13872528070710259515448) (lf 792723704705843226) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361549) (lf 954870335063883822) (lf 10537361549) (lf 10537361549)) (node (lf 8120639529) (lf 8412553066105004310580) (lf 8120639529) (lf 8120639529)) (node (lf 8523571231) (lf 1062958375723958342) (lf 8523571231) (lf 8523571231)) (node (lf 3227907) (lf 1071964474460454980) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (node (lf 125905424130181) (lf 1135043458626453624) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575601) (lf 74772159815688) (lf 12953575601) (lf 12953575601)) (node (lf 1117024664285675688) (lf 1062924286098538504) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 6346382606463792283672) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 1062947927880466446) (lf 1925327) (lf 1925327)) (node (lf 974947) (lf 7231817309306648477710) (lf 974947) (lf 974947))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320592) (lf 8264979100320919928860) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711950551) (lf 108862657577011) (lf 16711950551) (lf 16711950551)) (node (lf 17114816747) (lf 8781532969282489057306) (lf 17114816747) (lf 17114816747))) (node (node (lf 4228112399) (lf 1144021519816441908) (lf 4228112399) (lf 4228112399)) (node (lf 12819325083) (lf 9150593972437638709312) (lf 12819325083) (lf 12819325083)) (node (lf 6778806307) (lf 1071986465699643500) (lf 6778806307) (lf 6778806307)) (node (lf 3293453) (lf 882802292578353200) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 15503532199) (lf 131951865495580) (lf 15503532199) (lf 15503532199)) (node (lf 55531042054213) (lf 806229005090111500) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 5903651734897633214476) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908614) (lf 3309953) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61027123585039) (lf 7379472332187444281368) (lf 61027123585039) (lf 61027123585039)) (node (lf 647239) (lf 882803943590625306) (lf 647239) (lf 647239)) (node (lf 9224480056518695862450) (lf 90169483591694) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715631349897) (lf 1116999920575774750) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443154597) (lf 9298185919634883772444) (lf 16443154597) (lf 16443154597)) (node (lf 1117010369560772760) (lf 1112497971423395888) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980549869) (lf 1071946882005975072) (lf 16980549869) (lf 16980549869))) (node (node (lf 35736342749213) (lf 131954483134528) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953493677) (lf 1144046260170244168) (lf 12953493677) (lf 12953493677)) (node (lf 16443613413) (lf 5903597689503081414664) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 1071964470836330564) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355901063) (lf 3211615) (lf 13355901063) (lf 13355901063)) (node (lf 11879653543) (lf 1135002773273673774) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 891811141905858572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855504637150434525356) (lf 720652914783420428) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 792713258540826760) (lf 117660831580246) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16040583343) (lf 1144046256949018648) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 135800693194784) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 8707754993589701623822) (lf 16980549861) (lf 16980549861))) (node (node (lf 102815008776339) (lf 1135014319756378152) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564839) (lf 9371846801737359360040) (lf 1564839) (lf 1564839)) (node (lf 14295867549) (lf 107764152664132) (lf 14295867549) (lf 14295867549)) (node (lf 140204243271870) (lf 891800695740088352) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521357598865) (lf 1035944475614822484) (lf 88521357598865) (lf 88521357598865)) (node (lf 1564735) (lf 9372081032898448162936) (lf 1564735) (lf 1564735)) (node (lf 13208400242012120989734) (lf 8781343808202534502408) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375401)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 8265006124671624741008) (lf 1117018065000661092) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325151) (lf 98417297653768) (lf 17114325151) (lf 17114325151)) (node (lf 16711983305) (lf 8707655911099364409352) (lf 16711983305) (lf 16711983305))) (node (node (lf 106507) (lf 3211631) (lf 106507) (lf 106507)) (node (lf 59926672416781) (lf 1135030261064368224) (lf 59926672416781) (lf 59926672416781)) (node (lf 745551) (lf 1112477078420455438) (lf 745551) (lf 745551)) (node (lf 9372026984762366017710) (lf 8707754992490189996044) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981059645553131524) (lf 131951596429336) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 132503030849681) (lf 6641611578635998052380) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 1071955128343183392) (lf 1761367) (lf 1761367)) (node (lf 2039993) (lf 1062939682348564506) (lf 2039993) (lf 2039993))) (node (node (lf 1319069) (lf 131954482987054) (lf 1319069) (lf 1319069)) (node (lf 12416622745) (lf 9371846808334429126708) (lf 12416622745) (lf 12416622745)) (node (lf 12913288357932333383710) (lf 108863664685126) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 3547567) (lf 1071965573972082758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 8412526040113757855906) (lf 711652313672171544) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953526433) (lf 1062924286098300936) (lf 12953526433) (lf 12953526433)) (node (lf 8255283307) (lf 1062924287440945160) (lf 8255283307) (lf 8255283307))) (node (node (lf 25840603750407) (lf 3539321) (lf 25840603750407) (lf 25840603750407)) (node (lf 130304007577741) (lf 8264843990133075312664) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173398220994) (lf 98415821193230) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2007267) (lf 8781343811501069385742) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 131951864864796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 9297996768450533867548) (lf 434227) (lf 434227)) (node (lf 16711950549) (lf 12013830224) (lf 16711950549) (lf 16711950549)) (node (lf 9372081034554964132026) (lf 8781541976481743814682) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357582479) (lf 1008913531397734458) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325083) (lf 1135039060378615872) (lf 12819325083) (lf 12819325083)) (node (lf 8634112179769926238370) (lf 5239505895649074839560) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244303) (lf 891809491833110576) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 900806796556959774) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 720652914179440652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1639378441399517284) (lf 7305604284502109274124) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 927837191354310790) (lf 107212853870620) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879702695) (lf 7896044216647034552344) (lf 11879702695) (lf 11879702695)) (node (lf 647183) (lf 1112497969947000858) (lf 647183) (lf 647183)) (node (lf 8121131093) (lf 7231916388498450808846) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635278472) (lf 878297596123529256) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 466983) (lf 1144046257217454108) (lf 466983) (lf 466983)) (node (lf 745555) (lf 135801497845808) (lf 745555) (lf 745555)) (node (lf 70927023825007) (lf 792721500716531744) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 35736342732825) (lf 954873085252239432) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980123821) (lf 9150621006130030886998) (lf 16980123821) (lf 16980123821)) (node (lf 16443547813) (lf 7305550239107557474312) (lf 16443547813) (lf 16443547813)) (node (lf 3277083) (lf 1071964472044535876) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653541) (lf 1008908580776837178) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 98415686582284) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 90169349373964) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 16107307075) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 7895918118056491204636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 1112485875721568288) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 1071934784022380558) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983818403986) (lf 900827139401121836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023591) (lf 1080973873275011116) (lf 2023591) (lf 2023591)) (node (lf 1135030266031145116) (lf 1062957276212330564) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70927023808609) (lf 8781713116566119088160) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123705863954577) (lf 1144030866671910996) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523358271) (lf 135802974158899) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 7231844327605877866504) (lf 16040911015) (lf 16040911015)) (lf 3522857)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1117019164512288870) (lf 11208532131) (lf 11208532131)) (node (lf 70922862583841) (lf 1112485874110955528) (lf 70922862583841) (lf 70922862583841)) (node (lf 16712081577) (lf 882780299124572168) (lf 16712081577) (lf 16712081577))) (node (node (lf 1206980094170578948) (lf 3342703) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15906250925) (lf 1117019161089736806) (lf 15906250925) (lf 15906250925)) (node (lf 876635) (lf 1112485874513608718) (lf 876635) (lf 876635)) (node (lf 9372022478413690945710) (lf 1071933684510752780) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677910023) (lf 1144021517937393688) (lf 1677910023) (lf 1677910023)) (node (lf 132503030833297) (lf 1080959578549895196) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134471) (lf 87969521131552) (lf 14430134471) (lf 14430134471)) (node (lf 8389615675) (lf 7305703371390492999706) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214846491) (lf 878307492533633076) (lf 2214846491) (lf 2214846491)) (node (lf 16711688377) (lf 1135039059573309492) (lf 16711688377) (lf 16711688377)) (node (lf 8657838161) (lf 130849266335795) (lf 8657838161) (lf 8657838161)) (node (lf 3211529) (lf 11006902352) (lf 3211529) (lf 3211529)))) (node (node (node (lf 565253) (lf 3342661) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 131951597060120) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1597507) (lf 1071931485487259656) (lf 1597507) (lf 1597507)) (node (lf 15906726115) (lf 738668413609689100) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598986) (lf 3391869) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15906218125) (lf 9297861658262689251352) (lf 15906218125) (lf 15906218125)) (node (lf 1941709) (lf 720660610760835098) (lf 1941709) (lf 1941709)) (node (lf 2023635) (lf 7305631307199385174030) (lf 2023635) (lf 2023635))) (node (node (lf 2214797321) (lf 1144021518205829148) (lf 2214797321) (lf 2214797321)) (node (lf 1482931) (lf 9371846795140289593372) (lf 1482931) (lf 1482931)) (node (lf 16711852185) (lf 130852890460211) (lf 16711852185) (lf 16711852185)) (node (lf 1711438235534573684) (lf 84670985928730) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 7010483411371519295630) (lf 1135014320964337722) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953542813) (lf 9372081002112122585152) (lf 12953542813) (lf 12953542813)) (node (lf 13134604257418382426180) (lf 6493884492663606050824) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178773) (lf 8781713125362212110384) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79187223900077411688054791) (lf 3342673) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1333091880732508168) (lf 1144001176435408926) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8412670172895966150788) (lf 90169349693452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091627) (lf 693631317019148300) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520417992841) (lf 107213927612460) (lf 88520417992841) (lf 88520417992841)) (node (lf 97318524477583) (lf 1080973871932833816) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714383) (lf 1062947928685772826) (lf 16040714383) (lf 16040714383)) (node (lf 8389566517) (lf 8781442890692871716878) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029859676187) (lf 900827139132686376) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515699) (lf 6862999530218191224862) (lf 1515699) (lf 1515699)) (node (lf 1794259) (lf 1071953475719815216) (lf 1794259) (lf 1794259)) (node (lf 8523833455) (lf 7305793446681575456800) (lf 8523833455) (lf 8523833455))) (node (node (lf 10625756950164884652056) (lf 1035937878545055816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16980025501) (lf 1144046261780856928) (lf 16980025501) (lf 16980025501)) (node (lf 134705543946405) (lf 639585922467348488) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178785) (lf 8781713137456840015942) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205152083657170950) (lf 3457381) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101716705222793) (lf 1116998270368809024) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120437257) (lf 1062947927746248716) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538450182222) (lf 7231916387398939181068) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14161207443) (lf 139651064135806) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 9371657643955939688476) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 1112496870838009888) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040503) (lf 1071934785230585870) (lf 1040503) (lf 1040503))) (node (node (lf 18143888236557) (lf 1035935128222482476) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 1135039059036438572) (lf 4362543157) (lf 4362543157)) (node (lf 6510305367) (lf 1071964475467087940) (lf 6510305367) (lf 6510305367)) (node (lf 70926889590849) (lf 891809494249029680) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123705863938201) (lf 1117010368419266646) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228243487) (lf 630578722608611336) (lf 4228243487) (lf 4228243487)) (node (lf 9076870067985174806694) (lf 8781370829800298774536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 1859747) (lf 138554572824700) (lf 1859747) (lf 1859747)) (node (lf 11806492703664705568816) (lf 891787497708085256) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1117024664420122792) (lf 891787498379329544) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 95118293082253) (lf 3473779) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417357) (lf 139654084034686) (lf 1417357) (lf 1417357)) (node (lf 1794253) (lf 78070694699022) (lf 1794253) (lf 1794253)) (node (lf 16175177905) (lf 1071933685718958092) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671562903) (lf 878300893853155356) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607889) (lf 8412526031313100505116) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150857) (lf 107763145932851) (lf 14430150857) (lf 14430150857)) (node (lf 17114833147) (lf 792718205402873882) (lf 17114833147) (lf 17114833147))) (node (node (lf 4228128799) (lf 1026927929504596020) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629402) (lf 9298185936127558189114) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585337444088807456) (lf 12013535312) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3178765) (lf 7305793455477668479024) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3375433) (lf 11074117765) (lf 11074117765)) (node (lf 6912548903) (lf 783712106733486108) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 639588116323221516) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 639588118269378572) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938927759) (lf 3539325) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 8264852997332330070040) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465223) (lf 792718200235491354) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 720654014295048206) (lf 2056371) (lf 2056371))) (node (node (lf 10330428900450345598984) (lf 963877533244899358) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 8486511165991677591580) (lf 1482805) (lf 1482805)) (node (lf 16711753881) (lf 16577233024) (lf 16711753881) (lf 16711753881)) (node (lf 16980599021) (lf 882795697656070176) (lf 16980599021) (lf 16980599021))) (node (node (lf 855771900802154638) (lf 963877535526600768) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16980074677) (lf 9371954905720602493000) (lf 16980074677) (lf 16980074677)) (node (lf 15369789637) (lf 8707493781512778776584) (lf 15369789637) (lf 15369789637)) (node (lf 3408153) (lf 8707755023276515573828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 900814493138354220) (lf 97318121824421) (lf 97318121824421)) (node (lf 98530627489893313900199942) (lf 792710508217499660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057627309) (lf 7305631306099873546252) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316510998665) (lf 107215269789760) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403519221903) (lf 1080987066072563736) (lf 131403519221903) (lf 131403519221903)) (node (lf 1513262256791076936) (lf 98416626499610) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980582645) (lf 8707745986390446866446) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957988797898440714) (lf 1026927928699289640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 9371846796239801221150) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 135801498239024) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634747966) (lf 882793496485330976) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88521357631641) (lf 1144024269602144328) (lf 88521357631641) (lf 88521357631641)) (node (lf 1135012671697354908) (lf 1144046262183510118) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 61029808136231) (lf 7231817306008113594376) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359011) (lf 129750962896976) (lf 3359011) (lf 3359011)))) (node (node (node (lf 110511187435657) (lf 3457383) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 131954818285640) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 1071955127001006092) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361574202983892762670) (lf 8781442889593360089100) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5704491027) (lf 878297595049787416) (lf 5704491027) (lf 5704491027)) (node (lf 1369129474381414440) (lf 6862945485923151052828) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1531287650685304900) (lf 98417028759584) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2089207) (lf 7305631313796454940698) (lf 2089207) (lf 2089207))) (node (node (lf 88521223397517) (lf 1144021519279570988) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543145) (lf 1080987067548958766) (lf 4362543145) (lf 4362543145)) (node (lf 6510272543) (lf 108857020432435) (lf 6510272543) (lf 6510272543)) (node (lf 14167680482238421270592) (lf 96768030146608) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 106113677861009) (lf 1035951072684589152) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575599) (lf 639585921863368712) (lf 12953575599) (lf 12953575599)) (node (lf 15504023721) (lf 891802895300214792) (lf 15504023721) (lf 15504023721)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 8264866511433774596240) (lf 1144037463741677664) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114325179) (lf 806232303356608520) (lf 17114325179) (lf 17114325179)) (node (lf 16712081637) (lf 7231916385199915925512) (lf 16712081637) (lf 16712081637))) (node (node (lf 7379454317793297612932) (lf 3309933) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344107682) (lf 1144031962760986710) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490495625) (lf 806229005224329230) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735727) (lf 8781532961585907662860) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182836931263069306884) (lf 1008913529116033048) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 132503030849705) (lf 7379472334386467536924) (lf 132503030849705) (lf 132503030849705)) (node (lf 2007253) (lf 1062937480976498720) (lf 2007253) (lf 2007253)) (node (lf 1693419988264583224) (lf 882795697253416986) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1286299) (lf 1008913530592428078) (lf 1286299) (lf 1286299)) (node (lf 8120639513) (lf 8486340042399976734772) (lf 8120639513) (lf 8120639513)) (node (lf 8523538463) (lf 1112518863621029958) (lf 8523538463) (lf 8523538463)) (node (lf 3252619) (lf 107763146424388) (lf 3252619) (lf 3252619)))) (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499013) (lf 1144050657881211000) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575585) (lf 98415418146824) (lf 12953575585) (lf 12953575585)) (node (lf 1925227) (lf 1071931485487497224) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453732493) (lf 3424633) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577765) (lf 6420169582758764707864) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 1112518859862933518) (lf 1794243) (lf 1794243)) (node (lf 111830139851395718072385586) (lf 7305604285601620901902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546503) (lf 1008913529384468508) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497287824) (lf 8486340029205837201436) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15101255833) (lf 108863664980038) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 882790197950447642) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521357615255) (lf 878307492936286266) (lf 88521357615255) (lf 88521357615255)) (node (lf 1532059) (lf 9298167925027583557696) (lf 1532059) (lf 1532059)) (node (lf 6913024035) (lf 1112519965682810988) (lf 6913024035) (lf 6913024035)) (node (lf 3326221) (lf 891809488611885104) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 15503581351) (lf 1116978479159509020) (lf 15503581351) (lf 15503581351)) (node (lf 11953868501719538221060) (lf 1112473779751305228) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68726792478821) (lf 738675010679554060) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 927828394321764486) (lf 13087408139) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142112670088899641358) (lf 1080958478769815576) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7449731143) (lf 1112496870435356698) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 1062939681543258126) (lf 2007157) (lf 2007157))) (node (node (lf 10805780617) (lf 1135014319085289502) (lf 10805780617) (lf 10805780617)) (node (lf 1098979476296319140) (lf 9150620974244193681436) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867253129368) (lf 96762392371248) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2072821) (lf 90170691944480) (lf 2072821) (lf 2072821))) (node (node (lf 35736342749209) (lf 1116999922857476160) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953493661) (lf 9372062992111659581512) (lf 12953493661) (lf 12953493661)) (node (lf 15906676933) (lf 738668413341253640) (lf 15906676933) (lf 15906676933)) (node (lf 3162395) (lf 107760730112068) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13356032135) (lf 3277151) (lf 13356032135) (lf 13356032135)) (node (lf 11342766217) (lf 900818891184865332) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 891789700019830796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298240007368015970476) (lf 792723703766319116) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 792721505079378060) (lf 123158389719136) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16040452239) (lf 9298275989428408090648) (lf 16040452239) (lf 16040452239)) (node (lf 6107603027) (lf 792721498770374688) (lf 6107603027) (lf 6107603027)) (node (lf 16980549845) (lf 8781541969884674048014) (lf 16980549845) (lf 16980549845))) (node (node (lf 837756402579759250) (lf 1144021519011135528) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564823) (lf 1080987067146305576) (lf 1564823) (lf 1564823)) (node (lf 16980287645) (lf 107760126132292) (lf 16980287645) (lf 16980287645)) (node (lf 70927023841401) (lf 1062937480238071840) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677910169) (lf 131955624009812) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 135800021213210) (lf 4362592315) (lf 4362592315)) (node (lf 16040911075) (lf 693629117995892744) (lf 16040911075) (lf 16040911075)) (lf 3408169)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 8265006124671490523280) (lf 1135032463510175844) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1581121) (lf 135800692998152) (lf 1581121) (lf 1581121)) (node (lf 16711983273) (lf 8781442887394336833544) (lf 16711983273) (lf 16711983273))) (node (node (lf 122891) (lf 3260783) (lf 122891) (lf 122891)) (node (lf 11879686309) (lf 1144037460319125600) (lf 11879686309) (lf 11879686309)) (node (lf 876623) (lf 90169483354126) (lf 876623) (lf 876623)) (node (lf 8855513644349823500462) (lf 8781541968785162420236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981059645553180676) (lf 131954482806808) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 106114751766697) (lf 7379481341585722294300) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839151175) (lf 1071944680231256096) (lf 5839151175) (lf 5839151175)) (node (lf 2056315) (lf 1071946881603321882) (lf 2056315) (lf 2056315))) (node (node (lf 1286285) (lf 1116999921649516590) (lf 1286285) (lf 1286285)) (node (lf 16711622837) (lf 9298167918430513791028) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357932064948254) (lf 135802974634054) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3358983) (lf 108862658052166) (lf 3358983) (lf 3358983)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 783709907710230552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953460897) (lf 1062947927477813256) (lf 12953460897) (lf 12953460897)) (node (lf 7449960547) (lf 1071931486695702536) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961448981879698046982) (lf 3187075) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11611185293) (lf 8486204919017992585240) (lf 11611185293) (lf 11611185293)) (node (lf 1679557) (lf 135799216537614) (lf 1679557) (lf 1679557)) (node (lf 2007219) (lf 738678309348704270) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 131954482839580) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 1080969474154692636) (lf 483379) (lf 483379)) (node (lf 15101239449) (lf 11006828624) (lf 15101239449) (lf 15101239449)) (node (lf 2072701) (lf 891797397205205018) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282383) (lf 1026927929907249210) (lf 105014166282383) (lf 105014166282383)) (node (lf 16845856923) (lf 1144046259633373248) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 5682227753418909384712) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 1062946276331094064) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 1543626759) (lf 1543626759)) (node (lf 31339370061833) (lf 963857191340261406) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 1112477078286237708) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639370194860933164) (lf 693631313797922828) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 79724190736521) (lf 86871082819614) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819243183) (lf 8264979098121896673304) (lf 12819243183) (lf 12819243183)) (node (lf 7449731087) (lf 84667764465690) (lf 7449731087) (lf 7449731087)) (node (lf 8121131061) (lf 7305703364793423233038) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 878300894658461736) (lf 1269787) (lf 1269787)) (node (lf 417831) (lf 9298275991627431346204) (lf 417831) (lf 417831)) (node (lf 1007707) (lf 1062946276330856496) (lf 1007707) (lf 1007707)) (node (lf 8658083951) (lf 8707655924293503942688) (lf 8658083951) (lf 8658083951))) (node (node (lf 53330676293661) (lf 963880284506996808) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980123805) (lf 1144046261109768278) (lf 16980123805) (lf 16980123805)) (node (lf 15369543845) (lf 639585919246123016) (lf 15369543845) (lf 15369543845)) (node (lf 3326235) (lf 1062958370958999622) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 900825488254632000) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 76973800554508) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833839) (lf 1062939681409040396) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 221203) (lf 16107724944) (lf 221203) (lf 221203)) (node (lf 1450033) (lf 8264852999531353325596) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 882793492458659872) (lf 14698602707) (lf 14698602707)) (node (lf 16443416757) (lf 78073916162062) (lf 16443416757) (lf 16443416757))) (node (node (lf 981886983952621714) (lf 954870334929666092) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023575) (lf 9371846803936382615596) (lf 2023575) (lf 2023575)) (node (lf 1135030266031079580) (lf 1062957272185798724) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 70927023808577) (lf 1062937481580478496) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123708011454623) (lf 1008923977362178134) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341807) (lf 16576544819) (lf 4228341807) (lf 4228341807)) (node (lf 15503777959) (lf 7305631303900850290696) (lf 15503777959) (lf 15503777959)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 1135033563021803622) (lf 1351843) (lf 1351843)) (node (lf 35737953509409) (lf 882780298319126536) (lf 35737953509409) (lf 35737953509409)) (node (lf 16174882985) (lf 8707745983091911983112) (lf 16174882985) (lf 16174882985))) (node (node (lf 1206988890263601156) (lf 3482023) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1417381) (lf 1144040758854008934) (lf 1417381) (lf 1417381)) (node (lf 12175328519692063621130) (lf 882803942785318926) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16175194349) (lf 76974404534284) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838675991) (lf 878288799225069596) (lf 5838675991) (lf 5838675991)) (node (lf 106114751733905) (lf 9150368772665060474908) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430036119) (lf 135800424497184) (lf 14430036119) (lf 14430036119)) (node (lf 8523833451) (lf 792718202181648410) (lf 8523833451) (lf 8523833451))) (node (node (lf 18144022421519) (lf 900827139937992756) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416524441) (lf 1144046258828066868) (lf 12416524441) (lf 12416524441)) (node (lf 6510223393) (lf 130853897093200) (lf 6510223393) (lf 6510223393)) (node (lf 3227913) (lf 1071986464693010540) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 1143997877900525592) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 1071955126732570632) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 6493893502061884063756) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723245044522893318) (lf 3416479) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 9371648634557661675544) (lf 1433647) (lf 1433647)) (node (lf 1679501) (lf 1112477079225761818) (lf 1679501) (lf 1679501)) (node (lf 2023603) (lf 720654011073822734) (lf 2023603) (lf 2023603))) (node (node (lf 3825475609) (lf 878294296917508126) (lf 3825475609) (lf 3825475609)) (node (lf 1532083) (lf 8265105201110486532124) (lf 1532083) (lf 1532083)) (node (lf 16711950537) (lf 130853897535598) (lf 16711950537) (lf 16711950537)) (node (lf 1711438235534573676) (lf 8781713113267584204826) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 720663361889681550) (lf 1144021520219095098) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 16980123835) (lf 9371900862525073948744) (lf 16980123835) (lf 16980123835)) (node (lf 1603345246266892386) (lf 7231754255613330292744) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3195157) (lf 1062946277673500720) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 1333096278779019272) (lf 900812294115098664) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1630279) (lf 135800693030924) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 738678309214486540) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97316511015049) (lf 107214061830190) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221927) (lf 9371846792941266337816) (lf 131403519221927) (lf 131403519221927)) (node (lf 130855776862350) (lf 1112518860668239898) (lf 130855776862350) (lf 130855776862350)) (node (lf 7852564565) (lf 792711608333107214) (lf 7852564565) (lf 7852564565))) (node (node (lf 85231410240267290920763402) (lf 954870334661230632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 8264952079822667284510) (lf 1564857) (lf 1564857)) (node (lf 2056411) (lf 96765613596720) (lf 2056411) (lf 2056411)) (node (lf 69827243663423) (lf 882793493264105504) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10625756967207516225564) (lf 131954818703432) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16979959965) (lf 9298276029010826690656) (lf 16979959965) (lf 16979959965)) (node (lf 9003074083391570215076) (lf 5903651732698609958920) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 1062958372301406278) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205152083657170948) (lf 3539301) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416589993) (lf 1144019868133081152) (lf 12416589993) (lf 12416589993)) (node (lf 1477224663142154248) (lf 1062926485860220940) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13503516619794991923246) (lf 7305703363693911605260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161240211) (lf 878287699444989976) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 6346436651858344083484) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 891811143248035872) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 738678310154010650) (lf 974951) (lf 974951))) (node (node (lf 1946378253) (lf 131954482970668) (lf 1946378253) (lf 1946378253)) (node (lf 3825639465) (lf 9150395804158429397038) (lf 3825639465) (lf 3825639465)) (node (lf 8523620443) (lf 1112519962998456388) (lf 8523620443) (lf 8523620443)) (node (lf 70926889394241) (lf 96768029753392) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 106113677893777) (lf 1135024766928781398) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523341871) (lf 1112466082901360648) (lf 8523341871) (lf 8523341871)) (node (lf 16175128805) (lf 720650715760164872) (lf 16175128805) (lf 16175128805)) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 139654083887115) (lf 125905424130211) (lf 125905424130211)) (node (lf 11806492703664705568800) (lf 891811141637423112) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1080990369708572840) (lf 8707754990291166740488) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 112711552868493) (lf 3539315) (lf 112711552868493) (lf 112711552868493)) (node (lf 1941677) (lf 1135043455203901560) (lf 1941677) (lf 1941677)) (node (lf 1925325) (lf 98415820800014) (lf 1925325) (lf 1925325)) (node (lf 132507124990128) (lf 5903651735997144842254) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10268893319) (lf 878307490923020316) (lf 10268893319) (lf 10268893319)) (node (lf 7084346957107568115856) (lf 8486313007608072929308) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16711868629) (lf 107764153352260) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 7305793443383040573466) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080595983) (lf 131954483036212) (lf 2080595983) (lf 2080595983)) (node (lf 1414197357364863026) (lf 1080973874617188416) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1843361) (lf 8590909520) (lf 1843361) (lf 1843361)) (node (lf 3195149) (lf 882802289357127728) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 13221601413) (lf 13221601413)) (node (lf 6912532515) (lf 900805697045331996) (lf 6912532515) (lf 6912532515)) (node (lf 1728707) (lf 806222408020246540) (lf 1728707) (lf 1728707)) (node (lf 1958123) (lf 8707502790911056789516) (lf 1958123) (lf 1958123))) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123601455) (lf 9150296712871999160344) (lf 61027123601455) (lf 61027123601455)) (node (lf 663631) (lf 806241100657721370) (lf 663631) (lf 663631)) (node (lf 1859795) (lf 792723703900536846) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929289) (lf 1008913529518686238) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387172460663054386) (lf 1080987066340999196) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1117015867253227720) (lf 882803945067020336) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980599021) (lf 891802896910827552) (lf 16980599021) (lf 16980599021))) (node (node (lf 855771350710796430) (lf 1008913531800387648) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12550774941) (lf 9371972920119112007752) (lf 12550774941) (lf 12550774941)) (node (lf 15369789605) (lf 8781280757807751200776) (lf 15369789605) (lf 15369789605)) (node (lf 3424537) (lf 8781541999571487998020) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3473751) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 131952939237420) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 1112485874379390988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590573) (lf 720652911562194956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97317584773261) (lf 109960827043851) (lf 97317584773261) (lf 97317584773261)) (node (lf 11745419407) (lf 9298167903037351002136) (lf 11745419407) (lf 11745419407)) (node (lf 184723389923400) (lf 90170691313696) (lf 184723389923400) (lf 184723389923400)) (node (lf 16712114405) (lf 8781532962685419290638) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957989897410068490) (lf 1035935127954047016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564851) (lf 1144046257351671838) (lf 1564851) (lf 1564851)) (node (lf 16980386005) (lf 891820490371940420) (lf 16980386005) (lf 16980386005)) (node (lf 140204511772910) (lf 891800692518862880) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 88521357631633) (lf 963886881576763476) (lf 88521357631633) (lf 88521357631633)) (node (lf 1135012671697289372) (lf 1135043461646352504) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 13208400242012121219142) (lf 7305604282303086018568) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391779) (lf 130850474541136) (lf 3391779) (lf 3391779)))) (node (node (node (lf 110512261177481) (lf 3539303) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550791341) (lf 1117002668415320136) (lf 12550791341) (lf 12550791341)) (node (lf 1646791) (lf 1071933685114978316) (lf 1646791) (lf 1646791)) (node (lf 140203907735787) (lf 792710508821479436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3557007385) (lf 878300893584719896) (lf 3557007385) (lf 3557007385)) (node (lf 106114751783085) (lf 8486258964412544385052) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 87968916832288) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 720660608143589402) (lf 2023655) (lf 2023655))) (node (node (lf 10805813403) (lf 878300895061114926) (lf 10805813403) (lf 10805813403)) (node (lf 4362543129) (lf 7379535397975390371892) (lf 4362543129) (lf 4362543129)) (node (lf 8523620383) (lf 108863664291910) (lf 8523620383) (lf 8523620383)) (node (lf 14167680482238152835136) (lf 891820489365307460) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 123705863905425) (lf 131956428505099) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953575583) (lf 1112467182413004808) (lf 12953575583) (lf 12953575583)) (node (lf 16712081639) (lf 90169080938504) (lf 16712081639) (lf 16712081639)) (lf 3375413))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 8265006124671624773784) (lf 1035953271707844708) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819226783) (lf 1112477078017802248) (lf 12819226783) (lf 12819226783)) (node (lf 16175112393) (lf 7305703361494888349704) (lf 16175112393) (lf 16175112393))) (node (node (lf 7379454317793767399558) (lf 3342701) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128655344124066) (lf 131956428898400) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490495625) (lf 1112473779885522958) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452463) (lf 882782501369053196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046451145162756) (lf 1026927927625547800) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106114751783057) (lf 8264916049926136627228) (lf 106114751783057) (lf 106114751783057)) (node (lf 16443416773) (lf 1112518861070893088) (lf 16443416773) (lf 16443416773)) (node (lf 1693423836756623416) (lf 891802896508174362) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10805813389) (lf 1026927929101942830) (lf 10805813389) (lf 10805813389)) (node (lf 12953526453) (lf 9150422829054728552500) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932333449294) (lf 1071965574978715718) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 3326211) (lf 108862657658950) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 1144052856904466556) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691323553) (lf 74774777298952) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449976939) (lf 74775381278728) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686285) (lf 6641530511643681980440) (lf 11879686285) (lf 11879686285)) (node (lf 1925315) (lf 1071955127135223822) (lf 1925315) (lf 1925315)) (node (lf 2023669) (lf 693632413309550606) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 1026927927893983260) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827363070096) (lf 1080966175619760156) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711868569) (lf 135802974928966) (lf 16711868569) (lf 16711868569)) (node (lf 17114816699) (lf 891797393983979546) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357615247) (lf 900827140340645946) (lf 88521357615247) (lf 88521357615247)) (node (lf 2056379) (lf 9371954901322555981888) (lf 2056379) (lf 2056379)) (node (lf 15504023779) (lf 130850474541107) (lf 15504023779) (lf 15504023779)) (node (lf 3162383) (lf 8707755012281399296048) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3342667) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 1134992877669023772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 720652909616037900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930565189677) (lf 6493947545257412608012) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 927837190414786694) (lf 107212585435160) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11142328850567662002214) (lf 6862999526919656341528) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5302181903) (lf 891797393312735258) (lf 5302181903) (lf 5302181903)) (node (lf 8389599349) (lf 1071946880798015502) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 1144021518340046878) (lf 12416458905) (lf 12416458905)) (node (lf 466995) (lf 1117024659453181980) (lf 466995) (lf 466995)) (node (lf 1117015867118911640) (lf 98418102501424) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2072813) (lf 7231916398394055458848) (lf 2072813) (lf 2072813))) (node (node (lf 53328528793625) (lf 1135014321366990912) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980123829) (lf 9372081006510169096264) (lf 16980123829) (lf 16980123829)) (node (lf 15906676901) (lf 6493893499862860808200) (lf 15906676901) (lf 15906676901)) (node (lf 3195163) (lf 8781713136357328388164) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222821) (lf 1008905282241953844) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 1112497969007476748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298226494919463764140) (lf 882795696313892876) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 792721505079378056) (lf 125357412974692) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 131403384938639) (lf 6641539521041959993372) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 806241101060374560) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 891790800135438350) (lf 16980549813) (lf 16980549813))) (node (node (lf 981871590655615122) (lf 878300894926897196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2023615) (lf 1080962878158569516) (lf 2023615) (lf 2023615)) (node (lf 1135030266031145164) (lf 135802840023108) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 70927023841377) (lf 1071944679627030560) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954585) (lf 1117009268907638868) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592303) (lf 135800423866400) (lf 4362592303) (lf 4362592303)) (node (lf 15504007367) (lf 738678308946051080) (lf 15504007367) (lf 15504007367)) (lf 3424553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1144039662764933220) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 792708304630841352) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369576617) (lf 792708309798223880) (lf 15369576617) (lf 15369576617))) (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 1450157) (lf 1144039659342381156) (lf 1450157) (lf 1450157)) (node (lf 647179) (lf 98417297702926) (lf 647179) (lf 647179)) (node (lf 9372026984762365821102) (lf 891789700623810572) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 8264925057125391384604) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839052823) (lf 87969520574496) (lf 5839052823) (lf 5839052823)) (node (lf 8523849851) (lf 90170289291290) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 9150611980239078457396) (lf 12953526441) (lf 12953526441)) (node (lf 12913288354633530064926) (lf 129754385449040) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3383707) (lf 129753378816080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3227973) (lf 106501) (lf 106501)) (node (lf 8412526037914533249156) (lf 900803498022076440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115288670369) (lf 1062924286836965384) (lf 106115288670369) (lf 106115288670369)) (node (lf 8255299691) (lf 5682236762817187397644) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593097067773902854) (lf 3219847) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906218149) (lf 1080949682676662296) (lf 15906218149) (lf 15906218149)) (node (lf 15906480325) (lf 720660606197432346) (lf 15906480325) (lf 15906480325)) (node (lf 2056439) (lf 6493974567954688507918) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 1116999920441557020) (lf 2214797335) (lf 2214797335)) (node (lf 417827) (lf 8486403079600620503068) (lf 417827) (lf 417827)) (node (lf 16711852233) (lf 16577232976) (lf 16711852233) (lf 16711852233)) (node (lf 70926889607277) (lf 1062934181703188506) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 87421577519247) (lf 131954483085370) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953542837) (lf 9298276011418640646208) (lf 12953542837) (lf 12953542837)) (node (lf 59930162520133) (lf 5903588682303826657288) (lf 59930162520133) (lf 59930162520133)) (node (lf 3293455) (lf 1071953475720052784) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617368583) (lf 3260753) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606218145800) (lf 1008893187614048286) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8412634141899923931268) (lf 90169349136396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1639378441399517228) (lf 8707556834106585333772) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 88520417992845) (lf 107212988088350) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879702671) (lf 9150422813661565763608) (lf 11879702671) (lf 11879702671)) (node (lf 16040714439) (lf 98416626106394) (lf 16040714439) (lf 16040714439)) (node (lf 8389566565) (lf 792711605111881742) (lf 8389566565) (lf 8389566565))) (node (node (lf 17044376608787) (lf 878304193193394216) (lf 17044376608787) (lf 17044376608787)) (node (lf 417815) (lf 8264916051025648255006) (lf 417815) (lf 417815)) (node (lf 745499) (lf 1062947930162167856) (lf 745499) (lf 745499)) (node (lf 70927023726655) (lf 8781442900588476366880) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 53330676293657) (lf 1008916280780783688) (lf 53330676293657) (lf 53330676293657)) (node (lf 12148121757) (lf 1117024664016584800) (lf 12148121757) (lf 12148121757)) (node (lf 134706081079461) (lf 8707502788712033533960) (lf 134706081079461) (lf 134706081079461)) (node (lf 3375389) (lf 1071965570347958342) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205143286557491204) (lf 3375461) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416524453) (lf 1008911879311720512) (lf 12416524453) (lf 12416524453)) (node (lf 40136939708425) (lf 135799081926668) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 1071946880663797772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812127763) (lf 136352529252472) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 8486213928416270598172) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 882803943993278496) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 8781713106670514438158) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 1008913530458210348) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 1080987067414741036) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135026967093543068) (lf 1112518863486812228) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70927023611969) (lf 1071944680835235872) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88521223381137) (lf 1026938375871692886) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341791) (lf 630578718045208584) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526599) (lf 720650712538939400) (lf 131407143526599) (lf 131407143526599)) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1144040762276560998) (lf 15235063971) (lf 15235063971)) (node (lf 70922862469153) (lf 882803942382665736) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711753897) (lf 8781532959386884407304) (lf 16711753897) (lf 16711753897))) (node (node (lf 1206988891270258698) (lf 3359091) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11611185293) (lf 136355549151352) (lf 11611185293) (lf 11611185293)) (node (lf 1695949) (lf 1112496869630050318) (lf 1695949) (lf 1695949)) (node (lf 132507192107185) (lf 8781713105571002810380) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838725143) (lf 878294296783290396) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607913) (lf 6862999529118679597084) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108003719927611542) (lf 98418103189552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523833435) (lf 8707655920994969059354) (lf 8523833435) (lf 8523833435))) (node (node (lf 2214846487) (lf 954870335466537012) (lf 2214846487) (lf 2214846487)) (node (lf 9150449853405299277976) (lf 9298276004821570879540) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838113) (lf 135805658841168) (lf 8657838113) (lf 8657838113)) (node (lf 3260681) (lf 129753378979948) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 2751782947) (lf 756690508969213980) (lf 2751782947) (lf 2751782947)) (node (lf 581699) (lf 1112519958971924488) (lf 581699) (lf 581699)) (node (lf 1941739) (lf 7231763265011608305676) (lf 1941739) (lf 1941739))) (node (node (lf 87420906365063) (lf 3441021) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189316623) (lf 6641539518842936737816) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480269) (lf 90170288660506) (lf 15906480269) (lf 15906480269)) (node (lf 2056419) (lf 8707583856803861233678) (lf 2056419) (lf 2056419))) (node (node (lf 3825410057) (lf 878307491057238046) (lf 3825410057) (lf 3825410057)) (node (lf 1466531) (lf 1080981568782778396) (lf 1466531) (lf 1466531)) (node (lf 15101141145) (lf 130852890533998) (lf 15101141145) (lf 15101141145)) (node (lf 1711436586065756268) (lf 1062934183045595162) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 855771900802187414) (lf 900827140743299136) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12550840493) (lf 9371909869724328706120) (lf 12550840493) (lf 12550840493)) (node (lf 1603345245797105732) (lf 7305541231908302716936) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3227925) (lf 1071953476928258096) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (node (lf 10920724719606218145800) (lf 131952670801960) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 56630687899719) (lf 792710503654096908) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057823917) (lf 6493974566855176880140) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 97317584773263) (lf 107214464483380) (lf 97317584773263) (lf 97317584773263)) (node (lf 105015240155279) (lf 1080980469002698776) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412361) (lf 1071941381091909658) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564533) (lf 7305793436785970806798) (lf 7852564533) (lf 7852564533))) (node (node (lf 85232590831888008332066826) (lf 963877533915988008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 9150395795362336374814) (lf 1515687) (lf 1515687)) (node (lf 1794203) (lf 98418102894640) (lf 1794203) (lf 1794203)) (node (lf 8523833407) (lf 8707745996286051516448) (lf 8523833407) (lf 8523833407))) (node (node (lf 10625756967207516225560) (lf 1117002671837872200) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 864793395117523100) (lf 9372063005305799114848) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1892455) (lf 738675010411118600) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 1071965571556163654) (lf 3277089) (lf 3277089)))) (node (node (node (lf 84122371432583) (lf 3359079) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879653513) (lf 1008916277358231624) (lf 11879653513) (lf 11879653513)) (node (lf 13490512069) (lf 1112518859728715788) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538449985582) (lf 792710505600253964) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 945853788618670227) (lf 878294296514854936) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1369121227842879528) (lf 6420223628153316507676) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5704933445) (lf 1112497970349654048) (lf 5704933445) (lf 5704933445)) (node (lf 974935) (lf 6493974574551758274586) (lf 974935) (lf 974935))) (node (node (lf 2214830093) (lf 1116999921515298860) (lf 2214830093) (lf 2214830093)) (node (lf 3825639449) (lf 9150422825756193669166) (lf 3825639449) (lf 3825639449)) (node (lf 6510305311) (lf 107760730013747) (lf 6510305311) (lf 6510305311)) (node (lf 70926620958785) (lf 1062946280089419824) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 123705863938193) (lf 1144031966183538774) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523341855) (lf 639585917299965960) (lf 8523341855) (lf 8523341855)) (node (lf 16711999717) (lf 792723703497883656) (lf 16711999717) (lf 16711999717)) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 139654083887171) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664705503264) (lf 891787500996575240) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1117019166727536808) (lf 8781541966586139164680) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 774704907479523460) (lf 3252619) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218125) (lf 1144050654458658936) (lf 15906218125) (lf 15906218125)) (node (lf 1695939) (lf 78073312182286) (lf 1695939) (lf 1695939)) (node (lf 1007733) (lf 738675010813771790) (lf 1007733) (lf 1007733))) (node (node (lf 14429659287) (lf 900827138327379996) (lf 14429659287) (lf 14429659287)) (node (lf 8855301943827497320616) (lf 9150395794262824747036) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430150809) (lf 107763146350660) (lf 14430150809) (lf 14430150809)) (node (lf 16980599003) (lf 882790194729222170) (lf 16980599003) (lf 16980599003))) (node (node (lf 4228112411) (lf 1116999922052169780) (lf 4228112411) (lf 4228112411)) (node (lf 11585104751532957909018) (lf 9371846814931498893376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 16576938064) (lf 6913040483) (lf 6913040483)) (node (lf 3244301) (lf 8707746005082144538672) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 6912598055) (lf 954848892573876252) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 639588120886624268) (lf 1859779) (lf 1859779)) (node (lf 1925347) (lf 8781289767206029213708) (lf 1925347) (lf 1925347))) (node (node (lf 113811198713999) (lf 3441023) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026184060943) (lf 9297870665461944008728) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747535) (lf 792718204798894106) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 882795696448110606) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 1026927928028200990) (lf 10805780631) (lf 10805780631)) (node (lf 12416622757) (lf 9371954881531346681884) (lf 12416622757) (lf 12416622757)) (node (lf 1008923978503880856) (lf 1112496871911751728) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072827) (lf 90170691551264) (lf 2072827) (lf 2072827))) (node (node (lf 1318945) (lf 1026927930309902400) (lf 1318945) (lf 1318945)) (node (lf 16980074669) (lf 9371981927318366765128) (lf 16980074669) (lf 16980074669)) (node (lf 130307497681061) (lf 630578723212591112) (lf 130307497681061) (lf 130307497681061)) (node (lf 3473689) (lf 891820486949388356) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 11342766245) (lf 900815592649981998) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 882803942651101196) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007368016167116) (lf 8707583855704349605900) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 97317584773257) (lf 109964250185800) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040452263) (lf 1117024659184746520) (lf 16040452263) (lf 16040452263)) (node (lf 184724396580942) (lf 98417297850400) (lf 184724396580942) (lf 184724396580942)) (node (lf 16712114389) (lf 882783600880680974) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421711769747) (lf 131954482937896) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466535) (lf 7084324435803647606824) (lf 1466535) (lf 1466535)) (node (lf 15101239453) (lf 1112497972765573188) (lf 15101239453) (lf 15101239453)) (node (lf 1148555360443678910) (lf 8707755003485306273824) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 106113677910173) (lf 1008922877850550356) (lf 106113677910173) (lf 106113677910173)) (node (lf 1135009372759752860) (lf 1144050660901109880) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 13208400242012121219110) (lf 693629114774667272) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457315) (lf 1071986462277091436) (lf 3457315) (lf 3457315)))) (node (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102266259734690) (lf 1135017066924834888) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490512009) (lf 1112519959240359948) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735783) (lf 7305793435686459179020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704491033) (lf 878307490654584856) (lf 5704491033) (lf 5704491033)) (node (lf 97318524526737) (lf 1080956280014962716) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916741) (lf 135800424103968) (lf 14295916741) (lf 14295916741)) (node (lf 2023639) (lf 8707583863400931000346) (lf 2023639) (lf 2023639))) (node (node (lf 10805813403) (lf 878307492130979886) (lf 10805813403) (lf 10805813403)) (node (lf 8120705081) (lf 7822257255745224917044) (lf 8120705081) (lf 8120705081)) (node (lf 8523571287) (lf 108859637760070) (lf 8523571287) (lf 8523571287)) (node (lf 3162371) (lf 107763146031172) (lf 3162371) (lf 3162371))) (node (node (lf 123708011454617) (lf 131956429316192) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 806229004821676040) (lf 17114341567) (lf 17114341567)) (node (lf 16175128777) (lf 1062939681140604936) (lf 16175128777) (lf 16175128777)) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 8265006124671624773776) (lf 131956697751652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17114325167) (lf 90169080700936) (lf 17114325167) (lf 17114325167)) (node (lf 16175112361) (lf 792708306576998408) (lf 16175112361) (lf 16175112361))) (node (node (lf 7379454317793767399556) (lf 3162479) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 1117015862554853472) (lf 1417261) (lf 1417261)) (node (lf 1646729) (lf 806232303759261710) (lf 1646729) (lf 1646729)) (node (lf 9372026984762366017742) (lf 891789697402585100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981059645553180690) (lf 131951596077067) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 132504104607919) (lf 1080958479038251036) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443416773) (lf 1071944679626792992) (lf 16443416773) (lf 16443416773)) (node (lf 2040053) (lf 90170288898074) (lf 2040053) (lf 2040053))) (node (node (lf 10805813389) (lf 1035935128356700206) (lf 10805813389) (lf 10805813389)) (node (lf 12416622761) (lf 9297996781644673400884) (lf 12416622761) (lf 12416622761)) (node (lf 12913153246644708950046) (lf 1112519963132674118) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3514795) (lf 1062958374717325382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 702645114417414168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953526449) (lf 135798813491208) (lf 12953526449) (lf 12953526449)) (node (lf 7315742819) (lf 8781713103371979554824) (lf 7315742819) (lf 7315742819))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 15906250925) (lf 6862891440528599253016) (lf 15906250925) (lf 15906250925)) (node (lf 1925339) (lf 1112519959374577678) (lf 1925339) (lf 1925339)) (node (lf 2056437) (lf 8707556835206096961550) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 1035935127148740636) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 9150422815860589019164) (lf 1466419) (lf 1466419)) (node (lf 15101239497) (lf 11006509107) (lf 15101239497) (lf 15101239497)) (node (lf 16846119099) (lf 8707755000186771390490) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014166282395) (lf 954870335869190202) (lf 105014166282395) (lf 105014166282395)) (node (lf 16845856923) (lf 1117024661869101120) (lf 16845856923) (lf 16845856923)) (node (lf 15772459235) (lf 130853897240686) (lf 15772459235) (lf 15772459235)) (node (lf 3211535) (lf 8781541988576371720240) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 1144000076923781148) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 806232303625043980) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792429613) (lf 7231817308207136849932) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 927837191354318991) (lf 85771571191836) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 91277957943850287122137102) (lf 7822257240352062128152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 909391) (lf 891811142845382682) (lf 909391) (lf 909391)) (node (lf 8121131109) (lf 90169483984910) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393353) (lf 878296496611885096) (lf 12416393353) (lf 12416393353)) (node (lf 516153) (lf 1135039057962696732) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 96765009854512) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 7305703374689027883040) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293663) (lf 1144021520621748288) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953428125) (lf 1144046260975550548) (lf 12953428125) (lf 12953428125)) (node (lf 16443547845) (lf 7231763262812585050120) (lf 16443547845) (lf 16443547845)) (node (lf 3244315) (lf 1062957272789778500) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 131953476108340) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 76971183071244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007367613317292) (lf 891802895568650252) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 792721505079361672) (lf 126456924602470) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 131404458745999) (lf 6862900449926877265948) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 792721503333777440) (lf 14698586323) (lf 14698586323)) (node (lf 16443547861) (lf 1062927584633421838) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983952629915) (lf 878307491996762156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1368215) (lf 8265042159511796252716) (lf 1368215) (lf 1368215)) (node (lf 1008926177527169180) (lf 1062957271447273523) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 70927023841345) (lf 87969520812064) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 106113677910161) (lf 1135023667417153620) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592287) (lf 98418102820912) (lf 4362592287) (lf 4362592287)) (node (lf 16040911047) (lf 6493974564656153624584) (lf 16040911047) (lf 16040911047)) (lf 3457321)))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 1306097771362959395) (lf 131956831969382) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 70922862583857) (lf 806241099449761800) (lf 70922862583857) (lf 70922862583857)) (node (lf 16712081609) (lf 7305793433487435923464) (lf 16712081609) (lf 16712081609))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 131956831551590) (lf 11879686285) (lf 11879686285)) (node (lf 876611) (lf 806241099852414990) (lf 876611) (lf 876611)) (node (lf 9372026984762097385646) (lf 1062926485121794060) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080579607) (lf 1135014318682636312) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607917) (lf 8486285986010308657180) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104419007622332438) (lf 98417029152800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615707) (lf 7231916395095520575514) (lf 8389615707) (lf 8389615707))) (node (node (lf 18144022454287) (lf 1144021519413788718) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 9150620987438333214772) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 135805524607056) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 130852890460240) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1008889889079164952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194036617376) (lf 1112518859460280328) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040960235) (lf 5903597691702104670220) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3375485) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 9150287705672744402968) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758931085) (lf 806232304564568090) (lf 13758931085) (lf 13758931085)) (node (lf 2023651) (lf 7231844330904412749838) (lf 2023651) (lf 2023651))) (node (node (lf 18143619768329) (lf 1135014318951071772) (lf 18143619768329) (lf 18143619768329)) (node (lf 417811) (lf 1080973872201269276) (lf 417811) (lf 417811)) (node (lf 14295834777) (lf 129754385907820) (lf 14295834777) (lf 14295834777)) (node (lf 14020102025499227619436) (lf 1071941381092147226) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 105014032031887) (lf 1116999922454822970) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953542829) (lf 9372062987713613070400) (lf 12953542829) (lf 12953542829)) (node (lf 64328745918533) (lf 738667313829609480) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326223) (lf 96765613834288) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764852231) (lf 3293521) (lf 4764852231) (lf 4764852231)) (node (lf 1333096279248805926) (lf 131951999713310) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 8412670170696942895236) (lf 98417297686540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1639378441399468076) (lf 8781343810401557757964) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 97316511015053) (lf 107213659177000) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040468655) (lf 9297996766251510611992) (lf 16040468655) (lf 16040468655)) (node (lf 13893165199) (lf 135800021450778) (lf 13893165199) (lf 13893165199)) (node (lf 8389566549) (lf 8707655914397899292686) (lf 8389566549) (lf 8389566549))) (node (node (lf 32437673631771) (lf 878307491728326696) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 1080958479172468766) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 1062946277069520944) (lf 8255135771) (lf 8255135771)) (node (lf 8658083903) (lf 792721503937757216) (lf 8658083903) (lf 8658083903))) (node (node (lf 10625612834976808796184) (lf 1026930679290298440) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16980025517) (lf 1135039062526099552) (lf 16980025517) (lf 16980025517)) (node (lf 130307497435301) (lf 8781289765007005958152) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490077) (lf 108860241739846) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152082650513412) (lf 3391845) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11342749833) (lf 131954281414720) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453641) (lf 1062926485121556492) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 90169349767180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 138551552508028) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622125) (lf 1080950782456741916) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 882793495881351200) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 1062927585975828494) (lf 991351) (lf 991351))) (node (node (lf 2214830107) (lf 1026927928967725100) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 9371954890327439704108) (lf 1515577) (lf 1515577)) (node (lf 1135030265628426396) (lf 1071964470836232243) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 70926889590881) (lf 882802294994272304) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 106113677893785) (lf 131955758227542) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341883) (lf 806221308240166920) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 8707583853505326350344) (lf 131407143297191) (lf 131407143297191)) (lf 3440943)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 136355549569144) (lf 1368227) (lf 1368227)) (node (lf 11806208975238511067168) (lf 1112496869227397128) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1117024664420122824) (lf 882780302345797640) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9887652997285959254020) (lf 3391859) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218149) (lf 138554572406908) (lf 15906218149) (lf 15906218149)) (node (lf 1679555) (lf 891811142040076302) (lf 1679555) (lf 1679555)) (node (lf 16175194289) (lf 1062926486464200716) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893331) (lf 878296495806578716) (lf 10268893331) (lf 10268893331)) (node (lf 132503030800529) (lf 8264952078723155656732) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101255893) (lf 135801498533936) (lf 15101255893) (lf 15101255893)) (node (lf 8523833403) (lf 8781442897289941483546) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214846479) (lf 1008913530995081268) (lf 2214846479) (lf 2214846479)) (node (lf 1531963) (lf 9371846811632964010042) (lf 1531963) (lf 1531963)) (node (lf 70925010214945) (lf 8590590003) (lf 70925010214945) (lf 70925010214945)) (node (lf 3326217) (lf 130852890607726) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 3154452519) (lf 774704907478728732) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 98415418540040) (lf 1614019) (lf 1614019)) (node (lf 16040943843) (lf 7305550241306580729868) (lf 16040943843) (lf 16040943843))) (node (node (lf 96216999387271) (lf 3473789) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026184060967) (lf 6862900447727854010392) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 98417297801242) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 8781370833098833657870) (lf 2056403) (lf 2056403))) (node (node (lf 31338296188937) (lf 954870333990141982) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466515) (lf 9371909845535072895004) (lf 1466515) (lf 1466515)) (node (lf 16711950489) (lf 12013830272) (lf 16711950489) (lf 16711950489)) (node (lf 1711438235534524524) (lf 792723705108496416) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 855771900802187406) (lf 954870336271843392) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12550840477) (lf 1080987069293789256) (lf 12550840477) (lf 12550840477)) (node (lf 15906676963) (lf 630578719991365640) (lf 15906676963) (lf 15906676963)) (node (lf 3375385) (lf 891820483728162884) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 1333096279248805896) (lf 1134999474738790440) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 98531217821735768226848834) (lf 806241099718197260) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091565) (lf 7231844329804901122060) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417976457) (lf 107214867136570) (lf 88520417976457) (lf 88520417976457)) (node (lf 131404458762415) (lf 1080981568514342936) (lf 131404458762415) (lf 131404458762415)) (node (lf 1513262256791076936) (lf 1071955127940530202) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852433461) (lf 882783597659455502) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957989897477251082) (lf 1008913530189774888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 9297969747952281223198) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 96765614153776) (lf 14698569883) (lf 14698569883)) (node (lf 8523735103) (lf 8781532972581023940640) (lf 8523735103) (lf 8523735103))) (node (node (lf 10625756967207516209176) (lf 1135017070347386952) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1135012671697354924) (lf 9372081019704308629600) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 61029808365639) (lf 6493947543058389352456) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326241) (lf 1071986461069115472) (lf 3326241) (lf 3326241)))) (node (node (node (lf 92919001391241) (lf 3408231) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524425) (lf 1035937875122503752) (lf 12416524425) (lf 12416524425)) (node (lf 13490512069) (lf 1071933684510515212) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538181550126) (lf 8707655913298387664908) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5704458259) (lf 878296495538143256) (lf 5704458259) (lf 5704458259)) (node (lf 1369129474381430828) (lf 6641584557038233780252) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7852433477) (lf 87966299349024) (lf 7852433477) (lf 7852433477)) (node (lf 2040055) (lf 7231844337501482516506) (lf 2040055) (lf 2040055))) (node (node (lf 1279039888305635340) (lf 1135014320024813612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8120639541) (lf 9371846805035894243374) (lf 8120639541) (lf 8120639541)) (node (lf 8523620439) (lf 107760730431556) (lf 8523620439) (lf 8523620439)) (node (lf 14167680482238421467232) (lf 1071953479344177200) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 123708011454621) (lf 1026943873429831776) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575611) (lf 806222407751811080) (lf 12953575611) (lf 12953575611)) (node (lf 15504023753) (lf 882795696045457416) (lf 15504023753) (lf 15504023753)) (lf 3309873)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 139654084452478) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664302850080) (lf 1112497968739041288) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1117024664419893416) (lf 891787501600555016) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 918820095555379332) (lf 3375481) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686309) (lf 5829873772398985314328) (lf 11879686309) (lf 11879686309)) (node (lf 1794255) (lf 135799216144398) (lf 1794255) (lf 1794255)) (node (lf 958563) (lf 6493947546356924235790) (lf 958563) (lf 958563))) (node (node (lf 10671546515) (lf 954870333855924252) (lf 10671546515) (lf 10671546515)) (node (lf 8855234388183685070992) (lf 7379535384781250838556) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101255881) (lf 135802840711236) (lf 15101255881) (lf 15101255881)) (node (lf 16980598971) (lf 8707745992987516633114) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080563215) (lf 1135014320561684532) (lf 2080563215) (lf 2080563215)) (node (lf 1564859) (lf 1080987068756918336) (lf 1564859) (lf 1564859)) (node (lf 7181475939) (lf 1071986461069115443) (lf 7181475939) (lf 7181475939)) (node (lf 3260685) (lf 8781532981377116962864) (lf 3260685) (lf 3260685)))) (node (node (node (lf 882795696314450053) (lf 3195211) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 11745435815) (lf 1008892088102420508) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 1112467182681440268) (lf 1613893) (lf 1613893)) (node (lf 2056427) (lf 639588121490604044) (lf 2056427) (lf 2056427))) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049777679) (lf 1080956279746527256) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465167) (lf 1112485875318915098) (lf 5436465167) (lf 5436465167)) (node (lf 1728691) (lf 891802895702867982) (lf 1728691) (lf 1728691))) (node (node (lf 10268893321) (lf 131954482855966) (lf 10268893321) (lf 10268893321)) (node (lf 134702591025317) (lf 8486529180390187106332) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867253227672) (lf 891811144321777712) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549869) (lf 1062939682751217696) (lf 16980549869) (lf 16980549869))) (node (node (lf 18144022470681) (lf 1035935129564659776) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980074653) (lf 1135039060915486792) (lf 16980074653) (lf 16980074653)) (node (lf 125909316706469) (lf 5682236760618164142088) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490073) (lf 1062957271447371844) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3162463) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824393) (lf 131953073455150) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489772093634) (lf 1112496869495832588) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9298240007368016167084) (lf 8781370831999322030092) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 720655664502898824) (lf 116561319952468) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12819226767) (lf 1135039057694261272) (lf 12819226767) (lf 12819226767)) (node (lf 184724396580936) (lf 90170691870752) (lf 184724396580936) (lf 184724396580936)) (node (lf 16712114357) (lf 891790796914212878) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008792731) (lf 1116999921246863400) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 6862999535715749363752) (lf 1466519) (lf 1466519)) (node (lf 16980385949) (lf 107757508788275) (lf 16980385949) (lf 16980385949)) (node (lf 140204511772862) (lf 8781541979780278698016) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 123705863954589) (lf 1026937276360065108) (lf 123705863954589) (lf 123705863954589)) (node (lf 1135012671294636188) (lf 1144052859924365436) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 13208400238163494748198) (lf 8707556831907562078216) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3522851))) (node (node (node (lf 7379382255801213173892) (lf 3195245) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128654538801314) (lf 1144024266179592264) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490512009) (lf 98415686975500) (lf 13490512009) (lf 13490512009)) (node (lf 132507192058031) (lf 882782498147827724) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704687641) (lf 900827138058944536) (lf 5704687641) (lf 5704687641)) (node (lf 132503030849709) (lf 9371702679952213475356) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916741) (lf 1062937480237834272) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 8781370839695903424538) (lf 2039929) (lf 2039929))) (node (node (lf 10537361549) (lf 900827139535339566) (lf 10537361549) (lf 10537361549)) (node (lf 3825541145) (lf 8264979113515059462196) (lf 3825541145) (lf 3825541145)) (node (lf 6107619359) (lf 135802974240838) (lf 6107619359) (lf 6107619359)) (node (lf 3195139) (lf 1062957275205697604) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454609) (lf 1117015865977405536) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325103) (lf 1112473779482869768) (lf 12819325103) (lf 12819325103)) (node (lf 16175128745) (lf 1071946880395362312) (lf 16175128745) (lf 16175128745)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p45817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1424095853ca2fb05f4819517b90921e6c048517988de136a8bbc59109b945d6159827ea2e7050c043c275010b02140078086a2e310dc2558501007a112a8b7c63b059e09fa8b6c049219940361a786a3201a201a118c26d06d908a61188013045145ae02e82e5018945a60d6836ca2cf15443605115898244528b2c48700fd458e13b836c901f0d3c413880e8f8b22b43e25161852a43c28afc0390459443631e910ca2bb0db402e82db0191456e310861f0b4a17c2840c4370956121401b9080a2b31e443cdc8ad0f35455e21d84a8a2ab10dc01e844ca2a704c403651519376271c3b489c2a29f1a0c87c514d802e030a8a5c7231fe1435e01390d6a2930b7c1b65147802e29ce171822094e329cc536876914e145163e1810511561ec28a1c63f0d81450614a913f84260a0a89ec63b05011fe640e87f8a277139436051398c76432244bc8970d4544de00c822aa2330b8c31d9118a26b16ac325487f90fe22b4424513385660bda3d9c4f30ad901ce45687b280e301cc0008070a26304243dac89d0f6944be01680311cf944b6109822ca25710f431e84a8a25318fc893c63d0d8144960e791238f8622ac3e8512180a6032c062511f85c643ea88ec0530066032c04047d7903a1f5a88dc6390c6e1b0288cc2850032032288bc437006e120c22651158976131c7e651138976132476f5111803e12a2887c3970505443610c82849227244c0f3891aa1fb00e487e510b887a1b02884c63b220f0a5481b5105842609f2881c213044d44060bc809f09320592842c01102d11e8e40e87a2891b12342449084a1ff14042b350fd852a02923eac88d0fa943ee31d868ca1f318ec1428021095143de31d84a8a1eb031c06490f380a6039a878c2e30c7640da877c0530196030a876c437095e00ec2e5844ca1d7014c06880c2a1d3009c86e50e7872e439631d8284a1c712cc06690e1830e027a86fc0270125437624590c0a1b7084c01150d98d2e1a2a86bc0910f321e6c45588ad0f861e440aa800700dd43560c4820aa1a70354868c2d90189433e049879911561f0c0b99084a19b009c03750cb8746059a83fc171215603ac83f47c9911a1f22864c2130509431e01b8082a18b0a4c861c2130455430685c8092a17f0a7c18d50bd892e42ee19b8335004542e67fa864ca16f42a411050b58bce11dc23150b382560734041824705f142c6395864ca15f0b8c06247f790ca1fda83dc02f20f542b625a80a4a03f12c480f50ab811200b40ba8090a15306a40d5836c9fbf08e47ef50a7805a025c7fa864a9107219444150a5895e0292851c03d089d1d6e37c875aa1431a0433d84a8a0b31be42019058a13f01b43d2c7a511561e3a84ec35706a606ea422c8450925426e4158848a13300bc84bc093212b1364849c7a3103a21423c9c89d0f2542463d3908f915a21fa846c6110a850e76195814f0739422e195839ca11315340cd8154a10f0d8c217508581d60552841d079012520ae456882aa1031404225507f82aa41f67fc8798a0f7024422190798f462074418507790be22ac42350758de63f7a412c825104e22e2408c8bb102141ce2db86c0a0e30454270850e8ebf1be43af83630a2941be0a1807ea0db050c102506b89f61b0219dc6ef06ee0cea832c4070d1521668328858a017093c1a7900b0fc1200e37283428f131e2440150698df21c643ad48539166214a833ce591cae11ac72d4805869e1c0c40290659176227a830c3810dde41823f3c8930fcd418e41188a3914a228a830c2550e06417e3f38893114d41761c086ef06521b2c19dc703067606de3fe88a0836706cc1b181b68fa707443cd88ad0fa5416e3c48824912b0ff421747bb914a1eea43cc89310f11e363c688950d451ff645987fca0b31c943af50578f1a20141a747e5914a1f9243ac8bb10e941561a7900b0f6d1ef61bf825502721f9c44987bca0a71ba41a1481f903e105a828c1430105413e2358c1a8f7f089c2e947878f0e1efa826cdfb08d637da825c3330df21c94360434386620d0a824c3eb208f1c441cd5045890e0202821c4551c1d410643a88bb0fc140fe45d8858a07b1c643ae503b9b6e36cc2358db4a07318d481bc21304fd40d61088244a06715540b24bdb974e2f6c3b38bdca063061c817c03b013d40b61fe875ea057131c25d8ee8a0530abc25a803901412206440882d913a20b27f6c03b1fd9409e163834f0fde229440444638872118a812c03b095e0282811c2a101411fc644987f08feb0bd43cd88ad0fe93fbe06180c5010201fc092840507263fba810c2cf0d151e0e049879d0f0620b4222501f8c6a12a280ec62f0951406e14e8660a0330e840d38162a02f0af480a40938112024a80ac08b015d404e16680c4a023006400982750101403e1c7842ea01b22cc44b4833915620ca805c8bb100940261338080a00f008400c85e708c5401602780aea00709bc040500188123ffe38c8ff09ffb1e647fdc8ab0f4904ee09d836c9ff322ac3e14ff78f8a22b43d34ff5910621943d04ff387c60e6e195839a9fe31be43af4fef8df609041b6422189a2032210dc21b0442008a7f6c4af08991a1637c86851fd7090c2f84fe98a2a04742a24fe786e23f96194833a9fc709cc130836c97931bcc37a8bc896eb0f8c1f28b749fc30184233441986e210627efc59d0bb9) (q (ReplayFast.packedGroup 6 0x1774369926990ee210c2d951578962197439cc73f0e72459c8ab86c0a4cf12c42e085b724cb459c2b585670e7241aa907c173241d470e41587932385498e0cd80aca4c300f42e791a6a4bf0a74050525d89a243ba92dc4cd20fd48e614b821304de48e292cc4ad0b86473a92bc635052248ca92ac799012d494e01e85cf08a1494606281db0191100e20187250eb941ce2e0907290f316cc437880c8fbf21e43ef524f85660bd2926c0c300b60db2925c6990cc5480e2659202a49303ac923c7a7248b1f1443852438f92124a920c62f0d261982282c0eb0a9a056227ec2cd2071050627e85050d8104ee0a0813aa47f20c43d18090a47b11a4837523b8f32024291cc035246f17141155235856640e2919c4ad0d32170c330523180720a8404e522f84de01f2916c26d072948ae08f8123004548a67fd80aca44f1f243d580aca1b716b486d5225802e01fa911c28f22dd488682c8690a43f179c22f521d841a439290dc44d089613f437385b90d81486680a87ad0fee0bd290bcff70165485602c8022a4271474230510f841a443a908d1c70889483e0758154a41b125404f520b88da110a904c1430109481601c92048f0f20043c38138a40f463c03e5205852a0272817c4af205d480e0219016a3bb08548ee520190ca21da8ffc813104147f6267805f056603228fdc2b3239122fe40d88bea3f3004c13f45d18b7e174436051f7833e203a8fac88f0ce547ce0758158a3e300d4133807ca3df1a8c40d839aa2eb45d480251ed804e02428f5c63b23d313342f3868aa3cf010c05651e58512437a8f1c2d9018d47861449182a3bf133423051dd8b76178c2d451db81aa0b6426880c6a3b3010c80a51d7894209fa8eac4cf00be42ba412c8250e61474e267805f019147462f48244a3131e6c8c1c02d012545e604980012029447e82c85e70d2144661378082a1b7083c3ef50cf857a401285ac19b10e2001c05650a78c4a0af433a508988f6118a83fc5e708c509c602f881c84bf097c138836ca0f7133c02f80c2a0e3010c3cc8ffb20293fbe02c843921b53fa60c68fdf8a9a226242ac85509f123061cb88bb89a24462459c20f101922c60139188915b014c7f748ab811241ea452c08d20fd227604490a68f0700bc3c1489b8dfa3fa244cc02d219d225e25c9182912712e48bc433b8d960cea443c6f520e121c6046908890d71bcc7ef45df8de6177a2f0c6f30bc1176e37985da8bbb1bcc2ee44438866110a223c433088d1116219844487330cac1cc47058dde1c12380c6ef0e011c0e37787028a1f1bd428747598de21d620adc08d02b5054e046815282b302340ac4157811a055a22bc43508ad116e21a845a82ab02340aa40b1811602c2055c08b015502ce04580b2815b022c0564459886a116220cc3e3083102460448090812b022404a40978112025a413c4d1223d207626690b48f17209c3c5481b904e206a3f4c8270fd11f0641387c08fbb22943ee4785903a1e123e5c81d0f951ebe40e87ae901722b4405400d915a003242ec86b10b9215643588548f9f21ac3e7420f9126083a437c89310e1219645988968eff22cc3bf485f916622c2421c8b310dd204e45988128fb322ec3ec4051917601423f5c8bb0fd5210643288c08f0322743c04837913a20da403c8ab100d1df6455877c907f22ac443483d9156217a351c89b0d45203644c86a289272104249480b907e124a404c8430925201e41e8492869f20341a747df90160d3a3eec809069d1f6e403834e841f1f7410747d98fb2083a3c5c7df041d1dfe3ed820e80a31e2c028400d8efe00323c2c78500191e063c0800c8efb1df40065005898a022c80251cf806e113281ec6f92079428e21b90a2a05b1be481644678872119a22fc43908bd3f8621c8fe08ebb1be43ae44f1887613c2225c43708951d8637c876081eb0cdc07a4feb8df63faa2f8c6fb0be13f9e36a8fe688cb10e42324461887211822d4c43d0b51112621b844888a310dc228444f886e113a226c4370899401e26690068a2b1bf428a51bd886e46f28b5c4d122d540e614b903897931bbc5e44fed886e3fb28e6c4f30acd472e06a888d80be133c809488b9116218e4468862a19f022486751c9851640da8e3c82b0f214716145822aa38710cc8cf8442a38309a411551bf8aaa46ea8dec03d0956141c2e88450a377166c87f51b9899a12a28b3c55322cd436e01a90daa36f09d403e50ff895643fa3e1c0eb011202443cc88ab0f8642228dac495093e159a8d9c2d1206946c63958568a35f03540d29033040e005c0778425085a03048d6c2d106d9223e432888ea3570a2c11451a98b72171c36051a78956469621b850108a1468e3a58674a1a3134486851a1856619ca8cfc0fd00d9464606d84b32321467606e9173890e45ca057c04f011610d43c887a7106a01b403780ad015e116408983f1046e46228cdc71f0505466604587910f4e01b4056812b031a080a8c7c055231d465e21282d706454656280853ca327036c259818723230a3c05151838112460a8c3c0d7230d463e02b836ca31b1814115518b8c4a19d28c4d0cd00da0dfc80550318956036c81847ef869e202445287ef05894106820824e9103220432551878966061c8c2c033013d45ee235802f22f6136a3cbc81d0f2d460e016917b22f146062559030a2ff) (ReplayFast.packedGroup 6 0x50660bd93fca82f0634284858aa82b0a2432654138a3611823f5c24f058a1fac3f05411809e116a2b4c569093215ba9a2c16f2689503e0b8828901294ffe3cd8ffb27fe0242091c123023201faa06c07f010208fc998534980664d22a05c74b0b1142e685c8096a81310ac1905407809e1162a02c6350505500e84984dca803009c02191d9015a433403683f1021e0bb411b88b0a7ff000405651b1805e024c3cd88490f3a20b424c844309be136c279858f236243729fec49b09324fee1d193f982d24fde00e8282a7eb012422c53f3a136110a975c02f01211ec6098816f01d604143d88ffb1ff24baa906c033241a44829f8c3a302d14fbe3f3880ca69312d49a453ed89a244829f5c23904a5199e301822a8cbf197c24d8666a7d301a483053e7821e071409c471b8e361c7425453e587e61d629f1c00f003208ba9f0c2e70356031a096c195025a07429efc47f00b2496a9eec46b09b14f6e21b84ab09514f6625981870acd4f5e21984710f054f5631d91c8a7a71b2c38153d180be133c062503d880e1a0c81e43e98ece0fa420d53cf8cfa1d829e6c84b09b54f2e25f84db271e40529e4c62f0cc54f1e2f9800f08c54de6045819b0a9a4de405653c581b6028a9dac79d0f3620b49da8444a78700f410985cb23814f06245864aa77f211c4494837906e224a9dec2a101494eee3a58bd0a773201c43e864ca04700e481153b7a72e08aa9dac0490f2220d4036806f08b64ece1bf92fea7631f9c3ff53ab849e4eac2d951db8d2e476a8d7c17d235d4ebe0be93ad8aaa159a9d5c8430fc54ea62538566a74f00a48a953a58b1e15929d1d38909b14e862aa8168a73f051409e836ca73b48a43c7539b834a080a9ccc6f70c314e5e106800ca72b1e043ce5393807a172c2285391a452211a9c7c7af10a14e364038846a717063c05653898f2e21429c3c04925a3009c9684837906e212a9c2d09301214e0e0138ff58c963fd40495381a126024a3f9cffb0fe54dfe20281b8a6fb13240cb80b09037206c43d537b802e020a9bcc7af10894dde1cb93758c764a528fad1f510114dce9218158a6e3032c92f536f8b8612047f6536b819e4daa9b6c3eb204d4dae14782cd0142031424d801904fd4da64158444a6cf013c26280aca6cb144c230536390220e6a9b0c24726bf121c0425259890a49629aed0ef080a44829adc2bd01614d6623e88ad899e016423188ad08c14cf6019933ca02f132c80b53578966060404f535586ee1c028b2c0cb00a600cc8b2533b80664cea9a9c56b0ace1b8c38d86c0a6a311ec92d534f88d2496a9a6c7891fc94d2e7fd9033031a479a397c85f0e5d4d2606c82a901414d1e31f8140a3c7033c8f152eb80864baa9a2c0290086454c3c8878f0f8a3fec97553438a0211d422553418b9608b299fc28f01494cf606c933b851e028299cc03b095e1404240844aa66f131c33953358bc6455a999c4b10cc14c7e029931ea2c7098c8b15331828e04fc1b6532f890e014c03f8081028e04fc131914906da06bc060532d8baa19c2452c191114946b606191ad01894cae22089bca6530074074822d0672040a993c69b0c414c9604887991ff24c8e0759310a64303248a4c2db229146b620291aca01300d402980d320114c7e0699012a63b1e4498dc79b23d94c6694586c08ff71fec7f253178c4a19ca98ac1910a9a2292989c35303694c460c8930f8a9a0552986c1752617189444e52d182ea4b42984c4c108b54c1e17390f4a60b016c02e836ca6070ea40b55169835e45a2980d2a109514b469688090a5ff08e4820886aa5fb01fc97e8082a247448c0e852fd84ea038a97dc01904594be682b87e104a94bde3ea87aaa5eb170c22452f3806a01fc041826701c54bc6031836ca5df1e64976cffb25b3132496c52eb831e123624680aca5d303ac08252e7a5a61e9a972c04f098a4b62971c7070c394b8602784c5031e05c496fc0ad1ffa024296ec6250c95471610991c4a5b7189432452d9832e02b2513c131144d4b5e021806ca5ab4a9404852d38f3642aa968c79d0f26454a967c27f050608fc966c3ff05d14b0e25a92c2a59709fc00980a4a59300cc06b809ea58f179c30d52c5896a0abc01c80a4a5870a7405252c1819a4afe14e80a2a57b17ac23252bb843216a295cc50909e6150244cc19b11314ade9519004810f0374043522f806a48ba95ad0a9040d4ace164827ea56313240cd80b0a55f415c3db8138a55b0344268916b215243aa955c0d100a642be26890aea553153490752a78b36080a869c4d121a547c60a191f0a54b41e422252a38f4e1e6c04952a18c6618c4360529f81d605cc438529d831a40ca94dc7a310894a66319863102814a5e8b386c10c6612a293fc4d10d2618bc2e2927ea52b0b8c14252938b561112948c80b10c14a3e2cd9276a51b13cc28884f0a51715641d58168a513091c037528785221982940c4ad2501498e2649262a50b13248ec5283803a08aa940c5cf22a949fe8ee9156a4fb0a5c115527ba1be456486652798c6a0a4413f527780be133c06a907b018a0b44854842d028a082a93ac2870125499625885cd0b7a4992939c1a5019149c62ab86c0a3b703548ed82d922d606ac0d490a91fc610b4191526f85c640e2936c049004e1e643ce88330f2620b422d916d088a110c935c59d0472))) (q (ReplayFast.packedGroup 6 0x54947aa420194ba3efc1008ed9097e136c424884710961e6c7fd879321563d549548e13004e47b4021816d015a01b40c6812b0856166c10252a9a1563d54a8780dd23060a1c215831b0566401423f8fb884033efc10080d52a6d08067df82011eaa548c26d9435097a3ee47e282d927a108067df95390b1e080470980530976135c42487c525520b340604201aa72163c52e8fbf2a1e009c26f8849108e1e6c41e91ed012605b41438201031a07ac0d2831b1e3e0b642a684bb1f8a16243a58fc6840314d42158200aa733efca9c80272a5e137c424884b0f361e4c8f6953b025601b40248fb920f606940b98f1eaa7705b4215820aaa733efca948fbf1c2612ec26b88490f8a050c0299539255306340d292a91e3d54e6104830701814e369c684d69ad700cc029808094bb3efc6b58f5514ba54e40678ed9097e136ca92c0cf1db2212c3c99524aa7335ac7df8e812a6f12ec7aa9535aa46136aa93d5271ea954ce0258193015929766b58f5514ba3efc53a95318b2e3f1a6b5ca5d1ad63a0406d952f14e94e769ce806c9ad729747df8d6b2a5229d2a97cfbf2a5316447e34d6b9f7e0c6406a80dd1db2384c25f8d678086009c26d8849108e212c3cd8ffb0f2647b4056806d02da0634095820494bb3efca878d6b1ace163c34b8fc5097a137c424884710961e6c7fd879314ba3b64a94952f1eaa036c06e8e811c26500486f552f9db2549ca92c0d92a4a384aa94c58f09be212c3c988471ff621243cd8fc5097a54a470980432a5e4e9c7aa552f80864054159952f1d02009c04982872a5554be147952b88560c6aa94c58f09be211c7fd88490f360214a9481431ea954a6a95804125b129762c78fbf09be21243cd950f0b363d54a948a5d1c26014ca95c0810066549a52ec58f1f7e137c424879b0b363d54a94869714ba29aca958a3b23da062c7404a5d8b1e3efc26f88490f36166c7aa9529108e20cc34b8fc5097a0c1c52e93d11f72012422d866f14fe54b61fe8760aa573f1c7e281c1149251f4a905529819e549e8558e80a3af0a948eb552580864e9aa91d2d3109154863a58a7ea26f003c89b551f8f5a223c33a551d8986536aa8dc0352389546602c8462aa2f09f4a8ac01d02d1544e25f804309b654469c4806eaa1f09a47bf54a9a1561e6c2cb94a8aa1b11bc449938922d9542e449950990961e4c9d350d588564352a83c4b3030246120d1c0ef03460592a82c293206d540e02f925aaa030ab431a94dea9ff17342de86c0a9fb0ab433283b9045153ee267884f108e223c41e85890b0a063428480c908ce0acc2ea8676a9f303240f480c4a9ef12ec26e54f58976136aa79c037089d53c619583ed101d53be11c94ed8b3a177a86cc4d105b24362a75c4bd09b953a61d18280a22315641d39110a6d70a5c89f48798c4a18b443c51f98b8a12d41579240a3af033c16691f90142003c00991d7018947e61668495093647e49b552bf896a4afaa73c02b08e2110aa06d12126bb4d74a0654e5805e110aa71c4810a025202900c59d0c52480483a54e181aa0b54168939f21520822a6fc21307460a0aa6ec4b1094e19442b654db8092116aa6cc72b0c91535e1448092a9ab459c2b251cd82da4732a69c28921b953462e2865ea99f41f4048515588ee4552a66c01d01de511c0dc52bd80c64af2978c06125e1532e257844aa98300b4a6054c98b2a16447b154c7881205aa9d6c18127590e4e03b83930291531685a8798a9871d2c33854c1812252fe25c9454a97b010c25f806d279b1e4c9e654bb91521c0aa5cc04325a152de25990fca7474e8c03654b5a71e1372a59c04908da01b2a58c04720ad52be1348228a95b093c82f8702a9571e6c93a54a99092137284ad0950121529e31d91b9887246e2a52c2491009528e07e9466a94305c4975549f80be133c230521f899a487aa4ec7032937210c4505111a22205a2a4cc4750891525e23884d8a5f7003c97d5495897a136aa49c4ab08a152462c984dca91f166c9ec548d898a501aa45c0490ef9522625f84d8a90f066c8f354858072520e14a80a0a90312ac224547f8966061c051547d88121d82a3dc4b328f3062c05254778dde0e0c08787dca8eb174401e8450a8e7010c9ce806ea89703ac016944b02b151c66349471187612ec05654719882066c61d546f83120f6aa36c14301c151ae908806ca8d304640dd411b80564844a3341178236045c011546788e200ac0365465805e024aa31c4bf2029427e021909f202951860218049192d517e64680431811517616e82e106d9516e16e82e10275516600c918f05c209faa2bc84709b542d67fc8ffb099242d2426c7c9109951563cd884909b54d8e9b1889ea8a716dc8b352d5805e4b52a28c1210045513e19a821922cd51362f1868aa8971f243cf8096a8931bac1a140ab808602aaa23c40508024392a22c50322cd510e25f80b08167013c26280b2a883066c76b543f897e136aa1ed09b09b550ee0188442a873136c01893f2a6ab1b2c9aa5437805e420c22154358972136aa19c6fb0df21a1aa18c04300dd50be2538499014a004c141542d80c2118aa15c04327951e0e2198782a853128c1af80652175509e0759422a84b3fec8025423a48e4ac2a10cca1200a3602a0fd18f0105117628a845d0a89507631284bd100d506e02192290f31) (q (ReplayFast.packedGroup 6 0xb4045832f065a1df40218c30aba3489c63b94fd897e52a2a48c79b109252426d2c471186346746184d9f897e3692698d5d11b3e029c69882eb0c6a40e49b583ff05d208fc25885c529f944c6898879ca39b53948e692eaabab10cc45555d1897e57443cd88491b4b13742c88da4aba3489c8f08c76ab9712fc219808b065e0cb402184710056136c3c28850a44f489c0148031186242046b752279b2212fc197832b2ba205b4ae58181030e3354683818f244e054aae5c043186200ccae5947aaba3572cae880432ba957466c895cb214a35bc21984bf01160cbc196877d108e5744aeacc310066574e25980a4aba311c426d50a580764292ae7c32f065204c408151cf88f2473aae6c03d2685572e1498d30ab930124a3355c7897211bca6d55c58aaa060c2b6501982f6406212fc13b04be0212ae1c28d073e0b2c13e55c1873e0a02adfd331010541be02980d120dd4d76424943ea41b014c019809f241a12549ae55bdaa6256ee4269322ab73228c40a52eda5da211aadbc02104fd56d60b2849f018556ce066829d28fd46660219198ab6312c42b355af8f36024442595ad8f26528e02494a2ab5705cc04853338c6a4ccaad4c05f26a1569e3cd88492a61569602192d8ab471524457c78d115e1cc2885c43b22154c8e0b79322ab430abc332559f819e4342acec48121d9566e09892e982de4ba29a3d2e725b144ae21b84a922564d1aaccc63b0d2e4082acbd00722dd56563cd88491125564e28b8460ab231a2c34484090c723fc2ac7c55502fa46eaac6c049274d562e2e194e2ab1312b423485c30899561e256847525e9561631a827ea4a712b4929534389564d0a9d6c4b32759560e143827ea80f11b4a0348bf80761404a654759899202b238bc05301a64342347c3ef0e2e0e6c45f87588d131a3c2508688836f55dc0db9354ab031d8482c83fd07b54f5616793d4aaff1c44398557d8d8e55ee1c08700aaf304940dd425580d20952abbc6cb1fc955d60b98ea6aae7099c1155571880e1d82ab7c4bf2837506c8f6556d8ffa3f92ab5c7012ad31cc442f88a0aa3f132ca8f5563880e3ffa98ec02700864c74037421f870e1ba410f83428223012c02687dc81db044408780ed091202b2ab0c7450cc554a62c784dca0c7418c20b53ed91c6008a880c1a502f2440404f8017092a030a091c0810246458a996c17503a5222e33b888b0b0946363d788668167066c4388ff7016508067df932d0402211ca9442019f7e080474093ed1db24cb48c695611ff6558c3cd88492a5354a426e5563a2f255247bf42018402384ca2cc0332a751fce05887f305ed4fb6ab082011c264fb47df918d28b23d5499694a98b2652a2a2cc2011c26558426890eb031a06947ef8f1ea65b080470984bf09723b649968fb8a31b55848c694591db14fb674082e327d9516614390f11efd46361439561231a0acc31d90371efd46368c694591d0146367df84bf050e55841008e131efe084c31d94df05063c7c1cb945b231a3d540c7817101621e9c3cd87c50122000c0a9545b806a0cf41358226a8b308047098033050e51ea8c6c2011c2635b46b495610c765164109827f006a516c137918d0105552e17a837905ed54ee14c947aa69f0604052407d80fe184c03e4201840254ec74080271f7e4d3c7dc889308de2124ab1879b1efe3b64ab3869aa69f54ec7408fbf004e5584aa58ed900be4d3c7bf95272acf024cab2c28721e1552e7df82011f3a12fc7e385912a961372ab1cfbf097e08047ce84db2a973dfc4238ffb2a955586100869aaabf09742f59034aabb15549f8555b8e861b02865c5550306432aaacc0910f323fe40758152aaaf0db48a4839f04f952c60d2917c81db03b40878154808b0114a58549da93a16c2aaac8a10e05554e02f8022aaa308bc3038226aa9f05d47aa554d867a09b4113554ba40647647e295498566551e31d9504aa8b0acc8845221a4424392aa1c4c9290d550614c80a2aa7f0a64052553d894a1a42a9dc4b31efe51e601c82ab28f154e623793a6aa6f1a0c34d55318b26137aa88c04908de5442a97c4cf00be41ec230818d0a12161aa88d5111125549e3cd884929e9543e0988070a953548c26e532da65a3efc06880cb295153ee31d8690a9533d542c98e8121561e6c42494f6a65b017c2678d691ada4f4483d840508fa1184231851304860db49988d6b84ee0212100d32d040211a47df950f29f63ee425c846f1c26034c8b98d6b1f8e3d54a548e80a9f73efc1008469265a017c25d84cf08c61754a9786971f8a3f1c3a584dd2697017c42794fb111e1244338532d84023efc76c934b1c261a5ca97932caa3f547c80a532d88de3ee425f84dd1f8e3f1402184691092213c423879b111e3fec056901505664b647aa95272a62066c3a58f1f29d21284311932d08c554c60c6801722fa066c78f5527850e0a3c86f8e80a6973efc76c84bf22a64d2c424879b040211a4a8795252a4d4d2e10084691f7e543c26e934b1eaa549606e9208a69754c47df533b80b202028a9c0d922a548c61d4827ca2a712cc99d4a5d89360a0a100c2011d023efc52e80db030a48c47bf4a5d854a062c7aa8a5d002200940198e1322a612cc0515153819e3b6425f8043268a454c78f934b0f1d1e9602191e70f4a454a954c0db28fd297604e80db29ea) (ReplayFast.packedGroup 6 0x58aea81805f099e1184231962d0baa144cb198de5052a00e4109962b2c3958ce31284bd0b2653dc427934b111e1d2c33982b31c02587602f8439052a00e4109961d004558b6289962cac630a5401c8213228209b41d5822b2c5f1724360562d80be10e46ff82950072084c011961d2c5755348a4562981ce36ec6dc8dad2c374f4425e86250566586ab13c4692c475884b1184bd099e503402f84630baa394c2c994f7269658963a58e6eac47133ca0695031cda588602f84cf08c21444289940d08c617ac01a826f1fde020c07a814722d2452487a561f8306059a0b0c2e321ca43d40b09447036958768e9827d080205840da540d80a6032c019940c97cb12cc5f2561b8ce65334a7b5619a88a159c3a19166a88b15aca228568ac2f014c01a90baac2b4c8c798561385aa031c1fd8320a5070044941550f99f2543c611561180824a2489b560f8b22387ab06c42b07bd582e24c84a70cc5582602e91acac0f035402f907b035246b2b02c6fb0dfa017c2335603834a059a32fc4b10cbe53743325079812e41e42215601897a12e470e55ff8d723fc2afec2a7266557ee0179381a702136a943c635250d57e625e84b91ebd57de238846b1bd53db62c88f6cabeb1bec233529789624a5aaf9c4c327e92f8e5f19530abd34c8c6ee55e1897653462a68806a4e30ce48a6c131274e001c0814d218d32534265ac2652bc1322e31a82cd29d122b6198833307b91e0619b833302d10d3665b846908d622b4782434b88d6136a12fc46b2869014614d825f00a23264028825f0e8a12c401784bb06962fd423895290b5657a21a5c05104be322a1a2c17d034a45348194051a44e014469041c58ab249c2028c1c5037a489c2d5825f069a0d14197834b065a0ca4017843301121e0425d952908e211ac65a95f30f321e743be87b500a21edc09c81730205564e2cd9266838b489c0e28d218b8a349a0e2c5ab04be0d341a2832f06960cac1968329005e10cc04487811a421e643ce879b1ff21df43da882d10921114238846b00a232d43db81730206054c0ac8139038a122426e4d21805e024465a81712be932d62e28cb48f0316ac3a284b1005e02240c185552b8a1e042b584f30082163c223882d1096137c234846b0c6a540486594e91a4202fcac955f58b8a336aaf9c02f2b5557c611783b90cc957be04895ed8f362124a7bc59329ed426e84d84de9b4b18d46d255eb803a058a913c4b1244d57a631a8664abcf12642538664abcb500c04855e3802a008411355e1867a08a2ae7c49d00454936854924cab0313ec2b655778dfa04941b6415f87ae057c1ef53998df64e62ab0c17525a9537e1409059104d533641f8846a99705cc0a951a3898e468aa3cc74b1531512e017846b17c650d2645d23919154de62649378a437120490d5449a0d256028bcc4bf22f150a6a6681b2823711c408d48998a9a2262a08c1732895501e01495cea7f71314a0341b786ee06da9f0c6c70e051ec601487b0a7a70d74a14478b865a1e2a107c32d041d1f6619687d88eff0cb43bf433b86520cea9e1c3772aed44060669100a6d71314a0852bb8526537a8f1c28b278547761bb93d29b3f13449f04d5189a2478a440c881088930c62599478981b18d49b54c078076532a5f4c63d25751ece1c494488c6f18dc8ee4781805e10cc197832d0efa3544414816d0f66111a12fc25f053618d40178433292212c43a286650cc617143498c3117d21e046034be9981a572c6a1425fa9220a6c31a832f065612c43a286630d2630c4265825f17d20af40cd854d256233167fb815a97d30cbc1958d431aa6066c2a6859102b6213642684dc84bf00bca48829b0c6a12c43a286630cca16ac3498c311b3e17042db860504be0c9c5f48cc522ce060c9fd4d9f8866022c197832d009e1df46cf88291a8611ac222552997c6136aa48c29b237318d434c8ccb896255825f2c55523712f8e84d84448adf5314975425f84be2f8c25f856f02da060c9759491195915be3a284b1097e2f940ba90ab19961e6c27988492a5215ba5f2c745096212fc017832717ca32b42aa95c50ad613cc28184fb0b1e4a8426e88490f3620ac0498447050e16ac3324be380b20c9caef8be30962166c3a281890ade15ac281849f094e0a6c8b384630b4a1992aefc17b0962166c3a285550ad557762aa817d0ad5576e395856cabaf069c86551318aaa13cc2cd8566999700bc197832922624baa12fd5d71a86097c6658beba53e05cc3e4879f25d5097e5f583270aaa577415982c90596576c3d3879b25d642ac0b68cf70346037412f55dd852218d4a7455db899202c4aecc18d2195575e21c95d7096e133461895d9057a1e9c05892b1031a432c66555d7a03e1554aeb95d919961e9c95855d98f8a4a7c69395011995575e15990391a4d57462ca874b0b1555ce20a82f6a8af0fe417453958e8a5712913c6350e8a1992832c26f0109367e045832f065a367a6d2c3a327ee058a3c0c08b065e0cb402192030f021ea26cfc7810f52405a6c8c2cf064135be16794e89aa30cbc196802f272a4baa698d0650d0d341e01a9572884b069c2128206986330c46c84cd58f3e42aa618d22718ee00b4ae88d07186235bc6cf88490f3602440b68173237e3352618d5d11a0e34c46a884bf1b4a515c6988d512ba2341c219922718ee)))) (q (q (ReplayFast.packedGroup 6 0x1ac41b5815ca1df5164906415d80a60a5410992050142125424b90ef0046057407a520d82be44742198c7518ca12e41a5884f108e223c629912118fa1894a688c432c560acc8d18c80a243134437c86fb0c530b8ca7d415f82be18a473a91211ee518a60af862922425914243920cac8b00cc0658495281b0a64050520d9a525032692c08d0a9a4a44b1c462982be39a40af8c691a4a00d40298629090e400a314c15f1d0e31a472d920d00a6130488c8079028e04fc31496451c9559fe1e6822ca23300d42439118a41b057c74780cb1b1a121c9065165ac4e135a890d1652242014c0658033028e04fc16f967ea24344842509106acff0b6c1b682952cfd5a3e0778022ad1b417c380568b882a165c0ea568986620cd411656439eee3c04a9886252c8559fe85e80a082bf02ec0af80cb090e59fc26896878d3629e2b42c48728195a0e25e84b91fa159fe01980cb00a6503446e90baacdf014c539415f82be59bc735426b8baa59d212dc26b04b60db2b3dcc5722d25344722415facde394cb37815f09720d2c423967b05c639b431282df05b6313c2198487266259fc3129682acff02e46b5967cacf702ec0af84b9069659bcb3f8e6d0c4a211c219967b2d075344b40d0cb1c8559ee25c834b109220ac7368625108e20cc427888f00a610cc01884450b565a04b3e821704c659ec1225681890e1c2413b9326acfb313cb3e9169011a390ab3fc15f09720d2c424966f0c76313c3e2848702464c8c721567d989e45a4af08e42acf717542bec45b08ae19c4002857d283959e631294d0acef415c3f08252acdf057c13780350176084c25c834b109220ac018966eaceb1a6c30d512f82320db20afc15f225e399ab39c4872b7d44be0af80bb2cd644bc7455671a9a23922897d49504262124415826f006a10fc897966f888a16ac149822aacdb5784423566b852643c2b11c6251101057e23f815f2c4559a609281b4a34346848e95667a292474a8fec18d23f9599642394f69a4b11f4b1040bb8176349488e9663ac0a309c2368d7eac0b11c42358c1ea23b133cb024d2581761bdc35786a506ca0dac37d8469087e349463680cb223a09bc2e98617096646140c0869b036a4972692c6fd0df611a4029846508d6319488e826f1a4959862368f84acbf50bc783412389a20b8c87a8053035e06b48b183a3050a004c10b8122869b13742cb8e1e817702ec1a68c692cba308c2368d7b0872017c85d80391a51597602980cb006642f4b2cc18b23090d36234847108d60d345f78c1b0872017c85d803918110d360af8c61223a09bc691415f80a610e4b0b90bb0066313a05dc15f069a02ecb2c964ca77318949dc565b9f9611b471056599862595e7c2846d1bf548761cb921ca59712cc0c5829925955956259818121f9594e00b84b3030240cc05a809eaca3381c2368fa2ac9f12cc9a7564d9b6e11b474340bb88d202ec065920d83164832b25c08d0a9a490ab24cf8f1e0e213479e5647842e4742b20c2e705ca4cc205dc46902be0d34b208e751d1e396c02984c10176392c3148e68ac5f10542ca81d28c5315340c8808d18ce31ac219803504de020c095803102de03ac99187c70f923fe43da84930fa2041408186270c52073c27b84f50d46104c9a640bb869a11a405d561d802643920b0c05309a20b8c31d822104fe06b40d78013042e458c091d61d010502ee1d18e751cb6014c2aa8183219605a474981ad035e004400e84150246458c05d808302c2051c748869b0ec210bcb175645a29258ae109962aabef1344afb56419d0e44741378f84ac4f5074423423184ba08c2afbd40d04de589a1a6c46b08e2057c21f8433069a40ecafb8e1b097653dc423942f1bb602342a694d1283a188c70e82e3220e37e2addc4b3265f06042aa856c869b057cb2080cb006611a4a0684d1096e4474137932f069921363129636869b11ac1a68f5d1e4e164c4269322869b11acadd86251e7610cc1a694f72c87534442355bb9ebe3ca4add94f6a65f00cc065932eac8311ac0af8469087e419ca7b88490f8a59049918e48ac83014c733803504de084c041813f028e4524b15c3a3052609f2b13c053006a020c13780532c3a0b942f4c5e9206958760a3933122d24c1a0afd6272c56057c267846900be118c2f284612a0610e4b0e942f1c4210cc2598f2d1ec63f5c26396370c4612a48b3850303165864098816f0a461a6c556563f8f8a4c8a8a2c131264605bc0759144ac7b10547ec563b8b2a3ebab18c08d2c6158e60c8854d0b0d5876267846900be118c2f284612a06144c288961d1f1e50bc79e84c70c4a10cc7839637811a153442287cb264550be14c83a302fe4ff4a179085014958d67fc9322ac67204c3ed56318a9a47d2b17c74b175558b60c087f98aaa059a0afc4cf08d2017c23185e50baa1184a8180e71d1e39d4748907b27a2189409282b305be452428881b5098e19cc4448891211e1fe4734826d02be0a1c95d833d0c7e58bc114415f8c9a0bdc395840b05260cf40af562bac4e11a4267940d2c4239a2b14c6710e963a4aa68c08d29a1589e267846900be118c2ea950308e2589cb159628ac3b017c21c82950072084cb0e8023229209b411585c90d8203d431f9630ac5711c4267846900be118c2ea95032c5637bc71384bd0b2653dc9a5874b1c51) (q (ReplayFast.packedGroup 6 0x53446eb9531109220ac8478df5007212cc2aa8181014a50ec14384f32bb619327d2c7551f4a56a482091611e6d410625d866922c254c4806cf7100562124415844510961e4c42388330092536cae4806f026f21ac11c813720813e963aa91611be92b463aa900d1e963824b518fa52a62133c02f8fb1097a2124423882b107a539c279847b08c2164c28496391e2a4eb4291869b02622b42b51c7551e961d4c704567d832215342c4500d8eaa3d2c704900d274b56a47d2500d89724034a4b85971f6549ae02484b900562124423884b105620cc3c994e7088a536c935806e8eab30c4b3e96a3274a1d547a084bd0c4a5254427888f2d4e3cec02f84cf08f6118c2ea86710e963d0ab53c02b1e825254424882b088a539c42385ab09e620cc2598cdd19c25444a8e82470baa2fa4b3a869b0c321c1c29991670316159a3aac7552b523cea3aac66919b6337c015889309725444424884f108e212c125824910562104419879329ce11149fa94db2b9216bc2d684e1022621ac43b887b10ea2194407889f0eaa1c0c7a18591081e1deab51d3a518623cfab50c02b2a214e969d29530ad3b0a1c85853a5ad3a5a844238849211e1f14415884f111e212c3c988510fae5a8cb3e94e709e610cc09893a700e20014267805f096611ec9a884630baa5a9c25e8625283a19cc2a382b305da0bc48e9864d031a1cac9d281d4ad4f4c8ca178f0aad4759f4b4e884910961e4c3e281312b924c8ca178f04ad435a74b3e95312d42133c02f96a3097a11ec23185d50b264d2cb52c74b1f295a86425879302625a82b51d5a91f255a86ae48f86ad3f542ca8852ff80924bfab4ed5312cfa5a6e0158849105611142d5884b0f2604c4a858070ad330924906567dacfa5a566188de4acfb30c4b3e84df0b2e3802b3ec0311092213c3e2882b1082110c279967d1bfe5a5439585931c025a5e20a874b0ef15a5625995c526463752b45c5e708cd59f6171863b259559ee312864cace316ac861550b848e430e01c8295218549a607b877ca41b167493485dc825f057405d812f223a2fcc625875318c940360249508825f05748068db11caa02ec09784cf1ce61d4e02495092a6104be0ae900d1b6200ac72a812f01ce02ec9068e79097a189426d8849109620ac3c984450b5a5a5425e84db109e223c62c8c55018a0acc33986750baa1d4c8448e728ea700ac25e84db109220ac22294e70da6212c3c98847106654449fa95c90bb213840898137049e1f8482b87530f194836806815d1b62316462a812f01ce02ec334916b05c64f4406290f51ce6010425c920d09b64bfe25c802b1092211c425882b10661e4ca73844529b64fd403786d304721384900520d8cd212e401584332a22224c4248847105620ccb3d844529b60dbc97f500da01a394c806815d017636bc9068e6d292a212c3c9950b099e5634733550ba01a02ec097815d1b5e4834736949510961e4c07396951cda5254424884f111e12f4015882b088a16ac42386250866031406182b305b659f433985d52a164224733550b80565a5a906c15d017636bc07384d105c64f440628e670082542a806c12f02ba039c05d966b241a31146d68c491cbe00ac25e8625292a212442788471056223c41994e7088a1b4c2d69671056619cc33a96992d16133c8068e58ad3304bcb35920d1cbe189425e80bb02ba36b4a4a884f111e039cb3882b30ce6311c02d805f22925a6472c568bacd6483472f80bb02ba36b4a4a884f111e04bc25e862501ce59c415986730baa10cc42382db01865a2cb4c90891cb15a662ea802b1cbe5254424882b088a16acb4bd511048e5a4e38496918d361862b45cc4722d259147205671a92a2124415802b088a16ac4258793052640dcb0884a101894836b35812f02ba039c05d920d2d220b7c16d96930c4a5a2c2679670ad1702ec906969102ba039c097966b05660b7c16d9693292a212c3c9884f2d2a12f4312888f0ce61754844968aace352544258793108e12f42509670a01b54449fa85d90ea21d5c286824b09c24032b38c433257604c4ae49670ad17057407380c3031a02ecb35920d2d220b7c16d9693292a21443eb884b0f2604c4ae4968b1d195a4eb49805f099e41eca98969318f2084c424882b05264a4c23d957708c15a46906966b02ba039c05d93d12d22212c3c994fb2d2b01049d35693ad22212c3c9958d1d155a4644994951d154836b35812f02ba039c05d843317de36ec25e8625292a2124423882b241a084c16d82932d225a4c061805b25264522b49c12f02ba36ec31280bb08664a4cb49569189424aecb48529384da0cf4aa68229004a4a4ab49cbef22d236acb22c08d2bc148366dd80e729f6591490690f4ac8b017402d9495109220ac4238625097a10ccb49800f2c895a4e0d79691a9a236aab22c031088a16ac5f790ef06d953ee062920d89425412902c86510ee21aa0afc875113e1c0a097c15d1b7239dc72e8c6f18e6039c05d815f1d2a525442887d7025e3a2483d818d02625a2c74b50ef84261ac6149833d045d04be0159495109220ac22284430da6212c3c988471066213c44784bd2b92536c9fa85d70bb216cc09b812f09c221b4439880f10f21e3415d87510ce9057e268815d1b72397407380bb05c603149e880412a163a220aec15f21de31b469680330196) (ReplayFast.packedGroup 6 0x211c415888f29a22fc4a738e450baa13cc33982b321cd316673b8c551cf21894731859b005610cc26d95111092211c123882b29a2539c2228e4509e616ac0d2817d0aaa45f4b018569077a4a0a62acc552b5239ca62ac6690b3600ac73b8c5918aa10cc26d951125fe2124423884b048e534441587931cc63914a7384452b9206940be917d09e616ac0958569040a004400e83c50459167e6b592ac82bb02d4022815d0b3e12ec00b94b100be01042cd802b09b62124423884b105620cc3c994e7088a01bc369824926ee31446268e671c864fd404684e10a9a4944b5153778056136c4258793109220ac22285ab05265842928c62524a121e688d8d308b3f167c25d843309b6211c43c8e6d0c4a53447219089834a432a43cc4db108e212441594e709e63134628859b086619a4ad48e6725fe534472182e321cd167e25d859b0056136c424884f1056223c22285ab211221e4159859f0c4a19cc2ea8bf124a206940be85550f02068cb01917d07fe09ec94182470462544463252518866136c42394d126ee39222cfc02b109220ac22285ab0b3631f463c859f1c9e06949dd459f98ee31ec63c8c7d109220aca7384f3108e10cca6892ff1d160b7c16d84cf08f64e7c23085450a26167a43cc4db109220aca7384f3108e166c21990e724a21894a688c4118864ddc72484cf08f64f448e9846108c607840d581a910f14dde21984db108e5344424882b29ce13cc42587931066213c420888f005654449fa95c90a1204ac29f86ff1ca216448d1874b05e21dea928c8491056539c27990e7108e10cc72794d10c465412873c1a502fa46d4064508989b6212441594e709e6211c41987c505c613442cd8221018a49440c681ab034a07842b490892b5239242a680eb02b6084c873508980924fd422d85090baa14f429f860f1ffe1a225f8c4cf211121e628885eb08ba167e384836c82bb31cc637815d002e017ca588e891c9a02342a684bb005610cc26d8849108e20ac405883324d6539c222859f27ea1b4c285887882bb39ac01584bb09b6212441584450b56539c369884718de31cc6388c750b3610cc27a815d1d2a2fc49bb912d29a239349ddc17d0aaa068cb01917d04f6004400e928322920e1c11753778da631bc63981a51c9a5344896c62b10f12fc6424882b29ce13d401584450da613cc4238833097631bc639843317e203248e991b51d1205f4024845b1c9a167443c94d097e321243e28847031a069472694d10a9a03ac311815b072e43220aec4bb09b619a493595a91d1102d60ae80b51b5d1ac61d783bb041518a631d9220816b05746dc8bef17e6011421984bb016a18a400b805d296236ac046854d0d624e7c6cf8dbb283a211c26b8bed8b2236f2358c62900ba016c022815d1b7202d42cd8bef17e61ac4854836d0412367c1fe8dbb1b7a1a6c2c893ba8d6305740228db90c52005ca588dab0a9a023402f805d00b602d42cd84330d6236eca0e88290e1209b40188bec8d63017c6da8041003212ec26883451b56153407586b1105220b47fc88331096116426b857926ee056a358c019001e00c422285ab0d6118a6022815d1b7202d42cd8bef17e642bc6dd86250c522fc40a2813d22912fc6022815d0b3636e405a90af1b7618943148bf1225a4c860c48202a25b2fbc5f990b7835245225f8c04502ba166c6dc80b5215e36ec312862905660d5c1aa826d0e1242dca1d8bf109e611ec2a250b7905e223c8d18dbc97e3011485780310b362fb6a1d844509e616ac29f85150d7617c4b484629897610cc06280c1031a06946d5808d0a9a03aca68849310521f24a1d815509e605b48da40b5806212ec5f68bf10866136c424884710a220ac419943b088a1b4c27a8629002e010402f80b522fa36d46d5845b011a15340758785283a08ecb5146298976136c424882b287613cc2cd8bef17e618a40f681e1028a04f48da93208c5300c425d84db109220ac22285ab287613cc423859b17de2fcc21986291b761894a688dab034a05f42aa81a32c0645f42b48205075200441e28231225918a625d84db108e20cc5f78bf30c520b8c85b825d2d5317a485b4629ab5236d4268835706a61c2429f85090a2a115c35b85d51fe218a2b2fc3df04f60f620aec15d008a166c0a180d10312080c1058429035206ac0a180d1090e0214627964384c6121c8b195771f4b1bdc2a1415d81760112097cd9f22d604ec91740bb81a2014c0a1922e808b02ec0ae812f1f4a01146188f728ff75a741414045808a30c479e440d8e5615a2022d6431862349c695965f026200ac8a2932302de13dc3e391250f261ed4209840d274e453402287faa24b06448929322ad4f0e9436056a3886620cc403920108b55a761cb8158ad3718942618806acab1894261880a918306344605643acaa590c2638e22acab37ec6f684332c86388c71086252caa592e6ee964b2bd1590e8b08dfa9f4b04bc0ae80e71cb63e9473a8e911d261a6c20a874b14de54b454c504188f65a1a7d2c12f15a359ac73447558c764aea097c15d017604bc25d875515a23e948208f37086650bcb2150418eaa2b447d290412d363d34312803909b610cc4248847211e20aca6894e71dea13ccaed569b89b62b443aa8fa52d364102aedc4b303021554052969d0ad941062198de71c1612f43129531108e))) (q (q (ReplayFast.packedGroup 6 0x48cb569683005e136c424879b01225accad781732d5e3c9aad7c4db109220aca72802f2b5d5ace0b98ddf2d5f0694b0156ad808a5594b18c4bb2bf54d860228123011e039c9b0963123aa3e4cb268f3eac6352fcb4196311f0d52fe3348dfd24d63e1a9b0c123008a023c0739361297e41ec9e88405223a133c02f802f2d460a1c5f8847b0bd6118453c85130bfe17cc529822905e60cc453596a9870a0db2b51d527012552fe0229683005e136c424884b0f3620ac3c9809129ca52fca9a94a31eb952fe8558deea6c3048c02295a90cd24d847ae9565005e024c3cd8849297d4d8625c808924d645ec0ba8dee82475aa49b0812302860344022843309765a8cb56848720de0214009826304ee5abc928c089050e3ddc68b8d150c4a42a487584a105060e5c1d18f010a9a05cc92856af82860344243808504ee41bc00896af031a06ac0d481a52d62166cb2156b19fbe32eab57c02f011210cc7bb86250b3645f41018f0102da578492a56ada556048a9b0c123028603440298045005e5aa414494d70f421e6c3fb884909b612dc06282b326c20bd2b54c1230286034402996a9099e11f423180850bfe29e2b54c04502464aacb41814301a200bc26d88490f3620ac04894e5090e03f451656a38176048e09196a92b5211f4267805308c61754b518f771e6e12f42c9953126961d2c7bc56aba8aa460ab54c045005e58a402294f510921e6cb5190ab1e7d5a8e091969388fa058688e84392c2e5882091c04502460584b498f472c9a3e9ab49c4b9011245ecb4981751e6d5a4ea2585ab090e00d413796752956084410a85f0901300bc1114161805e05847b88f472aca569c0494161901200bc047943510921e6c0498287090e43c468b8d1502c23c02b48c5ab0f05202625c802f011245ec0b888091e6d048e022802f024658a6a9394d68247011409196291eba3f44b26d523292958a60919683008a58a4b18c08922f605d479f5629806a084c13794ab805e512ca1a85ab109252ac1154123808a00bc0918f5d297e21243cd80932aca3e1aa5fcfd315a3165c26f412395a20114047912105c618ec24394bf1e12048cb08c333066a4392a5fc045005e2022801c03520052b46022802f15a23d740b895a701212b460178809097202248bd81711e7d20268788287044752fc04940b5909250d2022c0451ad6088c05a80451d1e2b4474888091c960694b018e68a99b166c0be8204901339a4046862508d210cc880964d00be2fc42ea854d098e20244479628a20300d4837417982f244028a3c1a5228e52c29bbc62518ab131ca68450d91064b72111c0451ad602d40228e8f1cea088c28682b318aa4ddc7488e692d2258429bbc2e30a19315628682b3034a392c62a96911d21315628680b918a91436007801126ee0324060849f0a1a5aa29bbc00f004a10cc0d28e4b011a153428693d1018a3a1c2688e912d365a4a286c0d11b6e4ddc74896310a1a3a1a111c0b51d1e01145688e9104460accb488e4b299a005ca5854cd816a01147478ad11d2239a4a66822305665a4472581a50186128495d5691898e1894219808d0a9a202c44491a31d25088e02280b51d1e088c6db8ad11d2253340159691018e030424f80172d465aa6725817b02c95a8e263862508665344b49c829088613cc2cd818923695a4605a8e8f008a088c6db802b15a23a44a6684c727a23a1c3128e6918da31a421981ab035206941188e4b011a1534a689655105220d422294db0b561754b48805d20695a46b4990a8a99b02d47478ad11d2218947348045044636dc0158c6d18d2533402f84cf2c620acc263847b17e211842ea85130ce6222441584450b560b7c8a4932784621c249935631899e017c312802b18d210cc8e994f9035606940f08e4b098e5344414844309e611ec5f885450a7a17ac3849576a99b02d47478e7515a23a447348045044636dc74394cd01721434b08ce4b2c074aec1d195f382f6129c0b355b58746580aa66c0b51d1e39d40228e8715a23a4473494cd2c56392aa66c2230a1a36da635c3bd0ad5319e1e282048a1b130c02486250056319c6358433011a1534a6896550f1e20a441a888900de1114af9824b049216bc2d6850b0a1a3a4c8d182bb05da203c9dc872d0d454eee31d829304fd2b4605a8ad0a6ef39a41718c6d18d208840d581a903ce078411896a90e120cf41ca5373897a12e47d352ff831a41ea0bcc00f002203340d281792b6949ae9358892816b01146b580b4a4a303ac9b94d6b819a0a64a3f4c55801e42ba111c48720dd02d602280b508d211c42358c550976088a62cd16302760212111c47108d6316423482231ad539169a5874b1b79088e267805f08c617542308513223a10cc7228dbb0c4a088c9e88345056658c46d550e790162222111c625099e017c23185eb0bca175423085110a26447421c822323a60acc339888f109e42de5f684dc84472fbc2cd81a50172079c0f090a90e1215142818daf01ea1b0413682130c7e0e54011822304fd3916068814321d6446404281ab189e458a6b5c43f2076014c0a191191ccd3166234843f2a0611a481d8c6518c2167e06881430b3d315663a8c711b723a240688143010a41ec9e88277216d0576a66918a816b057402280b5097639dc62a8e7918b239cc02f86250b3610cc26d8849109e) (ReplayFast.packedGroup 6 0x10cc2d785ad2a5e3e3c7c28d271a561894b4d862d2b465052a97c48700a6400c05c8045005e535c3cf87d5031a04aca6487991ff2048cb159614a9f300bca6b879f0faa1e647fc818d0256532409f814700a658540d78d9d1b32458c6ce8d9921d645a2a64c595082a07529d2d2dd1fb605d4b17537387061c0a209c0450b3e048c01794d700a644640c6879f0faa05d40ccd62f1f2106560cc81950b0215d433a82b70fb6104c09981d6a4a3573c87a522da5ba3f6a875c2e52c8d3ec66948d2d22c5167e091859f04de3e322cfc123008a3d8c029817521561e643cf8ff90faa4c8c796859f21d604acb1e8f631f62075a875c487010600440c190328b3f048c7b18045215606343cf87d502ea167a316c62d0a96201a2cfcf630b3e3ec6a648fd89c1715540b5459fac7a074a26ac17126210586b1e81ce824701140178433024611a4238846b09aa05847028e0900be133c23084632b5217ac28985d51c1612ec2cf8fb1206b189404480930f421e643cd888f283a212481a4fb1981e30441438df504262bf6aab833d08520514384922c8b3f023c073961b1bcd058626a812308d2011421980530b3e2bf4267911d08c2118c2898161220241bc068814321d6004c9e88085031a06ac0d282431f6212ec13b916324a25ac27d8cd4d22c50586022812308d213542cf8afd086600bc9b981610f3621243d0888f0f3212ec267805308c617540448fb1274a3d327d8c045024613542348afd2bda058688e816119ca588479b4161805e0244267805308c617ac88e817102c234547d88f00a6e73d2c9b0c1752bdd2bf62cf84d5024611ac234804526e62bf48808f70a01b05b49534afd88d63d1c855879b109256bc26e459fab521354091846b08d2350469f859f008a048c23584d51e8e00bcab295ed0125163637085d289ab0114091846b08e211a4017808909aa2bf4806805f099e118c2ea936129ae1e843cc879b111e212483f84bb09ba1644a7c8591107a133c02f84630baa118428484330b1953e615993171c5516368e9818d034a16342b9941d1c5516362c684910a9a19c46f053a58c4a507481ad03529d541fe267846900be41fa9b0c46908d62bf4238802f1bfa12ecb59879b10921374996c5911c514036022802f024611c4234846b09aa2bf470d94d70f36212425d960f09b92bf60178053220203440a18085048e2bf4267911d08c241ec9e8851303560acc80682890feb1fd4a6b500d9a5e458a57ec24702860344029802f1f0e0a24a6b87a10f361fdc42482f50566031406084b7035606a426e858f04ee348cb2144d5808a048c2388469005e023c26a94d70f421e6c447884915fa039c806805f099e118c9e895a90baa0acc98b94f71be14c5e25e931695fb011401784d529ae1e6c42487a1111e1e640918469011210cc029900d099e118c2ea8afd0976137499695a91ed94cb6312941d206b15cc338500d808a00bc26a94d70f362124091846b15fa12ec26e8f178b223d8257ec02f2bda535a26ac045024611ac2388469011e135457e80e71c3637bc71393d100be133c23184bd056617542c994f7109e211c447883d0ce61244a974afd808a048c23584691e2e2bf40b08f3f1623548ca7b4afd850e014c7ae8d811b063e1c01a911904de084c1138147027e08ac8a49557206a09f40ba85f3076e2c441768afc9e2f1354022802f01261e6c4248f17097a011401780930f36212426e94c90b263daa7d8c55500a6060c1d190cb02d245a40d7801104ee59ca78bd4f71ed11356091846b008a00bc26a82872b5243c47c344d581261e843cf879b0fee1f5442495a909a23d7478b84d51f6210547e94fb19eba023c17b82b321ea06349964f1789ba165c7e94123897601149b0900d02463ec49d295ad2c625ad4017843309b6212442788471056223ca72844509e63c5c23d859b0d363de42c88bb69e2f19142d5911d099e017c14380891e2e2fc423d85d50bd6118498b85130566474c9e894f9035607842a287090c020db419882289e2f5abcaf08f16ad6b4dcc26d884910961e6c415879323da5394a518f712d5e59b60b98f10ab5b19a4b18926b2b525592935c897289650d4935884b2b5a5392ab2d5651ee14e96022812326c240347d893a52b52382c25e86251bea5abc6eb8089086659b426d53b3897a57ea9d2c12326c201148068e051bea5abc6eb84b9011205cc8bd4fb19f623822935c829106220cc3cb95c722da4eccae44fb1805e49ac7d884bd09b657ec424884b050e1e6c41587930122539422285ab1eea03f40b996b4a4d719a493593a4ad6b01c4b5b8f14a01b01140919361011e039c8069041005e5ad49b984db1092212c3cd882b0f260244a7294a321563d1ab5ac0892c02379c70296ad82ea45eab52c4b9276940368ea86692d4a37d479b8f71112612e480656a5aaca00bc049879b109250d426f8f472b5f165c7d45361808a00bcb149360a97f06242b45361808a048c9b094bf099e017cad78f93097a52544278847111e20f45f8847b0baa118428496a50cee19c4159849123a606342c655afab5252fea5f96831bfa56bc7c35361a6c20114b56802f2c62549c04894f5050e212441596b4ad6f091c94194b0ad6b084c88e84cf00be5abc5f8847b252617ac23085132aae05cc66856b3ad660242b56d361008a)) (q (ReplayFast.packedGroup 6 0x5860ca812d02460114017808f01ce4f44159816129ae1e84447826b23ab189402f87d997e2175499b426b808a00bc091812d032a023c073816129ae1e843fb828927a20acc1358f652ae63f6a135c045025a065404780e723a905867108f63026241ec0c6817521561e7c3ea8160841f15cc33c4195808a065409187d926123f3401794d70f42220c7c2828925ba09ac107879d0f6a1fdca7d84412a1e122410982932d5e3c940b980eb282204141cb8069249e09f2a87c045032a0a2401794d70f42220c09187d926123f3496e820f29f61894a0a872b1f0a16ac44787f70f32022421988072a5e543c17a552f808a022421981231f9a18944038469048e59d42ea86732a1f0acc2a3859b27c7084c149818904fe126c2b55309832a0114144826b08da1e0c2d685af005e535c3ce879322da0924a1b879908664c24a6b879d0f2601243cc88330f42220c04486252d365054a8e84e30e1e1bcc93488b3865a22ca984c04508da50dc01780491066022421992690efe21dc2ee930884d71f64091812d032a011401794d70f42220c6fd82891c463864261862525ba16ac107888f0fee53ec234844127c60acc17a8673048e09aa9f1c28929ae1e8444192dd0b561e743da8213052658ac13f8ddd094205cc075922d02120ce49f154fb851200bca6b87a111061894a0a872b286e13cc87ac59b297d083e022812d0246083c6fd96571e7a167e9c38f84841f04b4022819502461f642cf820f1eb63f340228195051200bca6b87a111064b742d5879d0f6a1e4c098817521ea1104085810521d70ce400390eb00d543d6098914d00e20ce4875c247052608a2107c28908da1e0c2d685af005e535c3ce879322da0924024806d286e10cc87594d70f3220cc9fa84e129b61bcc3ce8793009201b43d08883011204c49348cf71eca083c312969b282a1c3c40650eb898604c47b2459f805e535c3cc8ff90f42220c14484331bda30946108e191c46189426192dd0b5643ac15982131846309c6f6808f01ce53ec007805b00ba43bc2cf836d21ea128414283a92c9543ae144802f29ae1e8444192dd0b5a16bc312941508661e64044969b0e1e1fdcab995a28fb306543ec966b008a048c14490eb005e535c3ce879309a24484171863b2a1e006402d805d21ca09fc199839f075e0ed41b6939f0e120e54123916d1f09543e064818d034a53e67ef8f06a99f1c241ca53078a9a50428b6c46d22d9319e0c48c67297d49b61e48204a4d349a4036522d819206340d28fdf1bb91f66022812d011e039c85787d9008a00bc0ca812329ae1e743c9804121d65984017806d02623cf2875c123025a37ea2cfcc230b3d1f663ec8123025a0654022802f29ae1e7c3ea808f21d611b47ad813102ea0b8c7ad84d121ea06340e784151f9d43ae01794d70f3e1f543d087f7011e0a246f681751bda13447129573056643d40c6962ea01b1304a6847d9832a0114091812d05121e0c017808f01ce42bca6b879d0f261e647fc808f01ce45ac268804100b61f64123826d219a543c6f68c270b3e4c1c11847d98b560a4c89b459f984e45a4af44195825a048c022965b1c423f2c7c681951fae167cb578f2d0eaf01240178089086605cc07592d5012222ac369879910661df4a8e823b0b421f6443685b28b3f388402492d11ec506567e58f8d005e19a4ab384c124d904b6096814301a2014c0918045032a121c801906f010a0044955859f035606a47d8459f8512050c068802f0866403404b879929624e920cac12d01a2014c091848720063e32096c123032a04b4b498f3c88274b7444287a329ad04b60ca847d099e014c23184610a26447409180452b5217ac209812d028e1d5c694859f21d51d5eb498194825b00bca6b87a10fee220c144847d099e014c23185eb2b5217542308513223a4464694875723a60acc8a4957306de04b491653a59f1e4ddc7834757831a00bca6b87a11106014c88c879f0faa0a24875916906de4e94096c02f29ae1e7c3ea87a1111e1e6404484330b5e16b47c78d271a5618942638175100e19c4339862d0a9215cc3ab82b710ca04b43ed50eb88663e3c26396488827065423e84cf00a6118c2f5804508c2144c88e81231b1a104c0a390ab0f323fe49918f2d0b3f45a4b3344138246014c88c8f8c833305c4a6784d4832b048c022802f0b3e06540cc94d71eca0a243d0888325ba16ac79e8215806a09bc8624199832a048c02280530b3e33f467c81992c82088409f814719fa33e41448053031a3f7c77d81af22d2458c8754199832a048c02991191e790656022859f0512048c01794d70f421e644418ff9082659bc10a819525ba066210ac045005e048c2cf828929ae1e843cf841329f259bc09584870faa220c029803504de08542d592dd02ea3f6c2ca9251882a075a10ac12b29ae1e743da8211811e59d410881752651084610a85f11fd608449284215887a085401154f9808a014c09191192cde0a2401794d70f42220c0ca92dd0f323fe40ccd32321963cba0cad115005e535c3cf87d50f42223c3cc8089086616bc2d68f8f1f0a349c69586252d3618b42a4886502ea06540cc4413808a00bc2cf94d70f3e1f543d088830512048c0c6841302565324a7c922d008a048c2cf841329f2445401794d70f3e1f540c6812b29921e8444187990112) (ReplayFast.packedGroup 6 0x435418d82070566063420295cf27e65886198833307a9573e25f943f271e02c29f9c2b302564fcc265909f2b9d4fce6ca93f2abc300bc1078f968157578465382eb005e53ec055958d233a37eab0dc28d063558560c687f88157329caf0919d0d2e00bca7d842b0b3602ac6fd55f785160c7aaf0cca7233a00bca7d82690b3610ac14f818921aa0c6c103812b080a54bc61195cf984e4fce164939ea76b0a2c1414d91805e4ed2655c28d1b21329e0448433233a329c65582871b863b042158d911d8a189425e949510921e6c415880b23da151c0b6859b239a4ff40b98e9c9b231a5c6c84cab994e3b04653802f19561a5c1078ec49957329c404847b14f120264048ebe994f00bc13495cf050e56bc34b8ca71dd65594774842b06360acc65585ab088a20bc44791a299570a1c215831b196a0b24215859b27e5329e1438269195610ac18d82b302ba329465382c905965782655c28704d232a4655842b04260c6cae182c92bc34e7c2cd90d482bb1d2c0ae55cf84d200bcad786972b9e326c64f8eeb2aca3ba444085ab0b3610ac14f8cb50312435418d820726760acc202836d04865784326887d107e468aae7c02f053e083cae755e18e5652fc298852f0c39573e1118a5908f63b8aad7c269245956b60178dd12b464f5c33480930b5644d49638ee4ab47083c77852c788f64b1aaccc5ab218954ae2d591c4a34300bc8d0828728560acca95558d805e437c6938d2b11623e3aab3c29f14b14ed626293b4aacb18949ea8ee8aa5f437c8ac92d68413437c86e87a10f32220c7fd82090c99547645890dea45b10ac916550f88d2482606e8267241153ee25f93809163132c02187990f3a3fec3c980ad202a22c4036533ba676082aa66c62527aa388a055c02f21be010c3cc879d1ff61e4c036806f0256091c05553f39936327c16590d503120db499dc119040d07160e2816aa64f16ac223530989e649569f984daa49f11fc99d522d853e0c928fdc287005e4756a1582b3063a46861239512a2870634914415da92a12f40ae42098c4647ec8ec40ab84120c8c0c682b3015522c608783f1057e22c289ac02f2d494216145831ca0d73afc7fac4cd0bce56626a3c79b105647326a1c565169b140c8354afd80be11823fdc02f0aca15ac279816d20f11f6637886f30ce119e62aa81830ad5153e142910d228509ae3128ff4841f12f49c041a98e5652fa0b0c17318aa4952097d3df1f0904b624d92ba8247014c068812e8177091c19c8228808b048c0968d451a9202ec0b08045050e3dcc10984cf00be2fc423d85eb08c2144c57e404582c202ec091812d008a00bc0448433012656a47d684c71f56189402f8bf10baa1e843cc888f18aa201c78985470b3606940be91d302ce0acc33c85730b022d320b0c0bb024604b40228161050e3dcc7a48213099e017c6a48d4521561e647fc8bf108f617ac23093230a263c4caab818307461554842954c82c3048c09680bb1f5601147b9802f1e9205d404b879f0faa1e647fc87a1111e017c0478089086656a45f88fad0baa18942639323100e3c4c0b08e0701ce04c483d93d1031a0acc10781d082c356a47d684c70c4a017c5f885eb0baa35246a2803504de59cc0d791a081770584091812d1f46351c7d5804503520a1c7b990f12d5e3eb478980bb2ca2381c108c049005e022421980eb02e6024496a88ab0f3216bc2d684f510665a6c3be951d0a9e08ec45941a9824604b47b98045005e024c3ce8793024604b47d58fa30f32058404480bb2ca2381c3c19437009245b42d785ad00da0dfc0d488331a86351c21984c32d36547427185d9049e1f84316878c83530114091812d02c23e8c05d96511c0e00bc04984c127690656243900282c3048c0968f49008a05841438f73042635246a2802f215605d43ce87930f6a06a40298035223209bca2d8227025604fc19c9149020658ac0758f1282c3048c0968f73024604b40228fab1e9200bc049879d0f2606a424381611f5a08443da87a1110618940ca4211805e024c3ce879300a606a67d196512b1a381a0cac035223209bc0958195226a08420cac123025a011488c812b02ea00bc049879f0faa0634b1d81d082c3048c0968161050e43c47b94161832a0b8c0b04195808a048c0968f490082014cb2892d11c0d05862688045011e03140738123025a3d240228487005e024c3cc8ff91a9235149918f132bee3dca096c045005e09aca6b87a1111e220c3cc828902c2065402f8123086604b431292dd0b5606a415987d88353447402f91d3031a06ac0d481a517e211ec2f594f918aa19a4666932706d904b61358045005e535c091812d032a05843fd87a10fee0a2488e84cf00be47546c98bf108f617ac23085130a2248b48e982b3249e0b7c9cf82f708165332927c2b31b263cbc0b980eb05be45249cf8709249e13cc2cd845ca49f00bca6b879d0f6a1e843fb8289286e041403482f4a45b06340d28fdf1e5d4756ad481948ff305f43fc47fb805e535c3d0888f0512133c02f922d05660b8c8ea8e2284d7048c0b0804504d63e34b578f2d04260a1c0ca95a91fae00bc219817301d602443cc8ff918aa153431187fa84d7011401780930f42223c091819502c256a402f826b17e217547eb84c7056619dc3a58fd8969b09ec5a6426ba3a606340d28fdf1e59))))) (q (q (q (ReplayFast.packedGroup 6 0xa3418e40aba33a2fa410480ab1bf611b49494bfb851a45ba5f4c0ab08e211ac104919d1fea37e2135cff51b910826017826b17d202ac23495af2412388c96d8ee90086437c3cc8ffb0f3a20b41048269005e1cac14f818921ea13cc22384c9113216ac0568f2f25064a725f4cbe9233a09ac31295af01560a7c5fd84332cc12feea878dca97d356bc1458be884d74b6c055802f08e209ac8ce8dcf1c56024c25f8b5d8f3621248bb426ba5b600bc13595af0b56546c14580ab097a11c423592db005e024c3d0879b111e212426e8bfb11062d74b3d4bfb851602ac238846b17f6387a5aec2690c4a0bac3b987650ce2462c11e94ed10f61fa4128842b16b956be14695aeacaf46746ff55afab5e46746fd95af015611ac96d8469005e024c3d08883233a37e46ff8c0b25ba16acb1e9656ac8f174c30e55af815611b423884692b5d143628687a0ab5f3b047c78f911a5a3e1402186252c8e595aacbc0192b5d4b6e14380ab2b2e4b6aad7c01300fd565e9ea95af08d210fc8ce904d2b2e37e2ad7c46d08e211a49ea95971f0947c606e91f0a5b74b6cad78287015610cc8ce96751b965334b30d6611c32013c71184cb1c4a490c3a58ddd2d2747d4a8f5661a33a308c61384692cc159d68ce92db2b5e0a1c055843308d62fec6e48e1d0c4a387470f96010426570c2cd960f0ec2490c3a58a8b17a2376c184962a97f7467405584690866596c5fd965788560624b10965697f71bf437d8bfb186a117c25f86252486128495d8bfea48702242a69243253d599e02c8464a5b756bc1438be9815611b42388469005e10cc5f49666a3eb0accb1551a18c4a10cc9bc4be988560624b108be91b2a59847e64be98b36062402182690856022431284cb2cea46842dd863d17d208a495d91c90baa3c9415991f50a8e5a4a8d0cd7f09965884b4e85ab0b92459c96d8f2527fa468495d52db899605ccb49809107be1e84395888325b55a766bf928304520d048b3969327e23c92b49c33902e603ac04887990f3a3fec3da91d902120acc2798808aceb10ac0c496212cb6595c37e86fb08be12849bc92bb199d599e055846d08e211a464d8c9f1dbe5986b2b965b8b7658f2ad7d5af01560a1c234843f233a37ec8268df9233a38046058dff181206242cd9657043218f4141944907461d2c2c88dd502e62cf2ad7c0ab2b5e0a1c2348471008611b47c78f911a5a34a47c286252cae591e10c863d04fe0accb2356578b36062421596512c1a43d41ed86eb09f65a9ab28c73d0e86459c36084fb0a2246d4278801708c1591e3a5951eac830ee4141563d8bca2fa2ad7cec108e246746e1551b84ce546aab2c0eb2d39096612c93f385920c6a9f1c0eb0ef94e76021939c9a6b1be43444c6782e63a92212c18d02a502ae017843301560374212828718ce34d46e18ec120d652549da88490a8e1e6c4158091088613cc0b6859b02e6159c9fe8e9ca0d70bac762926b20d54ed604490b1ac4e525269ad0b1097642c4a1e80ab084a0a1c13490b1005e02242198445088616ac32284f30452136c19888490f36202c048854702da202418493991a6948a62ea9316a16309a46338425050e00bc64d8c9f1dd655949ea8ee91a6a20bc418888f0f4602440b98ea52c560acc8d14d358b360624109802f088a110c2d584f3045243d41dc93b5093618f4b0c4c67884a02ac06e802f18ce42c491484bf1a694b1e5cd943ea45348a426584c51f1e4a4e7fa8f84a45334ac6938287005e022421988b10f3620ac0488445088605b432284f31016151c2cd81730ace4ff478350b1850e00bc04484331bf612fca1f88490f3620ac0488445088605b432284f31016151c2cd856727fa05cc6ea4c67884a02ac85884bf04d20a1c0178089086650fc424879b10560244222844302da16ac32284f30452202c2a38c6706122022633c42b06620c749cc82b32b9e063463382c905964e7a858c0ab084a037485882870866084c81b962b04fa126c253863d0c7e0ccc2cd818927c6159c3a184f309f622ac3608173199d42c614390b123f70acc264909f805e427a858d4cd1846309c2cd8189216240dc24d84a70c7a4686b0c84fb26a542c69ea8e230996084cae18c27184610ac017808908660acc16493f3040a063405887a70f3620ac40580912526151c0b9836d0346377269ac42b23f61a5ca1f95cb1092213c423884b1056223c7fd8793088a500432287d91a692e6e423884b1ff61e4ca0048b18f221e9ca004809842640dc13e849b077215b2212c0ab005e1e0c04985ab0f36212445884251d823b1c1078ec510124e0426f869708f64b1c86e877306262e6a212c02f2d461092653c697258d1096458802f01261e84441943709e6559421248b1815600bc049879d0f261e0c2d580dd05d6329ca7d8dfb1a4e34ac02190cd2b1a22c41238cab8d2e4b1c6c88f84994f02ac06e943709e600bc65382090e5643d2633c59b18cd329e01794fb01261e84441943709e65334212c59b216252fa055c0ab194e56bc8ce842b050e00bc2cd818921aa4cec103812b031a32ac8d08c0b181250fcae7884905661e6c18d80911fc605cc2128dd4995737ec655804300da3e3c3c784cb245156be65380ab233a56ba84fd09f23b21e9c3cd882b012258ee07e8442ab5f56bc34b8269050e00bc2cd842b0312) (q (ReplayFast.packedGroup 6 0xc0e0b98ef2838301240179495112e21248e1884a836f3fd40ae81b72c9a42ac3cd884915a23e5a0dbc453014e02ac175802f011210cc66d8cdf1fea3d0425e93b5292a2124427884710961e6c415888f0f2647b422284430b5e16b4271919f008e06dc3168864836f12f431288770fda53b498b867107e60b0a0aec0ab005e023c06f815d038206dc6e58ded1bf60c0c04987991ff61de49728e188ef307040db8dcb015600bc04780df02ba37ec3f2830384d237b4143831f063658ac5248ddd25c238620dbc1c102ba023c05580df0606010c0db877925a2437c05582eb005e33dc67d8f5b2a3a36423bcc1c1011e02ac06f815d060606dc3f2802f0086437c3ce879300de091c3c185ab05d6349c695958d2a3a32aa0dbc2870ef209a418f831b0d2e10848e482130c7e09f43ae83ad076608a4302860314fa29fc5318a7b0ec606da181c0ab1d6628b40558ec106063b043f2c47b2acd0c0e1348eb3050e0c7c18d8a49145907060ae808f0156037c01781c1060653ec05582eb005e0a1c3f28269063e0c6ca1f8849105611142d585af0c8e08a41e28a6114fa295c307823720c22a6a3f2cde52a4650fa181c0ab0382057404780df005e370418180930f3621245688dd0860702ac6e182691b820a1c771831a838300bc0e094fb038212fc0ae808f0156037c0178287060609a418f8697287e572c424884f108e212c3f2882b111e3fec3c98445280219143ec8d0a860702ac02192d106051f9625f8849108e212c3cd8ffb0f2647b48f381bf25ad0c0e25f8cdb19be4b1a0e0c15d011e02ac06f82eb005e070410780930f3644d442487e503820c0c134802f01261e6c42493d70b56083c05582eb14a6329c56895ac994f024c3cd88490d2e137c2cb95a294a7329c75b4303805e024c3cd8849015654c475541c181560a1c0e0830304d20c6c5298ee3842609f4ab085ab16df0eb41144a539d6258ac44b81731d35070614380ab038209a418f831b149309a48e48213094209f41d68229044e18149e341c19d563fd4b268ec482bb02ac15981c102ba29246e58e191bda131402792e72029292652482b3297202ac7ad84c5213d29260558eb3145b4e1c76f415d83820acc055815d145a50fc9e58849009e1e6c8558dea945b372425c80ab1b82208e04496ac8fcb3ac45688ee482bb0acca1581c105d60574b2682cf24d63b8a0aed42b01560bac75c8eb102ba49aa181c0ab1d564e1c75f41c1811e02ac06f843308f607041818dcb1bda37eca6693d502ea388c51d84cb0306592a181c1c108f6023c05580df23f60c0a3bcc04301564b4479e43039d823bac9ea82cb1dd21d84a9041c188f60acc04780ab01be00bc18187790fca09a452982b305d6070453c47e59bca065cae747799b8637441348a790d2e0bfc6e7877914b10706183943f2796573c5358849009a0f9c1bc879b04a202443f281c11046105a181c47b011e02ac06f830314b20bfc53c430394f20c0c1348287056650ac0558697060e29ac5b78a2d1092525426f85971de128b6017879b105647b422281c1039216ac5248a2d04520e24831c11902912dbe34b942b01563ae40ae8eb686070acca158ec714f241ac1818779897a1de2543c74714e21dac3b68a868157467405580d520c64f449478b6f253953862508284a53b4a747e7846d1c494a7623584711c3d4a3e8ce80ab251e134434b929d01aa0b646cf8b6f2a1e18e47f886890df6476cb188d98a56b20cc9fa528f8156035483192b516de3e5c05580d520c64a3c95ac269217d4a3e94792b4a7670ccc19a8284a56b2dbc9d98f90a51f0a1c5b780ab01aa418c9e8842b0636091c1348e011f2254347c55063859a02aa5b7d19d0156418c5b7928f29c211b48e592b4a9c3388c6118c2723b54ad67e68d7f1af6476a947cb6f20c6467405591cb08e211ac70e96051836476a5b7d063233a02ac06a802f08661894947826916de59848e592b508da308c61394e0a56b0584b2b4b6f8c4a19a48ce80ab005e4ad43a585912d4a1e6404b816d0b360a7ca248b6e996b0a7c65a52b584d257fa947c62520c602ac0178433256a4a3cb4e56579afe35ecb2b8f24ad4f35ec2368c22a51f18948ce80ab005e11ac23896a50f32025c0b68df91816302494756a588e211ac06a8433107e31548d182b327a2581460d96571bb54ad6831919d01560a1c95a846b08e2472c6fc5063a0c60a2c1349293015552b61c094acacaf166c8d747798e961894143802f0b22135c424884f1056223c42084452346191c159877908160c6aa70c59b085642fc86a814529c14fce98b92db911e213ca4a5063a5b6418cb2b80ab2c624fca96dd0632cae4b6c01796a4acaf4b6c05582eb253a3e3c7c4926b2cad5a967c782231f11418e055802f0866189483196312d3b34a4696859b235e05847835063a5b619a488a8625015606f4175802f050e1d2c95a84d70b222124427882b111e210422291a30b5e191c3bc877707ca0df48318702a56b03546948d2d2526166c215818904c209cc95a5675848e5432b30c0ab2bff0a1c94955af8c460b348e450bf885642faa87c0d505b2367ca19868d2bfe476a9f9cd2d1a52476a96dd1cb01554a4e06a929289af164426b529d850e434c00c916ea52710ac166831a84130a349f940ab84124f540554be9859e) (ReplayFast.packedGroup 6 0x5cc8938f2ca26b0624143842b2c4204bc017943f1092212c4158793088605cc07e92d7185e377c893c5550312449a87dc12f1b9a3b9c87d94951dda4f547615127874651bc0b4873d0e8600740799127050543ee6518ca1005e2124425879b10561e4c048844302da03f427990f52b92519c2cd8ee1008246d423d84630bca594286bc2910cc5426e253856ca0d700bca7d5021897a12e477693df1dc108d611a85a12755402610b82849fc309a48e24f29888a16ac9434ef188fe1182771c4a70505364684d84449a5752242cb8e289a171a64afe4caba6d222c2581c7450962199253dcffb23b1298e265854d0336502a38bc6992665167e3a2865e896f16aca8d42d385a629ea097c153025e298c5818d0b1956054c13a812f00a6034c38b859f015600bc2198d291a5a05d404b879d105a110c2798487010a02040a3813f002246b425b8495093e5924693c18302d20ef4ae24b038156054c2cf812f1956342c13a805301a61c5c2198d291a5a05d424380851606051c09f8183235a12dcb244d0b9956054c09787170b3e00bc049820f0f3621245688d0b201211fc1118fd49a171c5c7cb4cab82a604bc5318153025e1c5c2cf80ab005e3d041078f3c825f04bc0a9859f2d22546a653c421231d2fa637d86f70c3d04be655828d0b3e054c055802f17d23b0424381751606060c78392e11a1604bc7c74be98b3e00bc049879b10921e0c2d5815304ea0a345688ca70d2e45bc5f493990032004c19a8217084259ca655c59f015600bc75594fb1e79329e2cf95e0977f0cc419a822694c7099c80480d32a361814531459f82a6167c02980d3050e02ac98f82cd09420304a74827f0502004c1cf81b5023246da51dc2cb08420c6a516c63b2041167e51d859f02a628b4a8d459f9476167c0a980ab005e4f54a8d85ab088a4b544148ffb177e3d940b984cb1df658ac59790ca977f00bc0a9951b0b561114416884b287d2cbe0c682b30161167e14381530156546c2d5859f25a929ee16b836c9477329c0a98a7b02a609d414380ab195605d496a8647090e2efc7c78d0b165e3c1c0c18a3a977f1a5c5f4863b059e2efc1d98280965f32ac2198175115613cc96a864521561e646948d2d050e02ac04484cb100e151c6858f0703064ff41d195c5165e05a43a18309003a03cc2a74d0b899619a4219814b2c9132ae0ba8b6e94f73b04855879b1092525453d4ca7850e02ac79e8eab16de05b40b98ef30aaa432c1d1818d02d2007413e82b32b9d2dbe0178a9b81221e6c9ae4a7d8d2e0b3c18f4a7b9d823b14a1a93df1d7d298e16695f694c3060caae4a579fc60c7a529c3a329d209f4253951494930cc4b544809859e43923f2c82b2c7517a69f7824e8b3f084cae18c87191205b40b98e9b2c560e8c2aa82c902d20044077954d06d902ee09880ba84230b3c87d40bb80e202ec8a641b78516472489b84a10191057614f8183250640ca0abc175012d054e0a980ab02ae37b40ae84331bf653349ea82cd2c56388c263964a82af055c2cf821104d200bc049879d0f6a1e4c0db8782842305740a981570b3e0b3414687e5005e024c3d08883286e13cc2198f8f2cf61cac10894e9093657122cfc15702a605742f4824704d2098413982cd1012474c2cf48099a5a34a4044818d22d23c1c0b8854d21ad17a60ae815302ae20242f44a2d8b565582404c287005e05d496a80910b561e7411487930f6a49c22fbc4cf042658acae1827d036a049457e8fe10bfa17dc5b7831c8bd30a1c16685e90fcb1a5c31d94de8bd30b34143802f08660844244c3a329d209f4253801d030605a2108cf07274a05c491d415782ba054c05581571eb602ac67d8f3d27aa0b34b158f6504223bea0abc15302ba02ac0ab8ff51ec9055e2638156884b0b348e94157805e02ac0ab80930f42223c7b3862500be2fc42ea94c282af0a1c79e82cd042609f4b1591d3072e3bec0c681732ab1054e0ae8153084a055c2f48489005e024c3cd884915a24f5470045e9891200bc049879b10922b441078e2a82af054c0ab93d5015637920abc1530156055c0ae4489850e12242f490f1050e02246fc863b097235bc6ea817122f517a624496012a6912260558de527aa055a212c77902ba054c7fa80ab02af37c425e80ab005e136c6f288490f360b34b15809102e6374a0a9c157005e083c1758093226a054c244879b10922b442128f8a836f16ac0db448982a600bc0ab809305d6083c89a80ab1e764f547af405d80ba17a2212d3d70b5609a401780930f3a1ed43c981b782ea453419c91aa82a700bc0ab80930f362124a98815d02ae00bc10780ab036e0b341458152836f56a47a0415782ba0bac1438157091206dc166964d24d643c48e48213094209f4b1583971e5242ac0ba92d101d61e640208ff9084a03220dbc269050e0b340db80ab05d643c47af962b226a3bfc0b991ec891312243bcd527215512260ae8157050e02ac166848902a7474c0c695a9042658ac13e8eff072e03ac0b9815320fa47b2244c269036f00bc21993b5292a151c424879b105647b422284430b5613cc114816d1011055e0ae82cd02ba0bac0db87792c9a49ac7c482870c7645bc6b7828100323c141cb822102e206348f687990f363fe442481570912136a3bcc28701560bac79d81c1226a3d048f6863b1ade))) (q (ReplayFast.packedGroup 6 0x17dc85582cd0f3258ac7fc93231e4917de14f8269059a17dc8e94aa1a23a017c26784630bd609a40c185550f0253642e485e5053e06b4a24873d0d8257141d3849b0e510bf6267846915fa447417e8aa10b1e1474b28856885fb2bcc17e806903a10bf6267846915fa017c0c6907b01920bf41828af3160201a40e38aa10a462c120d6c51103590cfe19f85c904510b568b4836d05aa032265ac027041d2efe2e09452898711ac097431d893e15b20e0c269177d06de2798c0682bb475c0e080d3098636dc01480491cb604c469591e31cfe11b40ae85ab28d506b6079902082bb070406984c31b6e34ac8f18e7f08da09a472d813118d231b433481b702da05bc725829f196a0c740ae81ad1d2651240a4874b15a506de69584c30382478c73f80d31b6e11b40db8e5a863b15541349283045244dc0c194d902d246cc16883ad0bfa0c720dbc269036d1e561e2831c8bd30dcc2f441b79d26034c6db804902620b340db818d274e1e543ea950e989311a48b8457d807a469a261c1c11a56130c21a80d30afa37b40ba87171c42189462485ab113a0b3414384892c953356918879c989309a414f8c490f923352624c0d3059a084c0db827d091206341cb91c31bb915f62be8d2b0382034c236804902a613f498e457d9a560704069857d23c638422becd2b0382312438b93c70c4a15f40ba84c3086a50ac2d585cb113a0a1c16684892c6e3c72a15d0ab026211a4134942b1f861e7c3ea8175059a06dc0c6950f8b2a0742a15c03d095611329e3d3dd1f7d31269c3857d9a5607048f18f52838307049e38d2b01a631246d687171b721894018826908d6130c21a94951092213c423882b111e11142d5857d0baa0a7c89b91b301a62fbc5f9942b29b332d48b4815c8afb20cc31284c3086a15f2624d3c718924e96024846b274931269e38d2b03820bac38b8e5d188a3124015846b292a5444424884f108e212c415884110661e4ca7384452b8e572427b84f50b5a176409a824f0fc21fa4730878d11521cb43a487030eef16443bb47178546171438b48238e8a2cba0e0d3c71a560704261846b1046034c0a984fd1bdd070623581c0a9472124425879b10561e4c8f694a329cd4f1ea6c8d2b278e034c8f18db2a78f543c695846f23c64f1aa87d4d91a56478c72b54d99a5653649eb84c301a642ac3cd884924f24f7470b54d99a56034ca6c91e31bd1536669591e3112e05cc166962b1ded4f762e594e29a57034c69593dd1e7a37ec98f8e68a7bb130c069846b27ba36bc7298049274e1e4c42592791cdd4f76a6c846b01a6054c9ee8f3ea9b3022426196aca81712c433c53dd8d3257f42d5944a9a574f746958e691e7a130c21a866924ae3e3485587a11106502c14382cd091259229dac5ab29b134ae0698d2b098637946d7802d02ea02443cd884924f23802695c46f009234ac9d28e529a574f5c23784c3086a338466e94f9050e48cc79f93b5112e151c0b68173059a34ac7795233a5ea4a6491954f9804e4e02a6fc71b0d81533623780492749532e166828d074609f22c4c191264615342c454b9ab8a50aeb1b8daaa8174b749f7c5ab29c54bd6256848125e94f760698df71efa3ce473293d788de4e1a9e3c049270e39fc9d2d3a7271252529b4c74b1d094c7e2369386a63b3d8c9688e8e99170a9c64552e7848e187a8e3d1c7274d4a4e1459292a5434a845814157805a055a433c86726454b1e21b803721754a3e0b895ee90cf58e43e58866a4f3165c26e5271805a399243fc87f25b9411613a90449887310c620836ca4d70b3493c4861806a2efa2c4c7c510c2162291dc4910b1148c64168446a3f70b34b0d4da39b42368c1b651cd8b362f42597c02f0f3620ac0488445088605b459751c5a0a60f5a8e1c0eb299540460c68d2d22d253e2069c48701a519e63a2867881a70b3406990108e7b1cf4aad51b78dee1bec35286af2c8d40460299011018a12848d6c28d04fd467ea018092a26b13cc2cf50fb8baa28b2810c4fb09e13f5e1659230829b05340064b6f888a110c597c5ab09e6197a54dc4b927b922ae0798168846b524411a44d78976135a11ac235115604bc5b78a9b20d63d8c097828d165d2a6e11a88ab16de04bc1438a9b1ec62cbe24390ab0f323fe47fd817525b2013c7e593df1fb23f5c991874b1e5a060ca248b30953708d44558b6f005e2a6c45584bf050e04bc0b6817502e63bf48108b2f105140862aa828720421e6442394890b1e4ff48e65021897e0a1c597cffb0aaa432c5978d2b8746545a5b7d19d046922ae09788ab1dcd22c61d1816a915704bc8ce8eb5204242ac3cd884909b2165c7774235825e08d45b788ab1bde42ac3cd88491a563882455c23516de04bc1759135008604bc017843305d64b447b188ab097e010c9688d0319fe00bc458817308863bf407e95d927392dbe0978eb521561e6c42495311dcd08d65b790fb025e00bc219808905d6024ca1b87990f3a1e4c41684450da641ac11a8e20a26b00bc04994370f3a20b422286d30f261e642198089046b54bc021823528612dbe5b790fa91574b5445580910f3a1e4c3cc86d30112467a458c82b11612dbe097802f08660224175913525aa22ac04886d30f321e743c98b6f1c42467e021931d25ae08d69348135046944d60c482870856588409791351b1e) (q (ReplayFast.packedGroup 6 0x2b762fa85408d671acc20c886100723372430c18b09664cfa359c07308321acc676908110c12b0619a833305225012544c28b017529b615990e494d30cd4198934090c310640398c47190e300c013886114520242430c4bf0f323fec8ec82b3066a0ccc35fc28d04f91ace6238c8706b60cd41af8333066e0a340dc8a2925d61e6485a8caf1dc605aa05dc26710c101ce20c80bb00e6475c623407381a6300c0398ced08e20cd409786b280e7475c0698c03188e01cc02f8cf308de28a4a604073988e034c6018a2900e6225c6794073988e034c6018a2923da1e6c42484cf08ea527c23195a91a1201cca7546b3a4d63402039c6bd0d7e1acc1af858f00e528a60b68173157e32ba429c4e3182a11bc6ad44e388e2413a05dc41906b60d7c42981b50176033c6a8907b09c6064466b815d198d138e83d8a8901a60d441af8149026228a205dc35b06be06d42c984bb01a60cd419b84e3017629a45448ac10872017c012802294d30cd41998a688177064419a833315aa29b435c835b0176474c16c875d18f231fc3a58b5a95ab05c4af691ec89c7034c6208bfd026205d4513846908de11c46638cc1099e017c23185012a064bd42ea8cd709c63342560d28f17dd2a260698c3302ba306a34ac2d909a218bc34a868a94db31840ae8c7914d30b648724a27805a4252429c419066a532a20ccce5144e29a420c8c0f0196214a534cce50832303c01987791a7e0d6c1af8333191e06e40cb93670f4e1f14991962d19751de619a83370872485220cc4190b1e33943bc846908e234ec45f8ce50832163c3bc846f1a7e04c40338c5701ce42ac0ba879f0faa07440c6819720f6323a3bcca691a7629b43bc8c5694db10dc0988029066a0cdc01d8023008201b43c8878f0f8a3fec99192d91976594c6474a698976525c424879b0f8a42ac9918c57197629960c08abe945f014c9634a279622315a50ec059258d19e6020802288330d6c1a8842f19ca19e45138c5714da0ccc1988a1d14d22994544872b0e221b441ec83d702da0a1c51780950f362124560882508312b0635c835b0ece137454584b90eba4f7c69f4a8995121d146aa8a850d364b4c4248ad109ba11a425f84b9191e540c69f4a6d943a29b2513c67919ca0d441af818b09662afc8c28cbb181e05240b78a26945f19e4672835106be303c0a48131145d242696180448cf333942c9867903162afc65d816f12112afe2aa8780921333941ad835f197606d40c88aea915b062c3a282b1115919e66728c57121212c433c9315197528762cb8d549213038c0738907808a420469d485380a64b1c69d8045096a00cc92f45f98b824a5a005c171001517a600280092839054e238812e80173fe462a800b262102ee2fc907a807f02ec0ae803f02a62c44a7b88490f8a4c8c724908f0c4a15542808481030617a205dc0bb02a600fc25e8b1101a6133c23a8afd0a22017c231911d0a0252042d2850109562fbc21b86250b8e17cc6de91670d821d2c9ed871b0e422874a5c45f98612474a05dc03f02a604c405d45e9895615b49da94808177133c23b8afd00be118c88e80d30175138ea75884f10a21f5c44781d123fa4c5a05dc513087e02eca7185010b1e148c29085f30bf22b54a758add120e242455f88470d9250741c0870309c6228442984f88177179405d434d8ad6145c2b64153807e054c069815d1c3211dc8b88dfa82a7054c1a643958dd21b021a6c03f27ba39a20a9c03f02a605749ee8f8482a7131c02f84cf007e11dc23185d515fa42ac3cf87d50f42223c0ba81310c4a19cc15991d3031a04940e8858f00be133c23b84630bca2bf488e80d301771444039c4370956538c28085c70bea11740a4835122ce1b0438d8564807f00fc0ae8073097a034c05d8db521561e6c424834c81772c4405d80d300be12f431284db109e223c5f885d5298636f205dc4bd08d2164ca7b80d300be133c23185d51c8901ce01f84bd02ba17a40398e7d21561e6c42492791f7901ce25e862501a60bac21984710056054c26d8c631cce2124425813110561e4c03694e7088a001427b84f50b5616b4405807302de17dc7244073897a136c4258793109201cc847839501761c3c550c2872cf517a62f484bd0c4a2c4455084db109e223c25e805f17e217549b486709543017c26784bd08d2118c2ea859329ee4da49a545e9805611c425e84db109220ac22285ad0b5e539c279884b0f26213c447884701a6054c219805f0c4a4e9c27a8005100e17a45f885d52c4a19c22f4c84b0f2616ac427888f109201cc31285e9050e02ec0b7805f0cd22fc423d8aa10baa530c72845e982621894427888f0fb2212c3c9884900e6423c175864d0e561c3c1ca816d0ad20a7c267847b15fa148c5604395a74e011c0988071229a501c2f4403f82ba0e547c280d3072a37ec1ca803f1cd117de16682fd851a122201fc0d3072a00fc7be90ab0f323fe417e8287059a12249918f0685fb017c26780d302a611a4231843921762bf428990ab0f3e1f542f582fd059a474c0da835320210bf688e805f099e11a423185e5087242ec57e851302ea04c42f5818305aa09cc14682fc872b18940ae85f71cfe3a1c219805f099e31a463682690cd22fc423d85eb15fa14242898e93098e16546928e4b15420b5428d851d067a109c1ca45f782ba) (ReplayFast.packedGroup 6 0x306c60a84bf22be476260dc469241201ca35fc0730cea02ac8998c928cf319d433c8c8d1512306a33cc0730cea02ac19a83330cf2346c8c093cb05661afa8c0c041258e517a33cd43f108e3fec25f80730cea02ac33c828b229a02ec15991d9182919e633c915f8566453619a8333051609f233cc03d086e50fc4238ffb097e0cd419b86792029450603981891ae144ce01e826914d143ce02f84cf08c5425625f91d8864303541904da3854609a42e282289ad311ec6b44da18e8a52fa6b4c5e70c3d35365808bf69a6711c4a4a938f2405328619a83370872554a638c17d157d318e6c493df1b4d311e23582228ceb404433a47798286121c29e467580e61de46158675230e31c2359d19d00e519d63bc8c2b00e646743598d69005e1de46158cd7194212fc1ae835b06a20d7c6a68c63212a024c68787a10f32223c7fd80b1188e368c17484dd2766188c2bd867499af034c02247798976335c63886b31ad21de42388d3302da515497547799a9a01143bc8ca10f3212fc6318a7a9ae30ccc198842b053e0f52699c07306660cc4215828d07a934be1998331054a34ca66bccd71a9a07046974cd78d6635a40158471066a0cc41758045194212fc0218c63202a1e9c3d4882b0f261114a1885ab048e457c697477998e2425486f46b399ae35c46d08d4d18c612fc05386b300e60d741af84ab0ef230ac02190150f4e4d0c280859b0f3601949e985671aa205b48f68c708ef3335c6b88da11a9a318c05386b300e6461c3bc8c71284200b43d3879b012642561438af298c70acc15e8c629b43368435993429b43335c05386b3086e0d7419a835f066e008c032828d1ae202ec6974d7199ae1acc92c80a7086e0d7419a835f066e008c256806499af1acc66b8ca11ae249645fb4d719ae222b461d4d71ab123684256c4ad1ae13686a308da099af1acc8798cd69b43408493d82471b42425469150f3895a170c8d2509588de009c1114da1866a0cc42e7822c99af335c6974d81819a460266bc6b3086e0cd419b802300be36045178c2b0082335c1438da1052a31c26d0c0271b41335e19a833119ad368625c846f01261e643ce879b10661e4c424845900da136424085090256163c8ca4d718b8611dc2264d5ba02234ba699c42b07a93366159961095fb0ba49d946b3a02234ca039c07305d6404457e80450d6635a421b8cd9217634ce01e8d2e99b340443598afd00e60bac0228d69145e30ac6808cd900be4f5c6c046b399b201cc175901115fa011419a833105121acc5178d1b006a34cc3d0888304de08b42d592dd160235c2699cafd0d6601cc1759011008a28bc68d9617094633b466c8289012a503c0b6878119811ace0398cd905121acc679d18910911acea7a86b300e60bac0738cd90512404457e804508d233cc21c805f27a2133c23190bb0566175401280930f42223c98b8b011a6600f46b84cf388d2356c6d094f719e5368644991711811356e03982eb20222bf40228853286a356a66cc6b3189e01cc359901105d62bf40228c5d05260cd41988cd89a130cd4198828719b3313c01e8cd78b9608ba580c33506664dd257ec6b300e60cd41998b0105662bf461d82bd21ca31e257ed01100e6335c6438ca105123364424879b012a503c0b68afd1905336666b94f7190d335e58082b3202201cc19a8333057a318c14490e527663424311849b094e3684049940f0002336466b4da1897e022419b87a10f36220c424864d287e1374395858f0ad615940b685011ae245ec2388d8518663fbc6994c63866a0ccc8728da0988f3284a1091d927be30aa580c07305d62bcc1438b01188e321c25f8d0f18c61372687c849108e1e6c7fd917898c7311c2c88d0e988f01cc1758af3050e2c0462382eb15e60a4c6464c47897e311c8bc80b10f421e6c3fb884905ee071c26e4c478f4e1eb47fd879b0fee211c04a82f703961372580c6b3188e30ec25f8b0101623fec4238c6309b9424e268822121e6031a827c6850c3d40861438ee2a0230a6c771c33506665012722d1330509382e25c917a8d671acc03982eb2cba299614c8af28d670a6403982eb15e622b403982eb0d6629940228d1a9a570a5457946b38072299419a8331066e0aac11782270c0e183435980230872214c4e946b380720aac19986b3160b028424d91408d6701cc175833506661aca532c07305d6354414c8a6500a62bce1ae835b066a0ccc13e82830c760ba2532cd51066a0ccc81286b384fa02dc072441980760abc5794073883201cc3598b0514ca34ac5448c8c9aa310dc01d90ba9a5729946508c1b187632340e0c2a10072070260dcbf702a6324c8f18c8c94cb299460d90aa9a4b21249ff88469837306c532817129893396235823499b32bf40b692ef0129306e5328c1b19ca42ac84984bf24f23362672c333066e382a60dc35b06be06e20bfc17f15f929966728c1b14ca12cc692878f1a564cf45fe4d2b94ca010c09893a728ce11a445f8cc09a4b299425f8ffb032e34923a9c46f0ea534969b391e7198e33745fe4ce598360d6c1af8333066e31042aa81b902d53376019877899a3211ca754809866a0ccc4044c638b2e31fa60dc18f097e0cd4199828d04fa0acc0588c039ff65992582cac108312c060cb8c3a95fb0d6c1af8333066e058e0dc816295e70cd419885cf045d)))) (q (q (ReplayFast.packedGroup 6 0x1f1e0b887d32941169e02792ec810b02147d090810b4d1c4e0cd93688cdb4a7c7fb95428b4f02147d0866d1c1a1c4c7d787c71cf6563c2808f1901d605ccaac87a10f32223c7fc88b11da64c3c0c685a708de3ea4a818bf125ea474c7da85d51f660acc98b45a79ab235540428fa11f5e1c4c2cd866d0a0252044588ed30f8e39ecac78f1902e612ec7068029144e4ad47d490f3293e133c2d285110b8e459c2d348b19c1a1f1c73d8713010a3e84ac78f192ab21e647fd84bb290d1c4e0428fa121023ebc7a787c71cf6383409881750e2642ac3cc879f0f363fec3ea88492a62164cad2846f03a23b4c97f8fa890ff063445847d18b5621fca7547c7810a4ce47d04713810a3e84840866d010a3e8445f80e68cdb02142408fa087e701249d140859f5e19b473d80851c1a0fcc76984710e263c643e3943b09e64eb42c7859b292e065c7a747c78cda39ec3898f19030215540428e0d07e63b4c0218471097e12cc4148831105a3fec3cb884b015a4e9ca339489031a3d3c095858f0ff208141d9856a8e27021470683f31da61c4ca7388291ff6550a389c0851c1a11c41f98ed301d612fc018819b2a864e743d380fd248919b61f98ed30cda2fac78c466d811e4f4c0428e0d07e63b4c018817d0cda13cc2cd93af09624bbc7d78471097e46643cd8093050e4ff2336c08f27a605f40428e0d07e63b4c018859b1f5e0384238943b097e20ac8cc449380da351c3c843f387e63d3c02284b1092639ec0c392c089273ebc0428e0d07e63d3c02284b108e2166c249849f09a2351c7da88492929124e7d780851c1a0fcc7a784bb008a11c46aa8d5909263c64a2a9558892712c42cd855529624ebc00f80f30a064c021f9c0851c1a06f49e98faf008a0fcc8918f1887e706049628f78810b02149e984b300660fcc769937100890fce04284931e323d3c7d784331aae354c088c18f097e03ac0b78593264642d4b1b858928461f243e8871307e619b43d581d127ca4b6409981111179124e04293d3096606049e34085810a3c640be84931da603440d287c382864a9a249cfaf092611ac7d4814300b244647bc44939f5e021478c95d7230e39ec2aa817d034635546ac814320d63de42439163050e00d488c941f0032553211fc4bf011245ea042d1871cf600c40b980850f863b4a042c1431f5e3554068849308d211ac0428fa9293e41ec9e88277047d124e2a68faf0976011407591871cf605cc044803108664c840c6930f1fbe1f1c3e48287105a124c222862327694c86068859b02864c82ab0c5150a85537e0758198a7a73d3c73d8b111f5d169e21b84ab27b615942d394dea2b700740b54adda662456c384941e889f0214040805726610b9e56e844e84430b9c11045598ab2155c8d444e989d2139c0b453c7a1fa3de239bc01920b24392399c23705da093a11fc23f278d107e399869d0e6d10761f69046868f107c1a3841c97b70eac2a74ba997522f6c9e98baaa5db4bb4a98555d80760a7496190252ab7061c0724c0398064b62891c19122452ea63a38ba897471dac5d15559805a56aa9accca126b145160de815c80bb097402e4a3b851a28ea12cc28b04b1403621a900ca14f00a48a24da585363692090d11d024134be26590a694d306146974a2982ea28a219fc03d14d109b6136833e835b155c0d64bf180be2fc2aa9c00f2ca535be31d8d6e9a430a8c6904cf980e633e26c6c6751b1902be26280aea94b1bbca5252018b5e4802445c4c711154d2e263934aa65300449945353894e4d4aaa0c721095154d65bc957117a11e960cb87a4aa5f069406a907aaa4b00ec9a1517f8a0245faa4bc4bf00864e44a4b54f3897e065c9ce51eb856647aaa51d4a311254ad623784c10a9a56ac9b487990af24ad2891d3230b2605bc0989122a66f189499b5213886a5a6a8e7c46b20d5431e0178c4688f311e402c826f0b96431c8e794f3092a484a801c059200554862439064aa3b1214876551799ae032c814551588d254922fcc5b70bf1543e01d84acaa0f12cca6cc18721f9532e0678044a98b4f2c883c2b3220d295e868805b05b21a5cb098a56a973054c02253a3897211bc9d15091a5ba4244867546b8d0e34c48a554158c4a50529adc4cb26b503be03080ef08c204948194d6f851a35baa34c2891f0d501e7958fa9280e3f4a912c011244944fe149913ea8c30ec4141545f9e1e066c7645453acfe08aaa15c683080e1d72a10c011002e0202a09c40528d1503e3129378a80f0a247ef5405a77a08029ffc3ff05052ea65ed8ba927a71dac9e94ba98ec62ea29e9c77117bd4f1e202957697471d8c3b48ba2a78b39f40278e3499ab00bc66a8096a77b0a247b7523f805e48fc22353b58b562c0a9d9c42904154dd614c90a4a6d300b4907907d2b554d060ba87d321554c760659506a623475c0225269805249a2977c04501c14b4e06a815ca58f0ac4a3d52838316550292fc1852a8148c623488bea42b009c04b5205831e4d9a8fec10f29e252ea8e1cfe52762094a8d9c6f30b3a48128d3ca871515469631885a8a32b14b4a095189818a10140614121899e581a07ac4ed024203d28c0c039277935c614793c48eb3010c3ac4c1b80e6358241bc8372b8d1afe33c80730cea02ac35f9133183630548c087a70f3647b40b68d70a30344cc03986750156) (q (ReplayFast.packedGroup 6 0x44cc03e86790d7e09a4483862501a60cc42298ca5015631a45f78853005622042d5822905fe42fa652cd6110a6317465a8c14920f033c06a86bf807e33e233cc6790d7e325c5448d288d7f19e403e8c970d7e326c6118c6909960a3419a833304fa0acc83890de8d7f19e464b81c11a5119e664b890726e219e433a864100fa325c35e86ab235616ac2e986bf194a2fbc238802b2c4546ae64b93710cea01cc1988ca50156313c13491aaa6e319e403e86750c4a325c8998c0926d2313c9f79382a6d340c40394d858b2253aa652cc5d18671afc68d467980e6467464b407d992e01f46528c3304ea19e2652c07d1b2601cc64b936918f2437c3cd8849112636148e58ca5097e13742c88da6a6d301f464b8d93120f29a4039467980fa364c33a864100e6325c17589070cf229a463c467980e6545433c52ff8ec6271a286c50d21bd4a9e11c91c2a4330af42659218a2b3460c8ac916ca4bb195c3b189c4907f11c4a8945e9897a21f441f8ffb057a34bc80b80b10b0217a28c2c0352d1142f62508462a173190434d5083aad24d5283bc02d217132a604c80e6992f01f4808869a991b23c45a2c76b11d92bce44193c094cb2c04579490781a6241a517ca69183501f634b807d145e2c045324a6d8976164426e90770b0d28be5808a2f18d2308c64d90df00861e647fd84c9066a0ccc5369014945f28bc63f8c3b17de12fc0218b451ff62fde4239176968b0cd41998b44945f28bc0428c8f181e12fc5ae90de968b29b4a314a2f866a0ccc87282b3145e2fdc61b84bf1a1e45da517d0df03b21e843cc87f71ff60bd4123909519260cfc64641d988e258c203ec07d006a09bc19a83310526089a03ec6930d2e2d140198a6519ae014c92e8a2f0196306c85e807d03b246125a2d3df066a0ccc8728b01056634a45a28c611876013c9e5846b210231725a2d1830f3621245a28d89192e312e25f9176968b12e43cc879b1ff6212480284dd0b2232a2206c7a102c6220c279840d0c9d207620481251fe21adc28a4639903a003c23b921f093618e4225844d09ca46a251fc4710056010c25f84db279652f4a898847046e0dfc7fd8a3f0e6529262378043097e136c522d3cb297a5444423823706fe3fec1278a3f815a1f8451ac3f1021e415a210c471297909362388444848756e43814225a6d202760a1809c8363553c740409d947e02720b1c02f2106111a04ed5cf07820eb45228389146a0f0c1e095cf013a06c4121822529e6568c1d683c5066209340b18017032909362b4852f0102113c02b95ad189506c61c495cf04860894a7995a307820f0c1d68331049a14bc51f8a35010250840d8805714922d142109371089d2d162178a4587f2441251bca3925fe28da51fc389147e573a521c4970ad528fe1d683c12b5528f659d92a7168909361c495cf07820eb4ad595cf04860894a7995a328ce0cc412683f9090e14ec37e844e849b53cc03395a328ce0f041e183c5049928d606993d3085d093651c8a35148a28f45218a3f146e0bb411b876f04995786394910aab9f0e248298242ab5b05cc0ba8cb2ab57559c88255a3875a0f0c1c4824320a614ac1e28a81227d56362e2869a9897310c0b78c4aab13227ca9e556787f20c14217554d87f20c1c217553d87021c0aa79c21f0485521e1f5839a8e031c04abf54678a6214dc1e183c50ad1027601c809ca84712fc238939ca7cb039c66b80e2a7a70fec1fc9300a76b11b409753a9808a3e72121c3c1275207f429a8537075a0f141e1852b15024da49da82430c394ed61c482752769090e1218280a76b4ed421753c7806651ea9dac3f905014da69d481fd26d14ea61e183c50ad21ecc1e183c5075a4ea42b5849b227d4ea6253913ea15b00cc85653a387f210ba03ac0e300ea0322921c4c924854dc637e8a4aa6d30e240a4535f86d258229acc497094a19929a7c4712bf522d60fe842e873b0fb41ce4701916a228c3804925924a008a990c49d2a7928f651e86c914854c0602980c0a5ff0bb451a505fa0be094e1c0823704a54bd61c08732a5830bb484d52b5803a0a12541c4b50cb90c7624a831c94a3532c0724a4d80ee1872525ca4d150629442bb8a4a950715e42bd8a828363078c0d852a78ede2d1a952cedd046a38fa951c4970946159a84dc23729592cf672f815d1cb12cde2f8861c9503126c84d4a4d95162a042c18a4c96670a2c88241b187f606c2524c6f907fa2922126c3812d1a0932121c3f90df6090c52441b182c606c2578c4a500420a12574cae915e22ccc2c18b3c95e315ec2bc8b3695d32bac574857715e11fb640987ec836f11a40db529f82864d7a93ac471026200aca795245809e300a911c46b0b4d044625f84330b121d2c08847138a9a1c4a8bdc8490695407601792a325b11e9626487a49fef34c47ff4fb580564a9486f4fb389660aa49a78faf8026488a7d4c033019602827d0c19726b53de625f8829105a3fec419884b26ce52342bc84d89e9f0b3c89e4b05852a2c12390c7210eb53b4e1378143223249d489b4785865a0cbc3c24e7b89a24072706c49b2751356682c8409036606e48a5811f02d11cbe36593550e5e22826abc6a70d6a174a6aac1190369354e1b0835304f133469b3938f15352fae06593588fa705c43e948bd805e4a3a458d41d19a11f4e85a87992941) (ReplayFast.packedGroup 6 0x3bec25c8a591ba611bca7c4b69a92a4834ae345e996d217a47204b6982362da474d80451de611e477c8a591ba600ac2e2969f1df52da677984791df22da47fd884714b2374c23c8c3b1df129667798a5908f23be4a8e8ef71df6545c25c8e9b18b22da608d8ef5200a433c15991091dfd29667798e410bd2295c77b45e988f23be48638efa88f3296477985e91d3648e466b84791ded17a677d8a591de600d4137924f0236029c07185e924723bf22f4ca591de64f7c77f811b1dea09bc2f4967125b929665b48c7908f6374c08d8efb1de643b477b804508e2039414a8a5898f339046e98b691dfa046c77a91e50f3621240138ef31df631e4647847127ba3bda647d49529f63bfca818e9a98f3046c77d846908ee53ec77b80451d352da66e9811b1df62da4073847b1de631e41568a5898f311a423892811ded2da677d811b1ba63bcc2e282af2052543c0728ef708e211ec7798b6921e617fc8614c59a71e0d2a62bc4b5053a3ea261bc2992049104e2d584128237046c7794a57890a45c208dc11b23c63bda08dc11b1ba6099c01a8cb3195e295c77c805908fa3fbc10980f5257a570cb394a578236374c0698efb14ae33947204a578236374c06c84b32045046e61b8e4102364ce477b411b986e390408d91d71d351fbe2688a5682373bec238804327963bec61b8e4105d632b4658811b0b563bcc13490c2823712fc02184710056111408d8829106220b47fd8797109602b4a18949507e2043c11b837f0fdd30de0138c571dfa1a6461b879b1056024c1438c8f096231647948ef6986f009c4248c7901260a1c6478efb186e525477f4c8f98ae3bf477d8cb3195e11c49198ef698f3212462c8ef71df611c411a879d105a009c22285ab18ae3bf434c8cb3195e525477f84d10c5e4cd486c4c5998ae495c77e4c579df6054c77b91e31de530ee4498efa986f4f547794c33a7aa3da2607c039013d30261c186c52ad520961fe914a80eb01d407343e9839620941f44be78d9213844324b05880a44ba544c6d11fc929a6089813894671b7c1c58342824f049ca284a2f822e08922e7d2c50966173c92992990ac65682514c275249d241e0c592be901300440b2407f80fe015c02a8c5880ff01fc040826302751afe19f8a288d7b062452046b39ff61d620e0c1c1101208a2355c46d29b50cd631284cb10890706114828d0d661afc0e0822918d204bc2348679184611b46bd890719f219040db86bd0d721aac1ad8351066a0d7c1988a2f0ba609a41138d991fe2003c0a4925b026228cc3a58d92945f0cc4a578d28920f19e411480df120e540c6c941c18d66070469446bf845229a458241c1838208a2359c2290d66475c11480730156313c11483270d6708a403980ab0cf21acc61d8bef008611c49e5915f189d1ace0398a69045119e6114833506661acc14786788d6708a45608a89145e363435980ab0d7d1ace63486b3045128be0db822917ce28bc62e4be7836e358411480d318652c160db82291ac202ac6344a6598d233746bd4a1d809e4d1a404cac11b191ec67fe8758836f08a40db833f994a08a219bc189237506de03991331a51019619b806518d105fe3a5858880cb475c0bf8d51095e0d741af933d00c905fe01d8cdd194229a46118c9b19f205fc6669345036e1ec219bc07320620cdc0398c6123960cdc6308a1d17de30ec19f8043101251c419b8c611ff6211ca758c7914bb4d0c429c00f26a120262c88c7e867f31c40394337866e00ec01e8c4e866f0cfc069833726d22fbc2378675066a0ccc40482cd18f209f41438c08867f114c1ae835f10a61acc0324337886e0c9c85d845306ba0d7c5448064864f0b348a64229866634546a280730cea19041938c8f008a34ec01e822918ae033458242299a2a351433a8641064e323c0228d3b007a08a4607833f1a7e11bc0248336864f351419f8d3f0452303c68a8be7064e297401e8a6494bb0cfc1148d45181e34fc5f3832714ba299669d8a498056292252ec33f06ba0d7c11480a700ca214e21b90ba867f214c19f8c8e90a7351433a86411a2a0114650803d1a750cfe6a28a5d18ae08a4607807318e219b465d4337866a0cc419f85cb048e08bc143927a8453345419b8fef1a7e345401a8d45066a0ccc198826f230a0cfc11385ab1a760a1c2358031088a20c43d1822910a62c1252ecd1500723284695485381ae214a114c09318ad02ee0f580c280fb02ec114807d050e299434d485380e63512114d02100f902ee05d807d050e08a435fc0731a5119e652e933c845310ac61b40bb80fa0a1c19a833101761a640e0913304d236341138229001e18142f9867918462fbc60a80ab00e519e68a08287066a0ccc6348d61025e11b414190bd1af501f664b807d0cf20cd49358d8c80fb325c03e8ca500e501f64298c970cf201f4691815d0d7e35ec01d8ca09a47325c652c42b051a30de199833103120f52604c0d3181230dc65a91d718fd302621a84bd00e6034c1ae835b06a20d7c8188c71181232d4621854d0b2202348b2485390a6325c33c80d300fa41c469190bf23ae329285fc15d0156475c6275071992e01f433c890711192206267805f293e17f42334853992e01f433c890701a60cc40e0913304d21afc429888127a20bfc11485f30c0a43ca440cca501563182429cc970382))) (q (q (ReplayFast.packedGroup 6 0x3ca635f8f1c9dff166c6678ccd053e3bf479680ab1e3a12ac01e85011df616fca494efd89621d1493295e70ad53beea22961909f61cf2779c635197f0a6c6654cbd8dfa1bec22f4c85853618d480f8dd3160530ee1438c3b1e0d2216a6b8ffd202d1afe8dd83218aa2154c8d494e2863705d40b9811b0642140487a874502da46ec2a98551110a12ac01696a306360a2433a8cd328ea3c2218dc173005a22140b6817502360c848dd85012d46154c2a884ab0d7e0c6c65f94751e010c6e2cd842b1de614048dd85530aa212ac143831b190a51d474e4885864211a42378884996f12ac2a88553235211242838cbc910b05d40b9811b02da46ec2cd849f0aa21404a40816d0ad216e44428cc719921cf2442c501290216e4255844b001e45c40b684610dfa32dcb0c432182ea05cc08d802d02da0c84442846908e211bc6608cc31e1e3c6c2cd8ef71e3e535c3cd884909763bd426e4ef98baa2fc265ec49f094e459c2f28cbd0b513bde258874524ce51142b585e5093e469465ec01908c522160ba8173023600b40b688850c821d1433a8cb90b3612ec65e90971deb16447914cbd896215ac66182872bce49947814cb98e8a166ca5f84f3190712ec92a4ba990920a1c597488582ea05cc08d859b064205cc016817502362ea40b68885190632f465c8f0f147e3a7a641c02d02e60a2478f8ea71962539c07e94bc910b019c0478ba901c2024c3cd8849110a320c7508c851d4e5254a1b8ea909e646c474e86372c312ea60228f0f2c523c7a190c17502e6046c016816d05d61afc1468321175210ac2cd831b046a3a84779c4bf008652f4a1f812b108e450c102431b8b3610ac06a933b040e06ac166831b27a2091c77b8fe2975311a4238846f19863c6c2cd96512cb63c0a190d49108565834a378ef3064211c42378cc31e3643d428184fb175213342f3911b20b21a1a5d4cf2319860e941cf86c10eba596c5198ba8864310ac77a8321046a4754750432185b20c82779c42b28de5834a488ef30d2e3bd277bd51119913bd677a812f1e6612f498490f49deb10aca378cc31e4212ec87a850309f652544238f031ff60e94360863d206e0acc16691d91d413bce215847108de330c78d859b21ea140c27d9277074a1b04b2d8bd78f660d0c84e820497ab2f545eb877117493a6e1ab83530371374e2a8849f0bf135eea3080a49a7f0fe41424c898b5654a23abc73b0cc50d067558d7b068238bc14a8c89092e008400a80a10eae08aa644c021002a0a848e04c87876e0a0a1a0c341046234fc7564341804200546438dd3068208b2643c43d087632246438d509c831cec15693589a7f10dc7578d3f0469374e21b8eaf08723ac4123826f22b237026bdc43d0876322464385c91aa331e43604d458cae270269fc4371d5e10e4758846b1d6534ae252849724951cee39d8741221534a610b82db2b09348e14e84b50c6a199496283bf181934560c5859e9a0716545314d0188ee13fca404cff847a19bc83a4cdd87f606e2662c23705e2093a65dc0d52962069400b80c08cef1d2c8d18677092217542c285092ccd221625f919890fb00049c8407f8d2e09d406e919700fd1e8e14492dd10fa22147fd87a3202e0004a6b4cb380b211fc0414cb1897e11c4a1e4caf8c6a12d42544cad8e220e72655c19b2a8615346624ca5a48e550a3abc26f01c91416924954286073cfc1188c311cb908c614483031e7e329410a830305123cfc65282871bde08c47ae85051eaa11b465582b32c5640dc08d863b0eae3da2655cf3f08da00b4655801114c2046c0b9875701223da43cc90f11ff6401475a4cab9a02341487790c5048e09748b687910f1e1e6c7fd92eb200a05cc75a811b22d2432a282c289060637bc1438f3f194a08c47ae803d218a59d47b14231842634046828439195644fc95d8397073e046c0b985051eaa00f423b915521de431424a92f10462049c2304505a5d61e647fc8504995737bc311849b094e18ec7b491551eaa32ac0088cad25d605b40b993f1023532b63d08799111e3fec9018eb517e217547b584c7298532ae24d91551eaa18ec7b484a72c7a37bc63c82131a02341487790c5045e09741a086c1195a4bac3cc8ffb24063ad4655955701e232b494695d4995b05b40b9811b074622aa655c46908da3d74288949e994b16ac14483031e7e33fc68182eb1ec6172c7aa804519563ad46528dee99570a241818f3f006a3d8c2d5808f05d64f94137924f28963d72652c4bf005e11c46554c798c7e0e9489f4303850e31e42e182eb191e171479e8303194a05b46708ee30c6a17042db86c1074a1cec14083dd07b60e149d14ca58b564bac96a879b08e211ac4248de51e764f7c7a094eb0aaf16447a143038c6a16ac2ab8303194a4b542388de48aaf0e8c2ab80f3050605a400c816d195932962d5811b194a0c0c96a8cad08d6016479d4cad805e4bac96a879d08d211ac4168f3b088e144423084f3093e13c2652c5ab002e13b40b992d5199611a423585f308ca3cea64bcc89223a33d2647c5c51e7131e6143922682373bcc618811a98b3011407244798c6a303425a92c50b8a0efc332411b88f20a1c08d8ef51c820a247798efd187718d42e28b0294b346240da45ef80564844a1845e980c617bc23144799de617a477b84792b3a390223cc4791df2) (ReplayFast.packedGroup 6 0x2bda33dc6f3047a3c4443d85dd20ea1a7c58c867b0c062c7209cc319205a1c2c341867d154e1ee41fe8b1507920f1c554813915da2c3c55583750cf62d0c30186110c1e2cfc57d8b2d046e1ede0348acc8cf70fb49b1870282730f1c1e48aa9063240b4385867b0d0619f45638429037a2a9c3dc83fd162a0ebc37c807d050a22ec8048019002603841b68067021a59cc3088a9f06ea04e43db87c1102222a41cd870307d62ada54fc6f306562ac45518a9f155e10741f5823d06ee58ca55bcb130c22183c55b409b8136428255bc37515ea2c2c5628b0e95531b5436886cb1682180c5a547cd86320ff41e083c70f722a9c56381ff037a0cac58a87cd15522bac58b8ac9021e0dd45868ab900ce04e43db8ab7279e2ce255cc319075e2a9c58f952d2142026c45d80e08f9b1f343dc8ab9029e0c641fe83af078e0f245538ac702ce07fc0de8b1515b62c9e6568b2390321f3c0bbc31b02ed2c86850952c8f9b0f041e383c90f722b1c0ff8aa7075e059c55c814f037a0c6c07d817717161f344088cac95730c641fe83c1154e2b1c0ff8b1516a62ae258fd52d092e12748a74af9820203f447d4ac785320c6455380e3158e1a0c8494aa7aa5a079c1fe8319085e0d5c1e383af154e3fc2565c31b1596395a573c90d159f03ec4964acd8daa470a565c16f1c8d2a9e3418723154d1ee61fe83190f72079c217835515961a0c05c82e895971ee40f383fd063210bc1ab83c7075e3fc4391952d154f06d40b4801d21c91ee61e383af07822b3c55387b9164e2e12564c3190d062b1e14d869a956f1bcc59047b9954e0f241e383af07822adc3dc810f16a203ec57347b98722183c3088603063222540de83fd158e2d7c5c38b7b17020dfc03486cd02721edc3dc887510be21ac334875d0e1642e439a4ac795922b2c56386d50da22e62565c0fb163d2b2607d8af8958f0dd4562c23900d2470a55bc5fb16462e0a553c3af06320ff458a8acf159a0e4444a81ff15960f045628ab7078e2a9c2bc8ac90a3604045634acf86320ff458a8acf1fe12c8611e8a34962b07e48074acf875e0f04567837707062b12567c3c9078e0ebc18c83fd07822b3c0ff842f071a2c54590833b15892c8659080fb16a12c860df810f01f62d7c5c386c516421f04a5d4b21827203f40348b7d0a4e2dea58ac33b16292b3e1d783c707920f04590870b159e2ca45bf8aa6959f1c2c6048ac5159e1b2c3b79082981303ec5c38b7f8ede3022590cb7f164203ec5654b2781f62c9a55dc0fb15753c4608794f096a703ec5a94b2381f62c8a77ec3e5046e0de497c4ed38c5e1a4c3434de3825653226ebc21d206d36161df82849aa31bf47d24cd3a7aa49bc0224cc99ba639ea663c02f29ad2ffe15692a097fb154c38d856c96bb12fc8cf4a8b98f253fa18dc16d02ea05cc08d831b16ba37740168cc71bae2a2c5fe8dd918961cac3a28ddf1bc6534c7884bfd97fe2ff402286350536564c5814a8b9bba00b46638dd7011e36fc0708cd3199236146ef84b10536378c6a885911bc251243a5859b151536166638dd717fe2ff4144859b218e15a46ed850309f6375463c965b0d81334e25f87451bbe3c446f14cc799a61d146ef80ab198e3762669d4911bbe02ac664cc4b1bb1331e8f18dd49897140487a4b5d82ea05cc08d802d02da30ec5ae8c4a8bdb11f42f695189897166c6678ccd1ffa420478e81431e26312c02287991d4a3fec783803504de4464659801900823c9480b90051e5e0acc9dd4c4b9e26535c7964c3b95e62d760ba8173233a046a579c17502e6046c61d8c4b15e601140168b5d0512431c0a18cc71e56016488c8f0c998f535c3cd88490512431c6638ea3097e3c42663d3df0b22137425f902a96bb00b479a8ea7097e2d740a18f09006a3b4c13785ab1966512c7934af3989630ec0b9802d02da331c2c78af31e3e12ec65c4af38956121488b91710b563c2414494d719722bcc3d04cc79992420479194d70f3621246698cc727be36147904cd389723c42664c67519a63bf478f4cc79e36331c6648efc9e3312ec788c5911973500ca6b4c4b82ea05cc08d802d1e523c3c65c879b1092312c78c4cb982863c0401a8ed304de16ac659944b1e21312e0b98c3b1972312c74f4f29890a45c47804efd895600dc2429117089616e42e384ff22ce1cf42b54cb999ae32e261dc16d02e605d408d8c3b210248e47814d518d264f2265cd0811e1d30ee3208675096200b43a284870b3632e42b5846b093e128c61d8cc9190930ee25887450ad6127c65e8ef697af3fec31288070012405a31bd24d273e4eca18dc637063605d40b9811b02da33346338ccf0b362f5c3a294bf09e6140478e8c3b1e4a3544a1b84691ded35466678ccd050e3bf47834c3b88da30eca1b4bd78b36333c6668f2d17ae035421580ab21aa081c99d8f1d028a46ec854849f26bd2f5e6678ccd008a3ca231bc31b00ce05d40b9811b005a023c0b680a70086166c5eb8f1301c2408479694d705121e647fd90171e5e18dc87a872b21d202b480a818d0566081c1d983c9227918de02194d70f323fec80b8f2f199e333428184fb1e0e18dc6a850218b36333c6668ffd89623bfe3a28efb0ad610f424f8c8497af166c6678ccd014e10ac77f8ffd1e5a12c43a282a71df652fcb0686a917ad3ff66678ccd0156)) (q (ReplayFast.packedGroup 6 0xd2c71280d71d25036e1da8757016a005421c80db01ba0354749929d1b7a38fc249802b088a16ac7f08e6e8f0728d43f0824e876b1d5c05a84390f06029c1da80dd253a08d21dac7830eae12942518497004212740428785076a21a40b692eb0f323fec80290cf05663f6c87c83bb04fd21a61da87830f0a013c2628757005e128c00f886925be06340b2819b1e6121a61da8d991b3a02d42518497087a007c18d816503d23bea1dac869016a1d5c3c18785047e230c04780a701c211ac0b680850946007c579810101fa05a447d88ff075a0ed403d88fd11ee0bcc47a48c388d61314017925490d3023c3c180a728da02d23c2c08f0f06029c05a80e102861e140478783014e02d443480e0914703fc4824791894a125c24e911118751e1621c8f8a8f0710e43c28f8b0f2202143c28757005e02d421c88a301a2011494e86411f2234e469b8e0109721e0c143873b19124d62451c7851d8d1e460478757016a10dc21c87908f0751943c1943722b21e643cd86d3049220cc4248b688f0b1d5c04780b50f0a366477580d101aa2b2497747858eae023c05a843708721e143c8c0dd01aa4a7495247858eae023c05a84390f0a51943cd88490f22228c0688cd3253a52548638fd4914748e40704791808a431c7724785810a1d5c1448785008a3bba3c2c287094a008414185c5094a125c01080152be11d5e05a84370042005421c8fc31f7a12e43ab80850f0a1e4474288a31dba034470b846f004e4e04a8882870512091c11585c51f8d228e3c88757016a029c0708785028621a600d91188f231e1424b94d88f0b10dc7c14757886e3e0c21b8fc308723ef405a80dd1c2e11bc06d8e85004e035476e82eb1aee35d425280af0f36024c14391c908560c248ea4705894a125c1538756892710e47bc8e8c826b4e7ca6740b5892e005405a813521c23a4a09ac0b509261c146de813515b51c1624b801521c1166624b84391d1a387c0c292c8892702d424b80150872124c8708e8c8927124c015813511ba230c21884b9009223aca9488932a2220dc92a860f108e2144379859d0da623b441987852af64fd444f88a110ea2f9c316886a892702d424b8437002a43847424135886e10e45698492816b10dc21c8ae3026a02d4249d29d1f7a11bc70b40b595c604d446e80b509262394475860f0bfa184c47688e7119e55f4363859d113e229c43a886f29de528c2da449391ba181447540b58946125c21b84391c2e387c2cd8d47016904d6571843708723f0c712929d1f22237424988c508723f3c21b8fc3037a128c24b8021002a006c00f81350b36351c9f687910b3245b4434824711461c14476852d0c12514c2b3449388723f3c02484371f8600bc2518497025614d42494ae395a62b6e24388dc95a7005400d923c95933674562c43b15172a2c7204abd898a4b7a55dc357210d2ae67fd9174956f12ac2809498956b18d41d1829b22b60a0a558c02105052aae0bd8aaa955f007c0b283bb02d52aae0d28da495530e8c14d93f8954f1e9c4158446954b1424a4f4aa3a19e4e3ca4a44f1801e004428884f1093e118229dc6f70a752a7e95a81688feb0b3465d40018512486415e80010fe922ee6d7812f1bf91f361c6831511291f0619f81c1036e33b236bc2130526516a181c3031e95107e4c687711315087e02a968e8293043c1f39056823b052408e8ad3078e0f0410f4149883e0522180c3f9060210ba0a4c39102922dac08e8ad316c20dfc5e086032a9a17ec5dd8b77177a1ccc36b859d0fc62f1442186cd0c8e16ca1a3c6d1068e3f9236bc3cb078a087e10f8b30868f4ec4399421f81f62e220a4c11d15a629fc0f38b5903fe2ee40f98b310af203f45da851b1765047610f8537177205245c48225023204741a341498a6205221a3c347176905261c8814906e62d8453f8313210e0e4a0a4cbb302922d8420fc6111781052636b814900ce470c11c8bbd0bf62f020a4c3910a4a052429b8bb502322ee41a3c57916b1087e0fc8a7e8397072c5b587c117120f3c0e58b6b17861f045c487cd1142217c5ce8bb90eea2f1436283b52afe2e5a0e5cbc30f822e243e688a920b6228442f889f10222e745dc877506fa22ec5e281cb16620edc5cb83e3208d072e0e58347083e0bcc3238b61043e2eea45dc3d11662072c20d83e307722e5a3e6cb9d17721dd41be87048f832f0c5dc8b9d0eea4d545e18b9d0d960df438047b98132038a380d56d11411a0625e91648cf714042b44659a8aa025220ec1f303ce2ba209cc82501372b2418c8ac7075e2a9c58f809b085204e407083fd0df201f433d86812a59026e158809b0d3504e656386f907fa10a403e81390f9a0c641d783c707921ee45538b1f162a107438086110c1e507c59086592c3a1a6a380c1bd02ce1c043e088bb01f62b8a45dc14f164d1f0655d870186ee1b2c07d87c1157a1dbc38047c18f820e743858ff08f83205445191dc883b0ff41e083af079206f421486f900fa463c1e38167090e2c8432c869b2c3a19a433e80830c22181c7f8870b083a1f0440dc14f16460e723e0cab516fe2d5a34fc38327c110765b98b95171e2d545c6841d047a206c83a467ba60a032209cc31907fa0f041d783c70f722a9c58f952d01361a0c33e8669162a40b4385813915ca2a945848b1b0cf60e0c1bf8b1d0c22) (ReplayFast.packedGroup 6 0x242a06bc069121d02d621b83b5016a3a140818e170f222ba444b8fc2816b058c3c88103016a10e406b80db1c523dac558938681b7040c06d83b5016a129421c887f0d324a7407388dd0c0a2c0a43fc4a501b6125c33085c50cc634dc69c873a81af058c06d83b5094a125c010843b18fe320474b80d70f22040c1da8dbd08da058c74b80b501b6008400a869901ce23743098605045639ba0b1c87f0f22040c05a843702c63d6470b93870f22040c21b892702c721fc0b18103087225c243fc16301b60ed4010801510fe16ac8e08e6e90ff10dc1da8e850f22040c6de846d0056058c06d8021088a45bc416884b086e0ed47428791020636f42368e99292a3a4a0b1c79102060ed405a843702c63a147308dbd005611b4024887f0b56471c222487f876a058c3c881031b7a10dc7428e6f009211b401580db00420054115824700de1e4c42588931d25058e042810301b60ed405a828902c51e4643f808508720ed474684371f7a040c3c88fd312e34a74097479190fe021421c879090ff10e46c583b51d1a362443f82891f162b147e9487f816a0ed4175810301b6058e07388d0820710e40b18f8b0872058c6c58d890876040c5458fd2820710e40b184371f7a190406d83b51d1a02d4081808505124f94468410388720ed40b18e8d086e3ef401780b51ec2362c6c480db00420054069823508d22bd413a812b02ea42ac3ce87b5105a3e2c68382270b560ce4223810309e603ac5768f2a8f2336246c5873b01b634aa0b1c0b5076a058c03984a3092e10f421b843b10fe39846898f590e7a22bc0b68791169a15b2457c0891c1521fe0b18437076a21fc742846b097245ec21b83b51d0a00c464080b500e61f14415844309e62bb49918e5090ff2c440b1c0db076a02d42528497086e10ec7498fc31b36365c6ce8d9910fe021456488d127ca1cec4bb866326b216ac0b186cf09ea41cc34985f30e163f6c4b885d7115d21fe1da8e93086e3f0c05a8f67005e034c77592e11e62013c26284a3003e05d443f92de959336641448f9115923f623e3c38d06011cbe01080150036007c9f640db876a036c05a8e610f8e060c7288e930e5e448c6de472f876a036c5798e3f0f8e0f3421e843b190231fc39e8aeb19ae1cbc839910b169a1c1c376472f8f8e0f3421c83b501b63a345758e9308d62bcc71f80b519ae121c4c9843d0876320463f873d13ae0f1c4da86410972060c72883bb1cc21294251870b0e521d1c39789d515ee157429889cd039a23fa57bc3b5016a398425184970aca163c2c44af388720ed406d8e8d15d63a4c23580b50b4e39823e3c43d08760ed406d8c8118fe1cf425184970ad615b421c8e8d016a398457587c71ca2149c749846b02de24723e3c43d08760ed406d8c8118fe1cf425184970ada129424e8af681b7128c24b801f01b61f1c2798d2695db125c21e843b0ff71cf4ae240db81b61fec1438aeb28ca1e6c424825f1e611f1e575828728ca1e7441694e50f8e10e4576929c81b7036c1438aeb28ca58d43cc47fb8ff610f421c8d891b16036c1438aeb28ca1e647fc84a5092e127457993231e562bde8888b4c95e7036c3fd84f308721f1c1438aeb28ca1e743da802f03063cac97481311c3e2bb60698af28ff710f421d84391b12362c39e80db050e2baca3287991ff2125cae293231e551f1e57582870946125c21e843b08722bb46c48d8b1dca3f3c25f873d0f8e42642c787fa8f8f10e457583b5016a005400d8469253a1f1c040828d01c51f1e06d843915da3f3c575929d016a0ed42348af502ea04ac77280771192060c7958593031e1f1a57ac01500364bf2576c0db050e2baca3287991ff600bc57692e126ce06345578c471e612bb61438aeb28ca1e6c424825f1dd52abe2518aae81b70a1c05a8aed01b63d9a576c0b508723d845758aed15e70a6c0224aed854e034c7b593b51be5249e70b846f1f852486493845512412bae21b82931f052ba621b83b51d0a02d40ba8f588683013c80e4241848217c206dc3b5016a10dc7308f5901b641ac1a042ff8036127417f831101892b9608089b695633f4c2368e2890d34cac4db4757894a2ac22ccc2b32795124e24b801501420f1c04f445b806254a21dac497002a062ca9f40db816a10dc21c8f6108d63d6206bc6610cc6466c83940b5816a036c06684390eae0ed4249845b1dca3bac06b8dd1005612e4a889529048e16ac8618ec681b710e405a8757076a124c22d80db0042005471f80450b321714434824724f921a61da8757087202d4249845b1c7e3a3474980d12d4236f22ccc3b51cdd124e94e80d71d2611ac746445b88720ed42cc8e8d009e124c74c8869097e128c24b849d09b64f2c42382b3106643e422d85d520b24c822ccc599009e02d406b8869094a2b94a628e0095cb16643ab88690926036c0428ae38056544c56dc249049600ac6588445009e12fc44995cb106e4f2c42386f310d60ae47fd887b23ee479a2ccc75710d20ed421c85991f1600ac569ccb1088a230e2d5950b2a2521a67c88757016a0ed474980d71c4a00ac21c8fcf094a230c3d387a910561e4c22294310b56091c43448c3a20e4012434c3b521863a4a249c0a701b6021405a84970926019c90180e11ff6211ca4a8785a9b23e42249c4cb01b602141da8757016a16648678ffb108e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x245a4a3c015003602040fc80828cb7245c05d896d061e0ebc25280210c06005430883c1045a0a141e485fb0c1e1a6c32d82e301c2233a32dc0bb0d360b8c070865a922f02ec4b6860f0c222ce42518437002a006c00f842b16a2251c4b488d103e6079c0fc891702ca23dc0418069063636ca4b6c0bb16be2ce42158b5112da07fc4684b51886e1294010801516a244fc1d6955092db108c05a897512da1da43b789791ffe25da5bec4a52b6d2ce624b801516712d7e18780bb016a0f041e3869b16fa07fc0fe8b5e96fb0ebc1e484a500422da45bdc68305092dde21b8acb11912dce21b8b578b362b2a5a8d4051cc92c6618784a500420c1c13f494daace09fa0b1c0b5094a008413f82832ace1a0c1d9839116d1036e1d982828177036c0b1843b16ae01f4349894d01762c641fc82e905362dcc1b48b7726b102ee4a68b5116ae01f406d8163016a10f421d8b73075e0fdc9ac85c120962da405d842f06b22dde1d2907296e712940108b6b85360a0a5b4cb6916d6280c3b18a0096d71da43b78a2496d32884511876513fd02ee00d849d03fe02ea5b0c3ad05052d465ab807d0dee1cec5a8465b91de235446e88e70472196a5a8cb5116ad2d7e46a88c516b303ec4644b57894a125c4a6829b0cc52d4e4cd890b01f624aa5a5cacb12552ce605281f301412c2e4cd867f921603fc4f1465b886e10e41b986d11ef63df423791c281b70a6c06d865b016a270403e8247094a10dc010867f05062ce468f8b0a967310f421d86030ca617044e189c520964bfa33fc021002a48da203ca8b0693101c341876084af10f421c867f1fd5094612b834904a128464da82f30c122a2a207c2f3151618244e942f38c0a180c57540db886e058c1798d3d1a76036c7208f6e81b702d421b816305e634f421c8f991a76253432d840b048e10ec83980db0c0a180c7cd8aeb08de380c1d28b3881b7058c21b82f3129a102c32d8247016a005400d8a8b0c12103c0418e0301b6274a06bc0d713ad103e05a894d08162ac454542f382c602d421b841505e62844647840e967317042e280150036181432a808307ae0e241a1440f886e33b458542f38cb60bcc4a68641016a2d2c0818b3916aa183c2fd8603081e1f6e2d88a250eda28022d8c7730ece280a207c5b103d2103a2d8c8ef0ece23c2207c40f082a0de41238437002a006c2d888ef144a275c509894303f61bc411c890f010601a40878c13255d16c62078379048e10dc00a801b0ece23c44ec8a15141a25140fd86f304721b342ce8911010616c4034810f1086304c3ed4b4b8cb625342058247016a12942518497087a10dc00a843b0036007c5a5865d1516286447585c10c121dcc82589d313fa26b40fa81e903f624ac0b2893f1216020c0a780691bb12d2e4a6865b0d262d2c5a8c60305364d625a5c0b505e2102c5a1d57112f92cc63b9877514412c7658e8a210eea28024a6cb3112992ce63b58b4312f12cc6252802116470f3cb20494d8cb6091c45b894c942334f420a8cf0929b10dc68d894c916f008400a85c50459196e598865b0dee404439d465b96622c64ab1865a8f23149c4f1465b8cb622dc5988b190c8202d421e84390f2201f43498feb1646257c508861313aa1cec21b84390dfa357422a89f096470df43b58a0d142a1b1c2ce949c8f23129424b86611686285a32dc8b7166202d432987911662196c2e084a5087a008421d904b050522de5988b19116e02d425284970876253c59c8b2316961be481e87190cc23b8c8394b4b938619044e389c10ed2194c30985ff137626f44da89bf0d8e16742d8886d108621d445086c70e060d241c194ed11fa115429189b8967322dc6a28b31963222dc05a8b5316622ce4545869316a255c45a54b51816a2d4c59c8b3116a22d0c5aaca230ece28825a8cb1916a602d445b8b3916a22a2a5a9cb19116e02d44a78b1312ba2d4634995709697270c4e3925d13812d0e3b8876b144a195c50f4b41816a1dc43b3947d14452cfe05a89c513861d8ca3e89c69673129424b86110c16197245bc8b7165a0a6c598c4a5092e198c3039358965b12940108b2987662c9e1e482829647129424b86110c16198245bc4370042005445b895d00fa195c329822b129b347c39d48b7816a25844ae8693116e257c3b1952d12c522de4ae89610c82129424b85fb0c06256c33289590b3a1b342d8886f116e0ebc4a687110e692c864ae838d13812c7e0fa88ec963b1dc43b989fe963724343b888fc96331294010829b04fd2c5e1fb8284962725843b38962961f07fc4754b0d8df21c648854a8986e22a22585c4a5092e1cec14d86649613129424e87cd071a55343484afb8f9a07cc1ee4af793aa275c3b189d892fb107c4be4af395e6258257ac60b044d2bb65768a12957350fc55c884695e7253c3b8895e95db28443b889be95d726d44ea877113ad2ba650f8a170ed627020b1c699016a129421b849d02c61be4a198d730e96287a564c30d11d52b16013846f21be1e6c0574ab18946125c29885370ac92a2e50c8a170ee227024b8c0df11d521fe43f89fc82c71a64252849702c6435a493c8ef03ea280243fca190ede285a0b1c43705d60ed40b14791943e1dac50b43b5867e306a0b1c163094a0084148828282c71a6424b843b0e3e41cc9434103943e1d9c50c40db80d2) (q (ReplayFast.packedGroup 6 0x1b8c5724389816a10f43ba876b0712156c40089fd0df21c6403e8b4c87af41640b4438982ae128c0b6843d086e10ec00f874304a21be4800904b0e7a059403e8cc1127e053c4d6425193d204044d0422782ae036c05a89c304a2156c4f28227016a055c06d89c304a2156c4f2816d0946007c1dc8169071203f448643898dca0cc40b68497087a10dc21d838906861cf487e8cc302e6317a179c4a500420f3c1414251900227fc37c8719114601f488586e30dca2794113c1011339055e06d80b5087a10ec5648157044e0f5c12882f30abe200437c841f13fe2d44451441f816a036c5648157044e0f5c12882f30abe200437c843d08761dd45a889fc85e7008400a8a8b163a157420f8af3045a578c1bc82f30be62bb411c85a10ee20cec4cf45a1951626744f28a210d9e470c0338069163623b40f883111951107e54586070bfe2bb420f887310861e2445085a1133a2a2451045a18ee247744cf441f883e1dc44f38a0b0b3a1b242da441f941228843668b7687af0f5c0ab80b515921684113825105fe2e0c06d8021002a514c2fa8ab1171e103c485899b12ba283c034837b0da24a9a1ebc22715922e3c3058157016a2b242d0822704a20bfc5c18773133627f450386d5083d0bfe010801515ea08ba113c22704a32b2425280211715089e0ab8ac901b602ec05a8437044e094442b8a8b163a08041eb8a2116aa191c4ba82ff170e10dc21c81890306062c9388f7b1e723c0c73292e11d790f5e12882270b56215c56480b502ae2c742ae86ed01b610f421d87710ed62894825892707ad215e1288157159202d42af885712cb27f4451c775142d215e05a815704a22b242af88010df2215621e843b16a120064008a030ed627fa400c7750eda288a128c5a104a11ffe50f876d13f9168637b8ac9087a10dc21d8189161d0ede37b8b1684a3089c0ab8251133e0dc436a8a190bf6284c2ce85b5269a21ca128c22702ae2b2405d80b5086e1dcc1db88010402191c2d08251132d168605a80bb086e0804113864702ae2b24128896505fe2352128c6cd086e10c421c8f7b151206240c1818b0ffe3ce478192711cca21bc3f38415011a03ac04b85b504a21e642d0948a90031b343b9899b13fa107e290855d13de2a244f184e110aa20021dbc157016a1dcc56483b7133627f42ae89e3077703fc29b890a876f089c3668157016a1dcc56486111296255c2ae852112a60edc4aa422782ae2b2406d80bb016a0eec113841f16fe282c4cc877313ee157429b84f99146277a20fca8b15e6181c505877114110eee21e84370abe0eec2c689f70eea28221ddc43d08761bdc5bf8b51140d089e0ab8ac9016a089c50589990ee21dcc3688a0913ee157429089df13da0ede27084f910ae1e24544422782ae0de456480db017602d42518497087a10dc2e98d5716fe1b9c5458565044e28845aa899d2856107c1a3897511da0bfe0fa8b30844f02d40ab8771043b41744cf415781b602ec05a843d086e08740ab85d316fe1b8437489c315162644303905d129d055e06d89bd02ae271421b8b8d00fa087421e843b1a3e1cf20abc0db01762e3410e8ac9086e10e47bd84370402191c4b384a5004206240c1818b07763ce49388f031cca055c97087a11d7a1fdc17f8e451edd08765c68ac9043a036c4de80bb086e08041db89910daa089c5c789c2876f0f441e689c50c8e259a113c9bd004200544c8822d278617fc3ff89bf10de2dda10ecac901b6089c1e983cd043a27144c8894f0da20dcc7f287fd11422e345c7953d1385089e56480db094a2e5411383b7227d089e4e280b5094a008400a82270c16270c5458763138e2e246eb4b95894a0efc89f4b8f80420054301861128a52e3606d89c097170f346434b89894a0084a15872505052e1e00d849d01860314341947c966312940108b30924f02d406d8a8b01761294010892711de2cc604c831101c61a6c1dd9294924f2cc44934b7f887a10dc5bf4b839702008400a83cd170608b25c2c0ff121d2e0e3088a189703180c50c4b7f8db6174a5bbc59d0b692d7e21e84370ba6182caf14ac981b6246c05a843d08762b245af892d0ed624c449586f916a12d7e06d891b159210f421d86f712562d4603e873c96971bdc21e84370876166c587cc1b0e792b2605a84a3092e15ac497856d0ee214a44964a43942e287c3b18a18922f1da450b465b8946290a06dc9170cb62c3c06d81f311d5036e252802101b62b22587c9170cb60f1c1e48ac98946125c587856a922f12940108ac904fe196c48b830511d52b2648b865b15912ce613495e292f30c344a64947892e005404f830d0149245e32d8917078e0f041d78947085e0e3c5a94947894a008469f4917802a008432d84a5092e35ec252843700420a0c1d883a31695196e25284970042005432d8d7b0532196e48b865b086e02d4251801f128e0f1c1d783c902d22b2c497892d0ec624c409c8b76928f196c4a3954d06b202ec48b8b1900fa02d45a88975162e25dc3b1953712f12c5e21e843b0e79251e32d8b19003612744a380c501920fec217835906aa0e3403e8015003659cc073496d875e0a124a3c65b1632128c00f8b7d078e0ebc0b480e316ed245e32d84a500420e44aa68917061e09fa48bc65b072255342528021162e10ba32dc96d0c1e18444a3865b0532) (ReplayFast.packedGroup 6 0x27e435389f70c22255c1bc82390c1e27342d88531120601a4566899703bf0e2c5c783428387052404f8075017614a40e181df0a660d2412a41df838602ec06d8232838702d4205843d0876182c36d85f50a6e180c08189e312ba242c507852120960de4379823913de26b4270811306560f8c1a7885d0a1e11542074149813e01d405a80bb0292077c29482510386040c299860304a9070e05d84a5093a148482c947d10321c2c29b8533038617d4301868a838719a40e189d312a227244e789cb134a19f436784e106560b0e8d989d08387036c33e82c3088226144ac8a05120a27b40e189aa858726044a989e11202276c4d381c385e21bcc034811303850946299861104a2274a12ac9d9141a11044f441df816a1dcc21c87db0f12260c40e89eb0c2202d43c4895706f208dc17885fb0c06183c4fc89f7139a16c422a853129da240c43d87e904a9052604f8075016a1dcc0a48789130624ec308895705e202d43c487db087a10ec2fd860f13f2273437985b10a621b74481904b021e01a44d481c386563bf20a4c09f00ea0524308809f00ea14a40a481df0c0614cc05d85fb0386277c4c2893d139e2564502852105de0de411b89ed022a138422a850f0a6e216c48287e704a9070e36686470386110416141c392a225fc0e189d0858726044a989e103870bbc1bc82370b3a4eaa0a4c075016a10f421d8103131224fc294852107ca278c4f786f50586281c30586db12ba14dc8258379046e0bc448589ad03860cac0a4881e858702ec22082338a66274a0efc09f00ea02ec01080150036007c29981df123a180c49284410a52247a0efc09f00ea14cc00d849d0192077c161861104650b0e4b482c311b908ce29480bb0466237c220860311c908ce29980bb04660c44301852912de11044b54233802a006c40080e483e324f4220893683bf07d446981f5119a027c03a853303e207d40de88dd118a043c30888cf00d208dc17887bc80eb02d43b8840b003612744968a8b163a0e240ef8075135e1c94a1580c9046625d458f88ed05870c443dc4233894a0084ac1407583be02d42058771094a00841cb8711058e2c6c03a8371133a064e1e6828280eb02d4162840b07120d84ab882c5163a07c4195894107ce102c545843d093a10e44be88ed00ea25d41779487102a205c40987f11042105c0c98233047a17c457641938fba064c16142c5963a07c44a083e70712102c545849d0cd219f43418aed12fa08f4476807512ea0bbca4387ed058901d6188809900e90b1e195840b016a1dc41c4836103be25041f38a8b06f6043c16387dd072619f43418aed047a25f21c9c233016a10f421c85f115da08f45a14361816a2a2c21e84390de62bb433e85f106c21d82163c0b50ee2077c4a083e7102a411a0efc0b507122c742058a8b0ee210e420481df1682416440e93cf0cd21a0c4d789f115da2f244be8b7506561c4411e88a3016a102c5458b1d071210249e78aed047a079408c814b0372422c0538b87102e0e4c3f88af305e20b1a451c90d06f6044c3ee88152091079620481e51aa920662048ff0900314dc04145b1817602d43c489dd0c06168622089f684a302ec305861101b7281c22089e2813f05b406d880102da02d43b8838907ae0c6c0b680b5163a0e241eb840b151602ec2518497087a10dc00a843b087215b4375904b135e166c2958527121a2bac0e4811b20ce053c04f894128fa06cc34994ca81b705b405a877304a2036c0ab8537132e04044ee42518ee2102c58e899d01f6040458d852b13c9055e57c899501f6240206dc5290cb502ee05a80db02ae02ec40c85b10b421bb4451852904a1228e05a85a11146055c2d88767133e249c07d890e924f02ec05a88190b42036c29b86ec9147055c05d85b101b6264407d810111fa14c44db46ed8fb6271c4e287651375168640c80bb01b602d437685a1076d21ce3ff89c08b4301f43ff85a08ddb2d2c05d45b1894a008459185b1016a206443980bb0206184458985fb0c1e10dc00a801b087228944eb8a130eda280429b85210106035c82189f28b6302d440c8873094a128c05d86f706621b7c88587290b620e9c376487381761bdc19886df221620640ab816d01b602d42528497093a271c4e28765137644443764819903202ec36c8857961a210e1ad8ffe9033055c0b680bb1003128c24b856b0f9f14a42b6478994321dcc4fe46ed8176055c0b68497146643f45b942278dca2c320bbc80122a102ee0ab816d01b602d42528021044e2a2c37689c3138a1d8c3b789c713760f5c05d8725285609fc14c8b728177055c0b680db0dda02d411389c513861dbc4dd8763138e0f5c05d84371516080439684a5004205dc49a8b7b167d05de4d1816d0946125c0a7839d103215b43e78177037e14ac47e46ed82ae05b424b80152a7e055c0b680b5044e2c741c483d716e51b56252802116f50f5e251801f07ad0e265aa87710ed62892113c15702da02d42518437003e089c1c483310dca0ee40b48b0d0daa20045ab816d092e005437646d582ae05b424b80150daa1bb61e780a48dab036c05a83310dca2c344e387691376007c0ab816d09460ee40b48b728b6b07ec46c441f8df21c6403e910a8713036c1c48991016a036c0ab85a1083e271c3b489bb0ab62b922d0c07d1381107e38c86f92216))) (q (ReplayFast.packedGroup 6 0x1c2c4d1832b1422184c2fe89bd15e62bb42ce838117ce5552081c0750aba26dc03a80d7138e02ec252843d004210ec22089bd0dd2412c0c9409f80ea07f44e080bb0c06183c04f8103137907f603a89c10c1e07f44da425d8946125c3e741fd80ea02ec25184970c0626f422089b70a5215aa08ac4a3092e04541b84103820626da094c603137a02ec29889b7088214e44da411580ea04a41b0812900ea045429485b5123626dc0fbc0fd11f904a608a834f03fe07dc09486b9205907de06b88f08253108c0fb801f0a5200540fe81ff03d60e4437b802100361484094836d07120f04519825d0cce23aa1c4c38911f6246407e89948713055c48f80ff11e50de62bc89f4869f07bc1a74371831215aa1a7c4a50946125c0108283076215aa0f7c3c70cb5045605a834f06e20de408a876f01ae07bc3974379863207fc43f4371869e02d403a8a8b06e21a5c59f437180ea045405a876f13760dc406b807520b2271a1a7c0d700ea0d3c4e39059016a04543b78075069e26ec1bc81e911b10de603a834f016a04543b789bb06e306f40b5836183ea23620b5c01f094605ac03a893513461c4440d891a869f02d408a876f01ae008400a801b003e05a40f78b6910fe4fb41fe81e7162a24ec48182ef13520cac1f68cad102a51dca9693cf0d0627e411e898283df02d43b7816903d607fc0fe88eb119a23c446281ef05de235a0f7c3fd11d60cac38883ed073a2054a3b952d279e1a0c473823d11a505a60b481f703fe23220b4c021002a006c00f892303e64fb208ac075094a00844e1811507822d8208ac075138626740b481ef022a24320f7c0751386128c24b81ef0ad50bbe25280210e4a0ebc0e1d42b04fd045647681f3159d035e03a80b50e8e070c5b48a4301ae1d8c4e182ef022a05a60ff88ec822b02d43b18349022a0fdc4ce842f07620e3c5734115816a1d8c4ce870d0de212942518021003e26bc1f783490eae0f1c4968169022a257c1c6954d05090456194837306c2262c11b834f085e0fec4a0839d029e205408d87dd037e040408a890d13ca14744f84361aa9a0d3e1c780fb12190bbe0e18075016a035c3b189c30e8e290c5b484a500420e14177954d075a0a121a4c31911d90bbe05a87630946007c0de81eb03ee25040b2892d05de0eb44d742ef8e1a206a0e6c0fd125d035e03a89c501ae0f0c0e684a3092e15b20e6c1c300ea271405a87471486073418c88ee839b1d1c05a81c3148601f403a89c501ae1bac1288b69070a07342174251894a128c1b283f72bc107360ff88ee81af070c5108075138a02d43a38a4316d2267c1bb80d7071a0c542ff8a130c0e282c9f0889f10ea33fc4c683f9060222d40fb890f01f624ba06bc9610386267c06b8a0b14421b2c1bb870127c1035e06b89e7038628844cf86cb06ee0ca405a874714862da42f9860514262bdc11c86f10a56145c381890f13e6227c089845510ea415c3a685e081af070c510899f0d960ddc03a89c5016a1d1c5218b69017609445098703113e21d4177896104720d243028af7039a11b406b88ef0bc20e3c0fe95670cde26321a4c61d0a6a2e12177c0b503861d1c52180bb0c0e184c505844115ed09460e180b50e8e290c05d85f304a10b1e0ff842e84a3282c22085fd13ad07360e18a210d9654f445387e706ee4faa0e1c74703860734116c33104a1073605a81cd045a14a44f183bb133508b650c876513f907363078603039a282c05d89d70882279c116851b140215dc4f941cd8c0601f40e18747016a1d940e689f704a214dc30189990a5213e20e6c60f016a1d943788015003610e40e682c5045a2774298851b120618444f585fb12ae020c08989f900d20dfc22a823929de306443d874f101d08b603e81c30e8e094429b85290a42276c301822d0c22254a116c9010042005400d8439048e01a411680831bf211542fd89e0858b273429489c8839b02d43b2807d03861d1c05d8441139a17ec30889d112a209444c981cd0a42272a0e6c37301761104366870d09c24d340e642518dee129425186df0467442c1d68728839b167437886a306520cac4c983ad1349070e3a38075017602d43768529138226dc3018533137a040e22089b480eb02ec05a840b00ea1d1c3b386ed0712040c29985290c06057e4eb814993ce1104505407580ea289405a8149081628841be81c314161b1c0e6815f03bd073603a8a25016a052458e840b14420df40e18a0b04662bac28f89f30d8e1bbca3e8403128626c41f3832b022a201405a8a8b039a184c5794233944202ec05a844113ce4f8444f88a910ea077ca3e8943080626c4119851713e508ce3778115072653c20efca8b0cd21a0c33e897d15da08f483a41c3838602d4205814900ea101c51241c3816a102c0a48075144a28840e18af312fa0df4662837d0fc21fa440888a90e0610f421d869d0d863fcc82589b0839b2a2c11c823715da095c4be41c3816a181c545414980ea2e0403a80bb016a282c0a481c30f11052603a8a0b0176052450081c38a66275c220852913cd052603a8a250bf6284c50580bb087a10ec308860f12c2275c22089e70a621b74487904b039a26c411c86f307c60cac298890f06f601a428d89f302264154534409f8dba077a03ac0b5087a10e43b9809f00ea05240e189230fb61e24342942b0c06) (q (ReplayFast.packedGroup 6 0x6c24e81e512be0e34189830106160314050827512e10796086810302d6035c50f809f094a008412381e503fa08b6186827e83fb043447641e5887a10e4827416b813e035c0868103143e10f421c86c5025205ac4ae83810e06227c40881e5209e26220f2c8eb061a25cc1a3904913360eb44d6416b813e045406b8a1f00ea1b144e9812905d605ac2528021060246b20b5c43d08720e3c590890b27d208dc11c89890d0a283a094c09f01ae287c1fe811500ea10bc1c28b2120ba266a081c10d013e045406b80bb00fa040c1c683150f9a17fc180842f144628544c783fb07ee094437786c5047a25144d9860704aa1bac4d0837723fa07f2081c10d013e04540b581e50be6040c4af895b02521b1437783fd112a2aec112836f071e0e144a488f5129608f41948703113e28d449980fb036a060c48a4103820627541c088dd063204e444a822512d20e144bf83471325040e2f983fd0df201f405d8021003608b41c785232a9a225412282eb06320db408c88ed0d8a14ac0818233207e5622119d06108da2384466888711bd08b62f9822d121a0dfc1a484a5004222541128385131626741a3896d12e908b600a801b01061b141c0822d046e08cc44a838504864fa41768253027251ec073425391aa23441e38b5884870e1447d834711ee2b1c462423385d60c649f488c4845b1b1411682eb060e23e44c3823927d108b644a8385044a41744bd4225912a0d54252802128561a0c392945705062b1c5c341e582d6043406b80b514462bdc4b181e520ba26820fbc0fb1261079606b810d14461b1403e809f022a12942518385075a1ba4aa6872904a2263c885842f046e0dac175822527d224420b5c10d013e045406b80bb016a05ac5118255141a2bdc4b181e52a9a263c0fb81fd8a5624420fbc69f00d2417a0f2ca0d1446258c1c789110d3e01a4453861d0fce095c129898e82d7079400a801b013e0454086816b071e020c05d81f70272039c9ac8a5083ef05ac1c288ed067623520f2cb19013d05aeaa68895061e0c6447688cf11a2234c36292c0821b027c08a80d701760e44086852902d6180c2998255112a0c6408e416b821a14cc0868529013e035c0b5822d13d2268429b80ff122105ae0868529013e0e4437b81150176225417581c10e0a07940fb8947092602641e1956705fe2dfc0b541f7822a027c0868391112a1bdc05d82eb03821c140f282330a5207dc0fe82fb023a043404f86db16be0f0c12e41fd8dee0bac0e08705063e0a7c5bf811c83ef045404f8391112a043429480bb0946125c00d849d2ace037c18680c928fa56442fa856d078605ae0fb81fd088225a44bf895102d6264a119c015003620020fec98512b225bc0b5899883ef254c4c0896b02d626520f2c5290176182c189811d91ca237422088de821b027c1c8811501ae043450f8895023a0c4c475411d813e079436e8531023a04541c880d7021a287c44a86f701760bac0e08705087a10e40fb899b0cb60f1c4b98b5f0c361a14485895d13120dd41a341f7887610f436e904b094a00841e0828283cb128c24b856483bf16844ee411d8a72027c296810d0042005408e899b07821854304822b1465047633f810d813e045406b810d03be079408e85390a5a244407f89e883cb0e4444a83190c1e23720efc09f0722077c30781e4821b027c1c88469021a077c0f2c60300fa1bdc04f80d701761294251825513421b7411941df813e0454aa684a5004246b444a410d88d2027c1c881152a9a180c06b80bb021a13cc2208255130a22543e6830f12b205ac4b7410d88d2027c1c881152a9a180c06b80bb021a14c412a8981112a1f34187895312d605ae1b98346821b027c1c881152a9a035c308810d122223e447a889506e60d1c18788f6821b0dd404f8391022a553430180d70c2217ec0b5810d141a261444a8347061e25ba0b5c963112a04a618c88ce821b0dd40348acd020708dc11c8986813f01d404f89910206270430185fb025226f44df88fd06ea0434308894f04721eda086c075020604342518497136a14b42b2410d820601d404f899100ea14a44db853701fe23f2081c075013e264405a89c30ede26ec08689b90a46145c081410d816a01d406b89c7013e26443688a8b13860ddc3b789bb20b2268c388816b021a2cfc0f28683029625f41f58243211504360b58075138602d404f89910da22a2c1bb876f1376043457580bb126a14ac4db8441137a17cc5768455110e2164381416b816a01d404f899113861dbc4dd810d11fa4ae40b589b68327066c08d416b9322157407d891a821b14d4293810391fa03fc4db409f80ea10ec21e80d7138e064c82589a30656045404f89c30d8a02d43b789bb02061be4198910b0e160f5c3778a8b017605ac49a8b3f081207940d986690d0619f40da88fd014e25f4576810d07060fac11e880f204e22e417587350c8201120b5c43b087a035c03a89c70326412c04f89c30d8a02d43b789bb0206246c2518497031a05ac0df88fd0a5615b20c9c075013e270c36280b50ede26ec081891b01761bac37489b7137a1104575853503ed040e03a80b501ae271c2ae89b702062bac0c986a70dd226f403a89c3016a2a2c06b89c70c262bcc1c08703113e21d40ef875a8327270c575851f13721bbc54583310df210f421d910b2096) (ReplayFast.packedGroup 6 0x89a203c075071a18821f5c3eb08da11ac71043eb9c3611c47e543cd81b604721dac41901690e0e21e843b083d0e060e18139023a210c1dd80da8387070c421831686ef1a1413f422790fe02d20e1c09f143204e637c80c5094a125c24e807d044e0c6404f8381062e288409c899f070a0eb41bb889513621c2c0de81e703e644444a1881b125d04e6062807d062e04e4252802106721c940e143398672031409c809f15f641744b04381844e027c062831907fa2c541c0890f1442282c1c1869f0d8e22843fe83b51fca267a1dac0c5027212940108b6087030314113813906771294010903d04fd089e03e8075161a0eec18b86e501fe089c19d8994844f0474220833b044d0c5e3708b0c858701f41da411d93a601f4161811d062e0e041dac3cd00e90e0608e82c3136a273420789d4862f26d44e689d90eda02d2161c11d018a0b0c0b5831707fa2c544e9807d161a1b8c36c8544862f0b0c08e89cd087a10ec4ec89d300fa02d43b489d50dee1b64360871f094a008459342c5814a4f920b5c16b018908b6182822c82d70c140b580c4823b04744e942c3813e275a12bc1c105d610ba08ec31712a20b0c4ea8381016a027c4eb811d139e1b1c38188a70fce0b1412b86570d36187433e89d90ed60f244da425793aa25444b492f512fe095c30e42c5818a0c24188897f0e6625a2161c951018a01f42c7843d002a10ec00d86f70a6e180c29082c5013e23fc04189cf13961b4c4eb837f02261bd427086d9161a1b044ec870b0e3e269419583ef06fa26d4161830912fe08dcb198ff28587027c4eb86f700fa1cec04f89d70dee01f421e843b0db21b0438f89a506561c2c30189cf0d3619a42fd82c286fb031424b8015063207fc07383cb0792029218bc3170c22275218bc5ff018a0c5c03e809f13ae04744e7837d136a07fc1c68b09085e1a6c1b2873a86fb1b1c04f89d7016a01f41be876b0e0627644508b0d0ffa1b947f38992823b031403e84970dc2194c1fc80b5161a27643b589b5063207fc1e590fd27c903fe08e89e4818b23ac1f583b501fe237c475807d018a1b8c5868417191a02d21dac529076904764ea8441141103fe27980bb01fe0fac2498537080e0472249c0ff07d6124c29084f9080e13cc20b80bb016a239412a84410ed6275227cc0c5087610e438c875e880f105c05a8b4511d603143708406892703fc27988eb07d60ed42a040ff882e0fac299853501fe0dec1be890c81ff031407f84930dc22392249c41711d602d4249876b0c0a2822249c8eb00fa031458686051419089e37086e5133103fe3698417044e03fc486870311421ff47f34227818a089c4ce890d01fa0f444964227882e02d43b5849311d601f406288fb044e2442249c0c501fa23241e888d488f3115470c441f86621b94360440f8eea02d21f5c3eb01690fe621e84370ca6174a1f5c3eb081e23641fc88e2883325944e0440f818a1b6420788e2882f0fac46c440f87d62364062876d11d6101e20f88f087f31dd447643f7808a39fa1f6c9b90aee271a1cec39d12c50fae59680c487cb245c4fe43cd8db22c321ddc6e316190ed605d86030a6604721cec39d0af624ca1cec57706c225521c7c46d071d0e560228ed087270114738438f88d6381a1bbc43d08760cc41ca4373808a3efa120c43d087209021b0c43b0872049428a435587fe30321a7cec908d63b321a4d49b0b6501d603a809f1389035e04f80d714490d1e08c8cdc86531b6c5af431f8c6a2aa218ac02b29650c3e1588d1486170a5423c43078832173a0b1c163036d0c06017844485ff13342f642fb89664a0a172c39111290176172805c85df018caaf425d83820ed2129c4cd0bd1027e395809e815f009c057425188d652aa121c2772c8508ce12594a482c300b40b042258aa256020fec625240107de638912683df09bc7d841e589364d4a0dfc6412971058e1448d08829f12f493c403f837a00fa094c4c70c5904560b79124821b10d4b2a410398e246ba062c8ef013f040c05a810d018a21fc5b4809f022a1294010812902c6100c1414129816a04340628021002a006c00f88ed0ede4fb2081c09f03de03160628535013e035c081891102520eb41d881f7134104a606b8115013e04a408189110eae06341e383af155e24c40a789b2820704a40c68103013e04540df83c7158e0ebc55788c511ae053c46441bf822a027c081810d037e08945be41bf8f9a0bac18c830711da233c46986c5213504a6081810d013e045409481bf0f9a0f5c1e181e5063223b4467905d11a907961eb822507622bc20dfc103021a027c08a80d7144625140df83fb085e0e1419d89a08253040c04f811501ae04a44a283fb037e2aec0da41bf863223c2094c103013e045409482ef044a2bc2094c319119a1a5ca3e4103818a027c08a80d70036287c28f81030dde27bc09482eb03ca266c1d683c3135a24ac1eb832b0a6a242c1c18113029e24fca3e86691ab2029c86882d9062626244ae823726d9053e0df814f0235079606281e50a6a242a0f2c0c501fe1e420b5c4a5004208b2081c10d142d0316086809f022a035c21e84390206287c1fe816b018a10bc1c681e5209e262a0f2c10d013e035c50f83fd022a10bc1c2899d071e243403a8b2106de0d1c4b983c7159d0316086810302d6027c08a8497002a)))) (q (q (ReplayFast.packedGroup 6 0xc6404f80790c06183c0af4079813e00542528497003e288430986050cca1a6c341896113ce26344bb86c92581006e06b801581b6006c03c8015014a02d200ac3cb002a01e400d80db0946125c05a83810a5a159a00ac0db0c1e04e408e80790036031424b8015016a05dc1e48319058904e609c80db023a01e400d80b502ee121c20f413981b6183c08e82ab00f2006c1c080b4823b01e495180790036036c062852d0a3204740f38378823b01e400d840e814b21cc307817680f301e41e7807901b600541e2801b004202d42998ae9014a1814309822a814b1b94198843d08760d0c1ac873c80f3157c06d85350a4e0e2200dc0db08d2031424b8021002a006c24e84390df21c641c1811d00f204e42c7900102ae07fc1e58257014a0f5c18b93e5045e0c1406482351cd2399c7188e431ca6063c66841578e3201e437c838302ae41641ea41578abe04e606d81570c2a031403d813900f204740b48313076905a60628497002a011497780e5030a02920abc079023a036c062801502ae1b6458681c128f60bac24392ee82af01e437c871907060474af181570272129421e802108720ddc30c4157887a10dc2c64139867601e608e80c500f20c4434d83bd0da901e606d807907a614b429992a280f302d437c87190706036c062813900f20f241e984191256156c0ab4139823a04e40228719018a038404c902d01b6031408e8c59016a1be438c8383083224ac29381fb02ad04e605a86f90e320e0c06d80c505d60c340e08419077614d41e98240823b125c08e82eb0d32070418b9286823b036c08e86130c2a05a40ef85350271077e37c871907062c2a0b4c0db023a184c25284970c1a198414380c500f6190423484f3077650dc1a8835d0cea31a415782788273031405a841907fa2c5208ec6f90e320e0c45b86411ab61cea06dc1ed023a166c06d411d803e1b6437b81f522161c7c21c811d04c604e494e80db018a077c43987ff03f2079c1bc851b078a055c062891302d215ec49841df823a10e494e813901b6007c06286110c0617ec0f081e706f2146c0f882550af6077a0f0c1e1040a14941bc41e1837a03140f083610586240c4f589a913f2255c501806906fe1bd40898a6906560fbc11c9054858710e42c8839d07da1db448889f5142a01a423c4263803e005400d82c301061844305826305e6007a131c01f002a006c16180830c22129424e86010d0e031406d80dd01a21b6437b81f522161c7c010843b04c602d443994570a9d0b0e0a180da83eb036c00f811d018a10e40e0841701a2050c175807d06ba0d6c25280150036127404186010d0e2bf20f6c139003e052436c80db0dee047421c8719161a0e0c20b814300fa2d4a09cc01f02921b6406d811d018a005400d843903e607b40fa80b50272182c301808310e6105c5864139816a036c06281f503b607b40f9801f02921b6408e8015003610e41618083082e2c341bc851b03be04e443442c3816a007c36c861110ae21ca0a4c0750946036c06281f3092e03fe0ff856a81b7007c062809f01b6035c03a82e50632286206dc149003e0314252802107a6036c1c8894c81b705241e9801f094a125c07f83290e320b0c330856301b50ca607f81490652157c1af43298ac6052207fc14907a6007c37b83d101fe3b8c39d40db803e1bdc08e807505860e0c19480da86bf035c05a811d04aa077c3b683cb10d1052605a814900fa070412b8cf9082a27020a4c01f076e052207fcb7f06520a7c07f42f38a520f32155c6f70e76190405a84a3002a070412b867519f21e046668415123605c49618c688483055c4954149803e1bdc062814901ae01d4172825706321c120a4c241003e0474062843d0876027c06b807505ca0c3419483dd02921b748254241803e031425280210716090406b807512f20b92120c01f0dee0cc421e843b0dbe1b0438f82f282731db412a40ff808a031424b93e501ca43f4155826f0481007e07f8139018a10f421b801b093a02d406b86e1003e2ba41c081ff04ae0d7c18987c7071a0b1c1b283fb0e760324072826f0ba50d7e09c80b5003e2ba41c080c503fe095c07f80b515d2035c5f486e1087a10dc010801507920f1439d87be84af0d441ad825684830f44af1401f8272035c12080ff0ca61b841fc85f30c0e035c2af807d016a0474062843d086e10c400a843b0036007c21c873d18620dac1ac836506d2598c04181fb27ca0c4434b8b3907724e8488a835f2b5a31f463a9067109a310a1afc6fd08722484498874b1b0d090607f813901ae1b8430383f9016a00540bb83c50526440a0e1c02f256d03fe09c80ff080e103a07fc35f048204e406284a5093a03fc0ff837d0c42070c3e3868c81ff0d7c12080ff027203141f2856303f2107e0628015016a0e0418c80e7121203921f2cd51048204e405a885507030f9450f435f81fe09041af855b07020312207c17701690d7e120843d08760d7c39e440781fe156c120435f81fe0904062807d0c4201dc2ad835f087610e4ab043818df629346a843798702280c1bc894487030e0449d857712710e062bd858313d5090609c80d681ff04e406b811d0272095407f84a500420904594886884831dac05a41c38c42090430b4139881e070c09c83810c42031403a840707fa0c4c163441789c65a9a207c1390702) (q (ReplayFast.packedGroup 6 0xbce02782e581d60b169239262858702dc0578dc11bd6379c6f482551be211ac02793cb2a8a379215dc0af05760364b4a42bb816e516407242a3857a4f2a12bd0b517ed0956867824da71e097a117d0b5108d02de8eb80b7186e08bc3208045015e51646f4422f816e30dc1178c5719ae3d52117c0b7015e37bc8148de4816f02bc06580b729964ce46f440b7815e032c6f280cb180a01cc00a8039207230341098d23017a02dc65780230e4e13bca7f4227a1a200645fd4223802a18bc25a8e7b0d26134410e8dd30bc62a0c7fb8ed283e30a947d7947a83db1bec69a40cfab3e003c26880cf0d2e1fbc050849b286506fe419879327ea01b4240917e829b159c70691b5289a459a07bc5911d7102be07b81ed23c6088c0f682eb03e2012425c846f086a019c66d8cdf1ca6022401381bf01be3aac0578ac50f360a1c8f682271e823d3c53e916f0746091c106811b029a51ca113c2231ca607c466f8cdb03da0bac0df8eab004e012425c846f148a52520dfc1ed03e206fc7a0869709a243ec41b422381ee07b40f891e319be336c175804908de224c4238ffb23ae3aac9e593670052078641b823d08de5444a5e837f0f0503de07b81e11cae3ce46758cef045e07b40f884b908de50d4111884710963fec3c9940127aa3abc0df8f5681ef078411781ed05d607c425c846f044e057411a8e2f0116495421080f704a9089e0f08227049a07b40f88c3309864f5472f424d83c208bc0f682eb03e21904120422783c207b40f8846f00e633847298153046a3cfc0df8699044e3d020f0c4b303da0bac0f8824d054200e4811964f019e046c04681e11d5e00a40758255809211bc21a8893106e5444a5e884904720dfc006824f0b461dfc3f141e183da093413481e103e1093612681ed03e23cfc79c802b19be336c17584b908de224c41b952924aa54444278847109608e42d785ad108220cc3c994ad27ea0c547a184e106fe093c3f088750f1a21ac3a4872d0eed078623784b900560782126c4b503da0aa432082eb03e200a41208f39204600e496280cf2c9e05b475785050235090625c846f2a52495412f88372a221674369884b04721e4c9d5837f062907b612081ed1caa07c479b94a327ba3d120f6c24103e207b499c8f44848307c412082a3049a09549ee8e52848311bc013824084ab07c41519339049b0934237822f0482395c44980452a22211c7178ffb219e2b6a126c24d18623ce2126c2550cd212e4237802b2a52097ca8885ab108e091c7fd90c30499095615d8255009211bc12b4255897211bc01595292a2216ac12390c304a90aee2378f5700560114a888adb1d6d0abe29e860f0a7d0aae2c88f58854707c41518f37055649847a242ab8556528c72a42ab99d23cdc01c82af060e593c7a28029023602340758049097211bc21a88932a2254a442482470b564eda151c02903e20a8c155846f0482498472942ab8c8208bc02484b908de224c41b9511109e211c42586f30492092c44788330f264fd403681130482311472b952924aa098c2ce86d309c244b42d9886d05563982151c1f126de00a423784b9106e1904a88824905460c2c41b85d708de12e4449884710664fd4024884b0f2601b4089951104960924427888f0de6336c79c952924aa142c369912d0b663d0c43682aba3460aec82b42a38c82098c79c91f91ead098ea9492550da648320f6c02b1e6e12e423781ed2a21095e79c916122121664757425588de3ce40228adb1d55093679c8f41008a433c75542418462088a117c0270056395a116c1f91cad08ae0098bfa844f1a542f1821d802a18bc26884b11992455a0fdc4712a5107c60f88f3a83f308c49c041f589e616ac18741f183ea4f747a8847103e239640978f5d054609a46908da30d3208d40df8f5f05b21e520fac1f11cb24f747a8847100563d1c0fc8f47046201140fa41f9a7ba3d4423881f11cb205a43cd8849292a3d7c118802b19ea01cc93f81f5a9f63ac20f8d3dd1ea200ac238830b03e209a401c81f52bf254aca9441f586164f540f8d3dd1ea211c4015804515a63ac20f6c24703c359c4a9441bf837e475c0f041bf8cd2475c59e828702ba06fc8dc8f5c837f06fc7a891e31e7507863348b3d02ba07b486f879d105a1e8444185ab03c24b747ae41ed82ba07b4a718f5083db12f49a741e1804e16ac2e1824d1ea1077e0bd95b4839b439c8d14177865a0cbc3be416b8dd60e1c1a14169846251920afcfdf1cad042e373913a820f0e3c7d184711c09000e0858003020d055e9c78fa0829305d42c995e482734e140a7411d8aaa56c206dc015229655047f84097805a0c6c04b40d780ae0912062c059099a3bc205dc05f27a2133c159922908cd02d61d1817b2bd60a12052c0d31f31027e14c8282813711bc81d4075a85e046a00dc6fd0a75005605d8015003601d203cc02b084100860159254803f136c43e92548037027c00d8015003e288429680150291007e00d85030dfe0054251801f092e15ac1e1899f004210f421d80b516d2412c19c40218dfe029400fc01b0a52149c00f401b88160054062801b07fa01e4010816b01360b1c04f83851642087451040a5802a089a04dc021002a01e411340218036005406284a5004208b404f89e707fa03141728b1503e6073448740798036005406284a30136) (ReplayFast.packedGroup 6 0xa740c392c3002618d455c423b80520124075808d086a224c4248847106e00342d1823b086a1e2c43d93770bb906160c29374892703ac01582c51ef2066ca7380fd28450b1602782c4849b0934aa14479a1fa37d222dd0fd1d85115e6e280451c0510de21b8836887b01144498e02887748e46d44015806a084c36b962b002a4522203c4071d0104de09b8044887300ac5f14437805611bc25c95110472098a218c18d0e8e162a1dbc4d1045d02de05782a907a202dc1db43fd8d2618bc65f421d89a208721f2c3e51cd502de1fe80b70b2e39ba05bc64108d619a405b8a9b10961e4c4238833109220ac66b80451b5e04de175813687fb01cc1fe421d8c5e1a4ca19821c87fb11ac7358c53043a02da1e8c2a9015e0f441fe83b688430de453044199ce23a1434d874b082a19c43bd82f90baa1bfc97343b79cca42041db43fd88d6169c3208e6d07de38c21e8c2a91cd60aa41fe83d100e6106220fcbbf04351066053958b18be134c19543fd87fa0f42188c31116cd103e2aa821a87a302bc15483d0863f15540c1831e880f0fbc74a43d19cda38c40ae8e631cd60f441f2d58b1cc90f462c98e6b096212e4235834b1092213c3e2882b10824c8ca1d8e4309e639bcb4b872b2b890aa611182a8879b1554117438b873a37da18bc38b1c25088e0579245015e088c1e6807326723af468f84d10b265a146fb8029062d0f3623585a708d619a42c995311092211c42587c5105620cc3c983cd05d604dca2c8dc32b3e4c8caa98dd4879b19040229323070350bc74e4223815e088c9118381009e4b943d487932a720f921c0c38126724b943d387c5081e4d247d993231bb10f0e9638033080d0d868918ea0844702bc039933906c20f4475e8d1f04450d8699c807306c20f0c01992c707110f0e6fe8dc31816088a0f0c2550c4a12e42359495109e223c3ec802b2b960782154c2a9078602bc92280af079a189432084b9086a4ce475e94cd1bee4c74b1b838e879b4ce47c043c3855202bc23585a708d619041e18625292a212484787c510564e941f78dc3287600cc27995db07990f0e32093111d890aa615483c307a10f96a2c83e4882f4ce478f43d1a6723dfa1e1c0af24460f42154c3d107860ff4207807326920aa405384b326721a6460b863506ba198c2db84d30e71103e14e93c7014e101e072890687fb11ac2d380ae87f300cc96343f38b2e3e0a1e1c3d1015e11bc027933907e60f0c7c143f3877200ac2cb8f9704aa09021f7c15d00890fb6065965887af4ce47ce43d187a20f5a1f2d3391c250f5e7618f93267205740228f7e87a30f4405743d58b2e37421e8d33907a23af47c18c571bee11bc02483c287a311ac2c98a9b079f212441583ba879b4c8c74e43c3a74e4e2456843bb8e8a0ac4963818b004a2dba1dcc02b062d0ede3a98dae876b300c057439d9d7a034c7b7438f9d3a335c781438b9db2034c7ce43899d86335c7bf4387a3ae373a1c1c6f30dea115a1c0c46f0b4d0df66e6815d1c4d04de235804900560fccae3806f026e11120f0c04f292a211c9e58ffb03c24d9a1bcc01126f50d861b0825e86ef00ac1204361809211aca84435d896a18d480d433b9c6a4f14601431782620fca184d42f1bb102de2d38e30815f017419d836100ba02bc6f5835d00ba02dc72c80af1bd60cec0698cf500e608d42348f3b01af09d414580352206084ca8d86d72b86507c227831726620c2484285f301ad0d869ea8f3a867702dc02e8e591e8e08c40578deb21023d44017833b1d623c5c5ae435fa3ea046a19dc0af00ba37ac19d8cd706bb3d4424291711e750cee02e8cf500e6087405b805d1cb23d1c0578deb24b23d440b4879b10923d7c78b94ea86734f5475b432f874a0a0a184c27506120b241658adc865b16fc10fd167045d005600a821e865700546424329802a2ff218cc01524550c5e00a8a2e824f00540934315802a32ba08bc015022d0c4e00a85f8860f0054b0b42e5802a4a5a117c01521ed08b600a871a8437005480f41af802a086a0afc0150951008e00a802280bb02bc02e908127ba379202ec0b7015e08b4117805d098637a400a84c301a63abc0278cf100e63ce401a82132a3631e436b95c30b9216ec360918f004603cc08d8acb05c9017605780b7045a08bc039815f19e237a47a28231035e11a41838313006a09bc02e80e3089e0e7c170829322090c4e057822d045e057c79c43079e7200b413780351eae3d1411894d70f42220cacc92dc835f08c425c96aa82bf431c1448de71e6e00d4109826f04a10176137803519e2014c02e9673044206bc0c6815f023508be11680b7015e36b4833822f1ca612e472b8305aa3616ac22d422f9cae190466b8e2f009e395412a93cb1cbe5524729422d815e0c141168307045e3d52183d49104590c0e3a28312845b0c141168f550606431a116c0af016e0c14183822d08d648e479c422d8e8a0c4c1168f4486270c4c14390c686272cbc186c84904bd08b625c802d04590c1e6f38de90462431a182c0b71cba02dc0578dad2472394a161c5ab05770a6c913422f9bde335c672421d802a1a4c31784b11cf608746e986a90bc6513c2d440b7857602dc05784b320464cf46f240b78586420415d82c300764d5c08d902f02da02dc0578dc1246212fc11784da85870aec25996590585))) (q (q (ReplayFast.packedGroup 6 0x11ac017824d087e0e24131c46b0972097c4238ffb106640149b582b504c50e3e25c81f908d600bc126825527020a1c1c784b908d600bc92a84f3289616ac457816d0b3d0e3e0228ec2843b05d405741f988a607e410e838f016e008462d822909c50fa68b38336871f0e3c0fc845307d202bc9eb8df487e715c440343e9843a07e42ad438fa10208760fc8f6e827b051409e915c83f3125c10e81f900420e3c7bf83e909721e6c424852909b90fa69388091063e0c6a1c7cf81004212e421a84530c824ef428f862507d237dc243838f07e602ba1c7cebd20de0044a588161071d07e624b821d0a7a166425c90812b1600b46fe846f0092225c96881f90b3b563c18d459988a60a242cc80af29c616ac9864599a9c6563c2d5831b2615165e8408dc28b1b164c2c1c02d19710fa63128289011212e402790cf057a42443d387ad2a3e343c3cd908f021a1fdc26e80952cf61c5417b954b0eca1b341f4453d8a7a562c7c9453d8a3e42046ff453b8c4a008425c84531c6a4f1486782bd0f5a3feca8f87f7108e0bdc26e876d1d09138ea71859b0b8e16e429e449780420f967328453016e42041f2958f092d0f462a6941111823f7a10ec53b09c60f4410e8f6e8abb49e4042421d804212e42298ebd0aba02bc039821d1efe0fce93883f3197115769558df71a36147c10e8f7e8a77138c1e8853b0ab9158e9eb80ae8abb120425585010896003c840802108a6156c05780e7215e4f5c6e2455b8452153a29dc481095614042258025001e538c2dc85c70b564204ac580210a76156c07390af1d85156e33a854f890214fe28094e30b72171c2cd801b0a7b459c0c490fe8a7712e4a6b8cb90512147c3d0858f1106006c327872b0aca35348b3453982ea5792298c593015d147e25c846f004e0932271c0211cca114c05b859b07a2008425585012b16538c240801b0b8e16e42718675043e38ea271d58f2102125a10fc4d1043d09de06892ad04ee4a7a1e8c3d109c6147a295d347015d147e0278453076a19d424390810286166c6a88f7f0c5e1a4c29344e38a3e0f448408f6f004212e484084e3197214a62c88f828a3f0f44229851f016d149e258859b0e8a0624933865c8a4b090c1bc451f804242040a18c5f18ba121c02784b91d0a164426e88471ff64d9c931818d1c8e15540be917d0ff2068c1bc83a922c513e62c88e8489df166c2439081009e008425c84db108e3fec419936724c652340c68e470af2160c3fc90591771138e840927087a3138c1e88f6f29c6171c2dc8229009e114c6fa8d1708de459c9688337015d0f4627783d11bed13be25585012b16538c24085ab0b8e16e4225802509de013c2298dfd08de4b4433680af2b1e3c22277c04f09720a2465c94d70b1e1e843cc801b11063fec32790150e563364a6a44e388a602dc0108e652b16563c01084971cd512a68b380eb237605b41624497804236bc11d8e4288f3165c5ae443d805a2d721e8c02708de12e4a8688932702211c1769424879f00b4126c28927010086618808f08a60934010439589660aa67d7933e849b023c2298187016d008605b919108a6023c0109187092d0086618802108de48c4826422389ba05e62c88e16815b13cca1c4021849a06040109187015a12cc87e808f08a60f42010c24d030212cc87e8223015a09340478453004205e41e84223849a060425990fd015a114c04782231b020f42111d081055102b61268181096643f422980ad230e088a056c24d08a602b40bc8222815b0e54010c0ad049a06042aa84b3011e114c01084f30ace166c05b40218972370c0108ebc872b42041268181205e15542598395076e03921cac39504990aa612681810aaa0aa21cac181237d02b6259824d030243f412681810aaa12e402784db108e3fec056818d02ca0044ae9816708a6023c05b84b30b3631aa154d02f23760392126cc31072a09341548f00872b12cc0478453016e061c6b8424dab7a12cc22980af030e35c499c824d08a602bc8c383cf011a0aa423c854d0c8210d421e90b1072910f632084351d923e7cb13843c88f3093422980af05520f3c0c387c1186211e469e8ec9019a367c268916b093b166c31b44798c82011475d43d7a1fa3aea126d33918620f5c154824d1edd0f5e22980af030e461c15484b308f10f3e1e781bd09390f3e22980af079e40c421f82a907ae360481891872ab90f3e22980af079e061c8c382a9096646049628e0906ee3e721e7c453015e0aa48c983cf094a0aa4ad98eba879f03ac1548f752a76004c14c918705520f3c31a8e0305060e5c65544a5a7523b3a251c0cd28fd1276229808f092f30c405b42a998620aa220bcc5929050aa622984170551124e902963f0f4d105e99c8417030e12cc249849721fa012425c84db10961e4c32082eb1e0601140158e9d00de0a8c56d44978926061c8c384b321fa3752249c4170476023425c841709b6211c3208187230e0bac259843521fa124c6e190e3019a011400790af0a9a507470a44938972136c4238ffb009e498a20bc493093a10fc20b8497093b124c8c382eb093a377c78f80451d4e095421b449d830e4b1424983cf1e05124e0c28492892f36048c382eb2ab9124e0c384b321fa35ac24b8f7f230e12742498ec2893b37340cd932d19a1125ead984971d7a0f3e1e7825e892f) (ReplayFast.packedGroup 6 0x26c0de8021086e101a0fcc4b1272904de04d81bd0042038c04e846b0c821d4c6d484872d0d02762d1809b016e0084229809d08d659ac19d409d8136169c05b93d50139044e4248847109620ac4198793026d027611d802103f2027401081131c69027611d809b037a008402293e50136008471f8415013602dc01080310ea62f8c6d48487032a54842d5826f14d6015404e92fa8477116405b4221855a2c0a0f0c15d044102b69ea80b6813702b405b93d5013502b622980af0b36026c056823b04be211c7fd936708d620cca468509009e4f2c15980a7016e008425c81e10a1206340708a4b20b244e211dc0ad009e029c04d8453015e02dc010859b0476019c237889301c24f2c42382b31ff620cc89c9367291a06342849059149508ee22980af0b46008405680b71b66050c11d846904de0de4742804f004212e42c884dd108e3fec9b39263031a45f4723423b88a602bc2d18021015a13bc6d941f9872638ca056c0ad08de12e40fc8893108e20cc9fa850910961e4c424882b00ce168c22980af0042166c24b8e3501c2539cae4823b09e603f409585b2892f07e43208045013602b42d18453015e008411d91471c8d02b60fc86410b46026c22980af016e00840568e351b52097c423883308d616c20fcc021016e026c2d181f908b312c42e282ad24810cb6268832c87c355249e54377889a126ca8241f9892e3a02089d66b016d02b60228c5d18be048c6d9409b816e02b41758021013631ec63b8453015e4f748ce8e831b76044c5248e3c822700848ce8dbb016e044c9df40ad886e026c22980af004239e405b84b927ba3a0c235804504be38f4423804f1066116428480ad03f22b8c6dd41138b3631f40818e4f2b5e403204dc43708a602bc05b8021013614ec089846908de45c48ce903a82270ddc25c8625292a213c44787d910961e4c423884910560bac05b93dd0b36467429f8597106612e49fa8509106e17642eb8021086a30e471a802b29ce5724a94951109e61b4c270812b06fe044c157824f0fc21e3482b870b0ea20f84094875d143514fea4a884710663fec05b8021097210d42cc8da908b2022c29f936686ef008405b91e31d020bac8ce83771b7114ee05b825584d24a4a04dc43708a602bc01084350b4209542d1809b0a7638cc738808b08d6097c85888471ff620cc9b3857f291914ee05b826f0b46095431280210b6a11ac71a8c5d18be433c0a1853b0f4e4464143908f0032015c02a913728b60db42d58423073e1924395946e8b6b008425c84db108e3fec41990cf1c6a16c605b84b90286446402084590a120786a1c84f303f1026e010809b0b6216d471981e11ce1026e229809a8b6b00840708453015e12e426d85b11092211c4258049105620cc3c982a308b238d428494e72b9213cc09580fd0476166c2d9ce2d055e05f45204255816e008473b8e3b04aa4f7474045b1804236a45518db08b4302dc01080450b4211a42379171220236ca2d0c0450042168c7409495108e189405b843518aa16822d1d3dd016d1686b578e468b3f48e405b45998082013c8f88da8886f02dc1f2c5c505750cfe2798da0848318d412040db9a62036c3434241853653a2110cdbb01a638f20dfcce5062d05462048220816f054401081bf07ca10dc05b8e31189a31441758a48816f00840df8453016e0544175833f18a6476c736843708de0f9401584350b36040c721808d0a9a42c412043e5804206fc1f24597811611bc25c8435106e224c4238ffb106640149b393f50cd615e42bf938c8ae30bac19f8e991902476a29fc57f216110de22981bf016e0544010919d1b5d0e2e34c8291086d0c36255853f29c506fe18690ab037e11acad3430d88a602bc0a881bf08d608d418692eb0fea0c6a186c1bf0f360c320dfc1bf27ae05440df838b143a12ac0de80730b2e4204a7191451816171c2dc821f1bfd0e2e85584b90f36212493c8f82837f0e2c22980af02a20bac3e081bf09564204605855ba9c6166c29fc5b90a7b062477d41bf88de009c0df438b82a2114c057838b0a7a0a1c68f8151085607dc781804f02a2498c8ce8ffb277e37da29ecd1d1a3205441758ac5233a37da1c5c2eb08a602bc75e838b01aa10acb3a91fa8a5344848ed4527a4f23b7221bc2cd01aa502220fc41f26650e3e31a8526869712041a5407f8d2e0bac19f8275006e2fa403f434b85d60cfc29f41bf8092166c25c94e30a0212042e385b90036459c8dd816d23da1e640df879c84c70c6caf241f98b361de20a8c26302a200847314151869607e41318f75008a3aec8e78287047e013c044846b097210d4a25825f2796191442488470566202c7fd848926ce0544780434b83f20c0e235830284c707e4010838f0a5219041318daf086e00841318daf005601243208c4d18a2114c05b846b097210d41a5883724aa54a4423884b0bae13cc36988330f2616cc22c95c90b3621bc73785090a1604ac157880d0b2227ec09442638042114c05b853d1cda098c0108c53189e09da131ce310c8200c4131453d8042095471880d1004239bc2358591090e166c53a4529871e07e401080451c62097c4238ffb26ce0634027802124c65a0224bc0451c750e3e24b838f03f2431c14384b908d600bc12688af289610dc92a816d0b5644d46fe4497871e07e423583030972)) (q (ReplayFast.packedGroup 6 0xc640dd43ffa0b20ffc3444437815e3d6a20cc5911f45101e37c87230d8213ac2738540824f13b409341f38b223a1a093c1270a2903fe0f980fe87e7016423e9050832302b475781911d410fbe266805906fa11f412995be87bb01641be847d07710c165e68305179d0f6e5388a87234e1dd454e43d3863639421e7ca9515321d8c54b43b9a5e24d941b643058ec62f420d3c1a706090e4e0179078870b2f545d18bd30ece2e821bec6fd2be90cf620484050d190cbe5e88bcd0ed62e7a182d57725e2477a181c3dd07b60e1482942f3a2463c6a156d1231d4509963a086c084bf50bc78d425d80864bb212cc01926a1095e02f93d124e6039a128c04126a108fe284858484774d4403092f11fc61c246b440c394b2030a10ec2b3256107860cd8a6c83bf226479541b7897e095a0d8c745189504ee14d832e810f04ec0434193836e0972089c5cd0d8104363838540816f04c420a8114815b065c0c9409d893e2094346409b86360bca03dd2631e0d01de03d8077211901b61e9926c8043168c25c809d08de008408980ac8043026c04e80210a3e009c024846f011212e421a87990f3a1e6c419879310924fd4a6d90cd00da525426c837f0472093c3f088750bba189c1f940ad813a11bc25c93cd021a02dc04d809d015a00848f690df08de0124866824703620a1c2159293192a07dc18d410d8136043404e41b18a3e012423784531d924b441824021813a11bc25c80212b2a044e26d809b21be009c024846f011212e421a884710963fec41981770f260e0ca004021813a11bc25c9455013a026c8f680ad016e008421b8ed903625abc18d410d88a6158a056c113013b02b404e81e10476305c60a80b7053e087470a8c7903be53ac2c7810d05664724599849b094e18f45a68efb077e1592086c0ad013a08fc709821d1c2a08ec05b81e1053e026c0ef94eb0c4a013c04490052a3e1e9c2b9810c83bf026c0168849108e1e6c7fd8091200a05b40ef423f83c21c5c05b423b816e02740568dc703c2087470a815d25a6305c60a82238856084c16695c3252609648d682650942493210ec0b727aa078604e80ad086e384c04d84b91c060a248c1879b1092088a056c0ad0136473c143823f02da097c4238ffb200a077e1598a53063502b604d846b013a02dc25c821d03be04bc67280ad04aa0df20efc02f03c2077a10ec30301350786126845683bf01146e64113a946026a06bc7a726cd027604e8453022602dc04e91e303be02dc04e809b01ae130c25c802d21564b843cc879b1ff621248029279056658ac79141df816e02748f1809d0136035c26180d3097242ac3cd88490a4d06fe1378143026a0de480c409d8476026c05b8453037e02740ef82291a7a07820efc1df037e035c04d80b708a60a2410e831b23061e647fd9367031a580a04ec1df009e06fc05b803504de02720efc1bf0136114c12882ad1d920c6c0ba855503be02ba156c251037e026c05b833d055a11a48808c9519260ee219ec1bf0136114c10e42ad81ae026c25c83ce84a306fc06b8641013602dc25c845308d600bc022824d045232440f0c31b02ea09420dfc0b7006a026c01084b908a609bc0f080a7009e08fc0df8469067a00b404892df0f3206347fd82ad02860de48be945e869f050c2cd834f02690ab60c68d3d0452029c05780e32716508422782ad1e1d0cf606b81e1037e026c25c8453051202543cd884909ba0cf4298434f8312108c102433d88d202dc06b84b901360a2404a879b109213743cc8ffb26ce063411f826f02860de48be90b51de9078605b809b0972114c0df846903c20d3c880802d015e02443cd88490ab907860df846b08d202dc06b809b09720a2404a879b109213740f091010b223b720f0c0d70972026c14480950f3621240df846b016e114c05792791dba00b414480950f36212426e879d0f6a1e843fb888308d209bc01a805321660cf496e85ab2652078219ec289012a1e6c42492792cd63f220dfd4c1013504de14486588227467405740d7816e035c8f1811281af026c2cf811301a6339405b82eb026e19a433a80670042114c0df833d1ada00b4048879b26ba11a406b425184a202ba089c0b704de295c1c9859f0cea026c01081131ada06c41dcc25106350e4e2cf8137016e026c2298a5707263e7401694c1012211a43cc8ffb219e3b6488080af02723f1a1c9c8af01350cf6133820103620374916433b82ea0c1618d96af015d04de09b823b94ae02da09bc0b70476167c09b8fc4855b155498141379ada04da128d5d7026b09bc01a848702864464a0f805708520cf409a423b816e09bc08941378cea03e2089c0b7006a026c109825081f318ec13780350dae44fca82839f231e0b74b39409d813600bc2358089016e12e421a943524aa094442480f9272d026e04d92450b460084089809d026e36a204ec1130042026c04e94cd1c7904de05b8113004204dc71a846b09720c120f0c213004504de08980211c6a04dc01081131c6a38ec04d8593016e0ee421d41138476044c0108435013a3a0c312809b29ee211c62a8e47037a057405b84b903c21d4c6d941e19d0653dc4278841111e1fdc3128641090e014c88c813f028e164c62f8e83037a01cc20c828722921222089c641013a026c0de802108d60fbc02281e10b26044ca98423b813a) (ReplayFast.packedGroup 6 0x13a62c7802118e2062414992bb28320e8c5308fbd094218f470695dd09d2005c1be873c87df096c1f7453f897614fa2dfc4a1259d06eea2381ba8b6b007c2f88f8289b306cc0c88a4e892b180c865441b8512399220bc54d033616fa1cfc5f11f86007e022801f1dde18b400f839f0042105c2598e291fa634cc06d8fdc882f18b400f839f00424bbc7148fd31a663f742f38cb108e200ac22294e70da634cc1f09699151d0f86015883e873f007c0228eef003e18b401083e10b9e0e7a1f1c2f1173d0f8600f8f94873f3dac7e9859302ae4f7c7ee42fb8b26055a00fc01f09660e7c17d80392a0e105a17dc2fb008a3b1a17dc39f003e12cc17d818721fa007c316839f004212cc7c580db1c0234cc7cb43ddaa863c2a1e9cdd52cf237fa1cfd459003f18b4022801f073e0f4c71f862d003e0e7c1e98dbd1cc20f660218c0287a712ec144802f19724d3c2c98df2873f18b4022801f00420e7c7308e8d1c7e164c0ab860c873f12ec144802f012632e43d087990b2603dc3fb888f1ff602bc6868d1104724f7c24243338bba02ba00fc01f0c5a12ec02283331ba2176471f4333803e18b40228ec7006a00842e68ee483bf008471b401f8c5a007c0ef92ef0b6a36f42388d3300860f8474c41df803e18b401a80210976050c1998289005e0934234839f0c6e077a1cfc1430b36354463881be868f41b4abc835b03ca0cf2199c035004218dc746401f8c5a011400f92ef06660624520859b08360f4c52d819b149e0e7c1e0834714ce03ec518439fa676082c0dd94131aa61362199c41b21960634700841f1cdd007e1f1841b0312050c323801f14b62c1c5618b4f213a079c1998803073303ec5b2401f8312191c0a1859b0836008425d83990816108c21483af07921fcc2b482b3057a13cc27d8503221a007c2348d5118c644a477d9009092a0f74a038e8c8733050c0c486470b36106c010808b037a12ec219906d06661cac1de900107320f4c2a693b91fbe1834746439987322c945a4854d27721a3a199c59b031241b484e86470286106c01084bb0ad213cc281801f068611a41ec8d5106660e7c1d290592af22d3432983d31fbe3a342f296668ca72cec59a85771691191e0cd8f0c88370a2473743e3abae05f42aa81a318e2008453080111a723e2c8b183f287332cac5568b2506f60f8c20d91ff073118fe2cd8b6c8c5b18b47ec42fb98b20bea316c0451dd618b431f8c591ece3894ad287a70f36479417d8e928c5f432c317811f14c118be0dc8cdd1aa618ba31fcf9118623e44022862d1dd63d9c9f28e93051240740cac041032918de1378cb28c5f101426c462d8c5e18b425987848c5b01147758e251d260a2420f818d033618b2317c045230e3a4c6cb8d9b1dd600bca6b87a10f321fdc4478ffb04723f6c9ef8fcf009e4d9c931818d0c5b432c7984627a4064e3ca754611a7be3f120abc15729d5173e2e786108c4300ac0fd84711185186e266968a8c3318ec17191e8866b10cc19a92028c2b03e47744613804239f2306d3df1d31160665c80271bed115e2c084568bf3096c1f945f18c1a17e42f8861180423f4a306c5f92b9a3e52305c4770a02166c00d8337883a0cda304ce5d1b72569471d45f9a67217e22c0cd2f0b024d6a301d42914c117e684085f88c03155425594a68bff164c0138cb88bf317e473785f90be200847c585f90be2380423a82890976479401387a11972220c2c784ab2686140455b800f003616ac9a892dd0c9e369c395841d0ac917e62f885f90042573474645f98be2008425d95cd1c3e009c624824c8beb4cdc7364115826204522f8d3dd1f2117be857882705c61cda0b5c7b302d6020a2f6c01d024d17a61448e688bc7050485145e1ace207ea25cc47b0bce12e46b445dd88fe400a25cc617048e16ac25c45d985124d3a000c001048e0af414487a30b56186c2ea9317111222443cd87af22f1173e01a85cd84de0fca06dc5e7099a18ec06d45c980662faa1fad12927b508e61448625057a132c3d18001202e34bc867935b2a9619cc11c94ef00960fd43ef45b5851216d22dfd35b066b1ebc19a45b58526296a0fdc02b03f516ce01785628b6314242ea84648b4f44746c345a38e421d6c391815e892f213c423888f107a125a2d0d40302d1167e3a582bd153255c452f4599847e53aa2cbc1c5003a10ea2c2c28728c908fe267805f0e9612ec2c88847047e4d2c41e82b30baa474ca0b84668aff009c29c456382ea04e2248c1751a4908fe267805f0b22131c3a5884f108e4d2c447883d0baa468c2338491047d135e42384d68abb00847cc454181a21d84ab881ab260114fe67984dc8a7711c484c4531a96a480a293c6410cea147e0c4846b8b3611aa20fc7b121bd0a46148841e89df41a45e844edaa864634531432f865e13b43ba876d17b913b61978bab0ed22e9a1dcc47b06fa0ee2273c17b11551386288845e89b3295453782f114bd130e24f946a813b129c04e443988e210e221dc6b7087512162c98f6c824f0044093407f890a01fa085c6fd021512e623885ee82470c1c091413b8c7e04ea02ec45300b90d1e0f18346892f131c33b446b88f63bda088c5930221116625d903488af022c5eb42338d8e08ca21dc6ad17b507f637981fc86574044195441d88ee32da0ffc1ff08390cd604583348633))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee2c88fd280db4f7c8c383fd00f601dc8c3806d1cd101de2cd81890c760ff4000807d0aaa2984aeb83a30022005c00e8127153e0b7403b8487236e59ca036d4650f323fec03640578b22015a0f5c28901f2024a0f3c69b000107369ef869a81f31e8411c879880f717a47c6406d80f63b02000cef32102000202ac0211f7100068c3800101f2015401a806d0286008431b8f9881f3000402a80f9006a01b40a1863708cd03e603680f902b7335c01a81430c6e008476540f9805e008425f8035071e08a40a1848704de18dc5f480f92bca06fcb3640f9828600d431b8021083101560008f6f0002398c66b806d071e000475d8021005e12fc2c88b5d2bca0a1c0b68f7127be51240e68f7680030004036814300aa00d407c80210c6e3ee207cc00119ae015401a81431b1a01b41c7863701f1048ea2e954681f300840a18ee1223201042c884bf0042360c26e88471ff603e480b8fd080ab0004036838f090e01549ef8389097e164426e81231f2501560108f86800301540008c5f18ba01b41c7815b1c6a164413b8e830a8207363a591cc82b712fc0108e7d08fa164426e93df1d06048e15e8496800301b40108055071e050c000815b006a18dc091415ba4e23c62000c15b090e00040bd93df1f0105ee0108f7a8247357476a80d102461504a3c8fba82b70a4c14485910c7d01560ad806d071e050c243805500b24f7c88c8cd71c6212ec7368591057a015e24b84dc80ab121c0a1815b00da0e3c0bd911904de015c02a8be90042318421481350b360d3c20281f316f20f8c5b1417b82b601b40b5c0211ccd056e1c7806d005e3c62036d18700da3e6c66b8ecd1cea050c6a482291ee602cc18d8f1325d61e641a791191ff63fe40c68041091901b68c3806c81670a4c0c485552c060e8c27392bb03ee18f40f581e48137155405990ca80f701ec0278f8480db01b404d83731dcd026e036815b071e0a240c4816b0b36050c02280d101363c747f487c282d70a240c4859b1936327c76b816b0e5605ec6338b3b0ee63b045958423026905ee2cd95dd09364aec760416b805e327c64d90c10c4a1854760415b87ee38e204dc0d1273501b604d806d1d1e3efc0ad8f2d063615ba0adc1891b1e36342aa95d7034605ac7c6406d8136022c053838f00da31a46368e7f086613242cd818902b6392c2a6817b0e5643d427d81e71d220af431281cc83cf06242cd847d00b213348ef82ff04a60d1c289842882f711f402c814302f60a1c2f480351fde084c1f980f508c203142df417b9c9615349dc83991d22081426691df0c760cf4abc415b80da31a423e815a82d700d42fc415b8286432c530815b03ce48920adc1890286166c10285550346575c2928a6080db050c033859b0312056c036839b075d056e23e81430b36062402c855502b61cac87a95dd093605ec1d190cb14c24aec54f81e7002205acb2f415b8aaa06242cd82890286478401683990f32430486e82051ff6188c059c18d07461084058409b828602cc7478fbf1f96056c04d8f2c82b73f2c6c78d8d0aaa05f40d195d7219629840c68011003a4d9c3d3879b28ca0a1c7c681f728b6096c0f392068167029c0a1838f02b607bc1d78e4b1d0e03ac2cd81890f86082c84e83fb2af20c641cc872b21ea140c27d80b318da31a489483c1158603ec5b283ad227e0d0a1e0c2931cd102ce0a1820b01662c1c3298a3d05661ac4a96852d2b2e439218cc5e9006a084c18c43af86361af2121c14304864a7a0bdc17b051228c452d8a4101f6299c1e0859b04150e661d783c9078a2b0c1cc8b06875f2b7c5b88b4701f60f045c8415b82860e3c033859b03de056c395818921ea13cc1cd8e4b1cfe3a1c21980310336013c9bc93670c862a9a1cdc72d0512478418d87a1155a2cec58387f70ee62cac17b82f903ce0ebc15c837f15de2c942c0839a82b7166c0c4806d1c9639fc74380eb03361534219804f26ce4de43d386230f8a056c1cb913f1cd101b6144831b16762d1c58383c900da2cac800876d169110861598a9e83df575c0be85550346050c24381ef0841160640a87bb27cd10a6214842306d914fe25f92de89d34f7c74a438f8a7e11f40a1859b1aa2136432084e90cea0e3a274c4e909b114fe26c86410a7e19d40108d8b071d14fe26c8d9d09d336641c744d9803e021212ec25d1c65119e0108e72881b41f498744098df6119205cc40d28c9007e2f8801f01723f1a1cfc0332246384a09bc4d100be179c8e984670d121024b3440b98172007c2f88c311f0502e600f85f11d0a17c400f853f073e13a426c80e709761604267805f20f602e40618125293e11a45658136817317c400f853f073e13a405c4581804212ec05785ff1c1d02e614484d901ce23a425d80b90b0217bc93885931eae4e0405784590b6b11a42ea90f289b316d407384d90512296c149862e8b6b395c6d983d91c6908e63fb888f1ff608e229fc5b5186216d41cf84bb003e17c427485cd09ba21243e2853f0bb2180c72393231cad180e25d84dd10921e6c1448acb0129176601085cf00e600522e7d11d1ab902e6149962b219602e452d453f81c6136429f8e351cae055c24a8e828a7f0a2429f45cd8b263d62274c5b5003e17c42748e8505120624149831b160d13a62da839f0976007c2f884e909ba21243cd91e11d09) (q (ReplayFast.packedGroup 6 0x53499c84b3055206040c380af00420bca0a6cff501df04848eb812101de4ce40a680211da905360219193076903be09081932a4a06448c9814d0302218423d81ad192a004400793a1206610040dc812501de11942f2873d074e2d3418e414da32605320c8c4bf232606447ab819723ce3fec42381c4832350bc8c984bf0322479c7fd884729d6010c60182aa829b0d847574121832604840d5814d039a56a401085cf23b602bc56a8d6f1e3507360c98121035605341388529015e164c25d857e829b04840a68ff503cd05360d581210326053417f80af0396008405790ab0f36212425d92791dc9072e0219346829b0b3c2cd850109561a5ca7181ed0b8e06240a641ab824207340c981ab039607de0108c650956538c2dc85c7043d072e11593428357064c18c81ab015e00841ec8e368357077c0b2d58f0042319472480eb194a050e0b686be8243064c0b281f70042050c0908fbb015e00fc0d541218242050c0e58f5715aa17dc79041cb839600842e784cf05171a6414841cb8286072c7aa814f1f8d072e212818d007e11eca4f85090bee046c2a68a6d1eb106aea488fb8828700842cd80d50b9e10ac0c481aa82433a0c09081431cad04861c581208357081c99d81ab1fc647ea090ce831d02035462f859b0206391c2a6812108d211bc73e93d117e2527c1598e850baa14243a58591111504862a6808d1d06048473e843509f21a02090c0d51d0604849e8847b085a1c24ab88e850e96072a0fbc165077e07dc1458edb1eae065c0ba956e85170efc145802707f73abc25e8148851752441ec80431eaa189479c8f590b2213b43a59693023507de0c9816503ee35cc0108fbb04da3e020fbc02103ee325476a8ebd04db11ec63c965b04d907de0fb83be824f15540be81a3024d07de2cd802107f611a40fb828b1aba02cc3368f1a851731e4b2d826d197a19b425092bb198509b60c4859b2ca22d3487a41f78856347c336828d03ee3c0a093c21305163f5c0be859b2cb606b40f2827f024e0b24360826d06d90fce21583f287f712f41fd43bf9c6a0efc1ec8e56877f38d47418c5f08560a340fb8e472a863fec42384f929d505960b2848d077e134cac593dd004e02bc0108f89007e158c7e944d38a02166c255848109a6112a1dfd58b077e02bc0108e89007e3a2a269c2cd01aa003c0099013093e12848da8d850ac90efe0c983be8933008474443bf81aa12ac166859b0a02538c24085b90b8e006c2259167001e004c8dd856520260efca70448d88920592230c4bd2bc902eea4f846925b602ea224c1930847133c88e841d27b611dca4f8421956e14442e3912888131e843cd888f10924c5c2da949487f710ac6b3416582ca0fec010840927ba3afa204c0430a56064c2a743fb83be07ce02180211d16300c057958f1c92550c7fd884729d607cc7464165832612ac1fd8501268611d455b91710022003c27884050c16009c7558165251e3a72202c60b008611d49a1800f0a0213c40088ab7004e12ac25d8165015a0c6c96f43ff8cda0a3408d84890793432c53082cb07910fee0c984ab0a024d0c23a8ab70022003c27883f70c1638bc89181651c590fde23a8501268613c40078011156e12ac25d860b02ca0ebc7fd8847073213721f9c28d03ed0dae37e840882cb15540c195c502ca4e8420081b906d6049439e85a508c90f8e2b6831d06fa459a1a7c34f066f31d419b43c9823e06e21e0ca6100224d0a1d7c0ad0eb10e6e2c985568733164c2c88e60871f12048d48448829f08fc0a743758e9602121b9c0211c390d4e6dc803f1b590d3e72691231cb90d1e2e391a90ab244a41d58a9e867b4f54733431983260bfe2668475197a1a5c2f386391a6208ea16ecea907fa3a9a13bceb507fa3ada12dc4cf00be144c061424380423fd47074219899a086423d8cbc84733fd405742198d2e179c26693510476005c16b83ff1a621a2425394c683df09b436041e7a7aa05ea0e6c0211fea39f209cc1391c2d071693c8fc8837f148ca4f4143807e52447404135a0220a6c31a824107460a0c00e821704320ba4a2b836506a6101455a81c509321d048e2866481eb420400040778c7602d2036cfef075203d2000c077026a01b47cd814300423e6469e800100fa147a0a1c06d026a3e6c0008021039a3e6209ad187026a050c24384b10e8a06242cd856b1aa2056e24f832a826b04d4036802102b6079c739415b826a008424381430b363544000806d00fa00bc0f79119069e06fc020818d063614fc0ad41ef83ce3dc209ac06d1d9a04d473a41e7839a000209ac02f00da3524000807d0286121c7b9803522320d3c0df86370082063418d8abd1f450346a7d9381097a3b42036c06d0002034491c869a81a301b4000807d2a8e0b840a1859b090e354409a406d80da01de0688076824f05f41d593f7251501b6243806d03ce00040a1859b1aa201f428f848700da079c0a1859b1aa203b6269832a80db01b4076802127be3dea076cf7d00db01b403bc59b0286000403e81890f86082c211929f090e090c092908c80db4f7c0368021230e0ff403b80ed1d123b847939469113103b603b859b031201b4010918707fa06f40338e67004200bca3494d701721e643ce879b0b5e3fec7fc87b510923afc782943f063603ac2208109020a0dd407687871fc9) (ReplayFast.packedGroup 6 0x572c1f0807923ce4f2c11b837f049e1f8451a93a719cd037e022818b020503460778005008e12ec23880c309b64d3ca9180de818703bc00280470976021402284710186061c06884db108e3fec081804304760472081c4b307ad03460c384b3005611c421f84a50b225224a4b8849033620ac78a91310885030e0778005008e12ec23892ef018619a406884db108e3fec0818043023b0f8403c91e7279608dc1bf83f10fd5040e25d847109b6211c0fd80450866064c7198c911d764d3c322964501663a7a068c43f097602142388e77094a353c6a5859129122e6c29d40c389760214022802b08e21a6c06184db01a22124423884b050e1e6c7fd879325d605b4a248a990de2040cae59400820701143a58ed081bf01146718ce7147e3ab2061c0451cf239dc11d8e32808f011c25d80ef005611c492a81f503f501c62cd8568808f0014077804700e101ee12e8e5480e312ec32084711de6136c4238ffb00e238cc02183e123ce518c11b826880e311c426d88490f3607ec2d5802b24aa13cc1fe92eb01a205b414394dd1605011e00284bb004203bc23880471ce601c405795310b26212429d8287104501c61fe80211f4e12ec01584710b36021420c846124aa05b418d84f30239011e002804701ce41ec02f84cf1de62204092840f0185011e88e81930a3d001606f91d72922037c077819300f6008400280471d122b542fb8f26808f00840a9803f057d00160c980ef01be01ec002804715aa3fd4038814f0bee3cca038c5f71e69011e7fa8e95029e3a5a002c05f08e212eca988593108e20f400282d90d2e186c2f391d30a1210c4344400588e200aca9888491056110c4258793087216b42d784bb007e054c267805f223a10cc0c98c7b18ee39b40989123274e13d4ad780711c9e00140238bf108f6202c2f5949f0a96144c35182d50fd20dbc127407b824e02bc0f384710a525a0c11580211b06166c081831b00f6289a115cc75038a39aa0f3c127015e09540a9816a826f022425d854d25365562093c127026d04e60c484cf223a127209bc471239656a47b484bb09b608fc7b54127824e054c23881372a5e56a472f9495047e398209bc05f086604dc21984bd292a1894423813929a2046a09cc0d527a20acc77c93f2826f04dc72f95af1c9e591426b8570824f054c23881392a5e049a09cc05f0272079c09bc2d921a61a5c09b41e7a396397a09cc433292a189442396451c85049e0a98e5281bf524407780df024e04e425d81e6827304e4891838082730a3c238843325523ad409c80392c9e046c046854d21620ce209cd2a91d55049e077927501be0a3c07780df255211c4430801114c200ac08d81270f1e20a496b844301fa1412093cffb075d037e0778471046a037a07bc59301ed037e07781930456049c06f8e2f087216ac09c8d0b1c7504e6717843908e200aca9888491056110c369884f111e211c0108e37187a30e425d84330b5a11ec46d8e3f14f21a5c71e8625216204a43a591a30a922194338823d10ee177a093c139024e38f40108ff51c6d049e3128c3f08e210cc01094951c6e38c44238c55024e38b2115c0ef0526010c238822b29220aaa115c04308e2064c11d92ed1cbe08ac05742aba5da3972149d491004203bc14982ab057f0cf474542ab81de11c40c9859b045611ec63b8c7b1d32164453a8bb7147e0c42149c4710cd208ec24c859b08f63a5c3a5859109da2ee4a4b8e4d08065852134c4bf005611c41f080792b9607ec92a837f0da6093c9d587e10d4228d211dc625097a11c4a4a884f111e1f644238ffb00860f8403c95cb2796479c087837f05820afc805422b8bce133434b847b097232f4270870710f208ea0f3c2690bc104e6a488e3a81df03bc09c8e0303ce00f409c80ef1c0600849a18e0483cf03bc6fa813981de04e40108f99045656a40f34291899e2fc423d85e5293e144418982e50a060c3a121c14f010907be1098c79052607bcaab422b81de04e42ae81e71f3e12f412141e7827203bc2ae81e71d92010c69e8193180609b47a241e781de3dbc09cd339027203bc11581e7237a09c4255819300423504196857c83cf08ac077813904e2079a115c13901de08ac14880211ce63e9c25e917108d2136c424833b26350a46ae6822b827203bc1154243810a08fc8bb422b804211247b8422388424f6a10fc477099e12ac226844b0b8e13fc0f64139a67204e20f6c477197a10741fa41e780423dc209cc0ef004204e476595cd1d7506ce286818f8b562ada09cc0ef0086064c09c8c030a9e02ba09cc1390326101209cc02103260fdc73940ef8272475c077818f048603bc0c781391c2a06cc6e391931bd2164c31294eb1806211c0049645061104e6077818f027207360108e0e8273063c07781931fea04e20d9d4911c2504e670a8db3005a37dc0d98de902ea04e20d9cc1704d9063e077818f0365071606a82228367478c0108df8831f54940c982ff032603bc0c7847522e2108c6e1418f81de063c0d941b99bde158c71441b3ab9a495c6fe41ab87e60c6a0c7c0ef0356063cae6839b005a12fcaf281751bc9063e6dd862503560f046d680a701be12fc6d5818f0366232cb1b41ab8326182a0c8c47709563404a40963d089a141c0089318829b36a41a98dba82433fec6ea83d30012498a077c12101de))) (q (ReplayFast.packedGroup 6 0x11ec2f39351200e32f4261804100fa12ec015847109b654a442585ab0f2616a40379167048e4b8a081c4710056001406f82eb01724bbc2cd810305d6011423d8a752c52164471f414d9d8a12ec12695071c79040e1758045004238dc1268289286e437427981a881db43f475f40c3805611c464140b981be00141758045011a3bb425d80b901da38ea05cc47109b621243cd82eb008a3b0c97587552ae9023606f84bd0172023406182eb008a06e462c8103057a12cc0a6818126ae303c0518011050e40cc9d0818d1d3609ec3f99063147237940e48a2a829b02e425980c302060bac06f81b918b252140a6410381860bac06f81b918b2011404680b9097a10cc6e084b3020636fc0c08c0f1b8506e605c84b3030e43f4061859b03720af4175808d01be0484700414d818605340468433082e37520dcc0df01860bac022808d017212cc0c38157a1fa370a0a6c0df01860bac022808d1b9a053417d8dee829b037c04680c305d601146e682bd0b3638a4090c6690b221d2c34d9534818702e4a1780b91862055c04684bd0cd206e40618121108d030ea7b814d0272023433480df0866046c2a6823d018506e60a68139011a12f406f84331b82040c6df4157829a02e404680df02ae50bc6ef415781be02346e68c29185a04e40888dee829b083c05c40bb84b602ea046c0b9097a037c238802b000a5254175884924aa423c279808d18b20534259815703024cbc051872b1541055e05c800505d6037c0468c590966521405c800505d6037c0468c59008a05343128471292a211c699843318aa3a720a6c2eb008a34cc25994851d850236238802b097a495427982eb008a34cc0a681870966523c2a38555086642c404690fd1d390536175804501db061c259845a8173053405c80df01da0bac02281571b520bec6d6415781be03b41758045029a02e425e802f02ae0a2431294d719721e843cc87f7111e3fec3ec81b9057a03e49ad82f7038e30020dcc3d51b81055e01780df029a02e40dc40ed8042053405c807b1b6a03b4057414d817219a406f8471000a34cca4a82eb0042212407380450f3608ac092d0ab02d102e606f812505d64bbc0a6815718e202e45f980b31b5d02e625e802f017208fc63880df185e02cc6fe40b9805e02240be802101be0bac02284bd086637345fa8bf905121894a6b8cb921821e843cc858f111e507405c870f0b5e16b42a484590ae621948c58877056e177a0abc0df024a0bac977814d008a10cc0ab8db91b56105c6d44157897a00bc0ab8237047f535c65c87a10f32223c7fd8d2f0af64d6a11bc157057a037c6ef831b284d055e01780df05d601142198dcd1b7e1894a6b8c550f31053601082eb008a19a42388d33029a055c115d0411c6d055e6388d33005611c41758045097a093465180b31d850536238949510921e6c4238d3305d60114219814d1c764ddc716414d9a6600ac23882eb008a12f48f6824d2ae9037e1fe814d02ae0dcc18f80de81db16cc70f40df829a055c01083fd2c02376c07680af01be387a076c157029a00841158c1f07fa56cc076422b8042055c0a68db5005e583c18d846082af055c1158907046e52440724237846e0ff40a68c350a4d08ae11b814d07fa055c01895b31be2190433a822b285e16ac6f08be30976164c2348aa510cd08de0ab84bd258e0094007818b0e8a12d415d8ef30b5617cca94846908c6119424f834c83b30a740ec420fa3ae011a0abc14d07fa083c0ab8dbb1be208e46e787d3063e37820abc07b041e053411f8bf31b5a164c0ab82371b5108fe03d84bd041e00bc18f823f0b26098a11fc5a1029a08f62c88df284770a6c0ec420f829a190433a83fd041e30d428f420f829a190433a8189041e2fcc235420f8e8a083c11c8469031201ec17586410cea0ff414d81d906d611aa11cd11d046f133c195420f805e52545d4820e83f716442cc41f5aa0204d20ecc6350032018c14192cd2b090536238814d077620b442594f4829b07ec0ec83fd03ea053472f41f5897607d20fdc4bd058607ea115c6350536133c88e84b5062a0d74332963d11021c74275826481a312fc068934e83b300140ec84bb03ea053411841f5805611c42cd833f24a90536161843881a311c425f943f07c2211c1768a7a80f704e4023800501de10cc0c99491029a01ec6d48ff51b5a065c2c980d11b7653ac4238ffb2886079e15982fc829b05342c984bb005e14e20a6c14d047237c20a6cc05005e379414f8c792cb637cc5a6859108c20c6c0b693fd035a1fea03dc0a7029a41fc03d4139808e464c092c125008e00140778139004236d40558e1a82a7022c312929114c504960239193008e001407781252bbe054c5f983f282a702ac61783f2824b011c00280ef03263fd42198139024a36ac6dd8db9011a15345f688b0824b049409c80ab1b9a1c4c6ef4139831212c43a282a70b3615ac34c960a824f1644715412581aa133c02f93d123120b4409c410d88f611942f28b4d021a1b0208ec02104d5040e4268dcc81bf164c0bf40d19b5636b46dd8db9011a15342c988b0818737046f78df1011622c203dd3d51175011e0028047186237d2023c0051b62011c5888de6808f00146088193004238141368df4800b00140778471008e011425d80c309b6211c4258ffb0f26034403d80df0086) (q (ReplayFast.packedGroup 6 0x2fc4650949f232a486c2f9851d0a2e08b489584d9080e16441824093804e023c02380c3000a03bc00f828901261e6c42487a111060084a7185ab0c9e192c395848b09ba312c2c984368187007c00280ef008e0344ae68a5d004e030a068c047000a03bc00f82890365030e78c8f96808f00140778021003e037c068800501de040c0238e350086030c23480f701da3a0a07bc4bf1d0a164407b40ed9c6a13e431340c385464f2c74182b3099a03b2023c01f000a03bc8f287991ff60a240138103008e11a408e80c30249047600280ef003e047c013811c823f47943cc8ffb004e480c09241038206001408f95a91d05047e00f800501de0a2401381030976047ca7c4103800a042c00f8625097a19a400280ef0c820bac01391e5051232d465c90c10f4211a444790f30baa19c43b2810281a300140778021003e034406fce7d004e3c647de40d181be0014077801f083604847328ebd1f02009c8f294fb01a21e62092cf191db9048606f80052b523e0208fc4692a06047678c8fc881bf00140108f7b003e001407780df003e0014077841b05d6133c73291e508120acc8e98257031a3f7c781410b83f63a12081c69b09b1037e7328ebd1a3a346406dc0f923c9007e06f80db000a008400f93dd1f71037e06d8021003e3e1a06dd58b000a008400f83e51ef5007e00280db003e384cae680db003e37f206dc01f2b1600141f28df680f31374a7584bf1b9d007e00f807901be028600280ef05d60a64812955b2149023625995d32ab6028203cc0df011a001476c84bf0402007c07784b300f2036c2988fc481bf023400f8675000a0a64a1784a301be54ec7aa839f1e3d037e01d821e811b007c33a808d0616001407782eb053a0ff40ec84b50c6a062c665874505760c0c2f986050b8216dc1d2846502160f8a05cc4bb1d7a3e047c185910a61023600f8675223a0a4203dc14f1f05007e00280ef003e029c03d808d017231d433a834f066e060c53081912196047c079937f068d02e60218a5d0172300c3368f692b1e3cca05cd5cd05d60af4313858f02423e52046c4bf011a3fec423807909b902361009203212a47ac7e2407b8cea040c1fe82eb014e08ec15d8ef3063e12c43a285c50c0a17cc1b58465177e142403d8f21011a3f2203dc6270b1e0dc41cd401f800a007c1fe8a5d0171007e33a80df003e01ecae68ec280f7007c23b949f099e447433a807a821f31e42e585e2803f19d406f800501de0bac7e282011db201e42cc801e81bf037c081c477095a170cac3800f002658f41b5813b0281037e00282391db638d464a80270a3e0fea05cc2010c323b6204ec5c703d901ee20e822280f30bac1008591003d011ea9390de800b027401084bf000a01ec02380792c1e13744238ffb0c7650bc965821d1bb502362a681e080f301ec9a8800f2a76011e0238079013a0084002808d1b6a583c01780de811b01e403d808d0172027206fc28916b902e623d80c2811b027402384bf000a1e9c7fd879b108e331c85b407b80f600140468c311bfd01ee002808d008e01e46dd802f1e3238aa03cc09d0042001404680df1c4e386c03c81031bdd01e606f80050042386c6178c2b04da37f2023c04700f607c403c407b8272027425f8005011a37c40108e1d00f638ac93c88490f8a4c8c05c410384a2300a07bc4dd108e3fec06140d19ff611a4061c4cd0c764d442f390070082518c1599220817350bc6f0409d800a023406f809d05d601146e780b9018631646e0802129ee372442487c526464d446df800f26ad030e05c81870185033e007953a818702e406f809d05d6011400284b302ad02e606f8005013a0bac0228dcd1b5200bc78c8dd0813b0014023819300f2027408e82a5019d027603c8047000a02341c3407980f6001425d8139015e00846da806f805e0522002c08d01be11c400282eb00de12fc03c8c59013a136c4238ffb23ce06341d781810aaa20249ab409d81a2010c04e8399076a13342f3847b0186117a04ecc031cbd01e60378cb129ce13cc02184bf08e2023403c84db0256211c7fd946323ce0acc0c680b9030e040c2cd8205275a4f6470691b501ee154c2a8902d013a1a442fd82af0bfa226a081c187097e11c426d88471ff6479c0c6804328c60acc03c812b1962539c279859b040a4eb42b483b301ee096487240f7897e11c426d88471ff618841ee40b9800a01bc25f847101be136c4238ffb23ce063403c812b01a20084175808d25de02e42cd9543040605f472440b980f212fc23884db108e3fec8f3810f07c2010ca3182b910961e4c12495cb1962539c015844501160bac010843301ee16b408192690f1621ec2ed80b8820711c482040f780f212fc23884db108e3fec8f3810f0086518c15c83e10492572c0688cb129ce00ac22286d31d2a483405c40ed8c76447c89c40b98bce29dc547860f04662a42037c0df000a0bac0228021005611c40378c59017203b40578ebf2226093471b803926ae0ab2076c04508e211ec53c869b26a2179c90f804101ee030e015847109be364453a884b0b5614843c992890c3902e600282eb01be01bc62c804508e2023413b95311092211c3cd8ffb024a1824761803926ae448c16e406f8206061c259808d08e200ac00280df05d6011405c814d0042030c07681870b3613cc70693d9236a) (ReplayFast.packedGroup 6 0x30c06f807b001201ccb3580a481bf011c002807b05d603d479c40a5800a0bac07a80471d5e023625d858c80f701cc0048047000a023403d847d014a034c8808b111e890296002847d008e3b2425d920929523aba046c073008e0e74002407b80e600840238005014a3b52039c009097e01cc03d808d005e32e42c98005014e023c17580f501c60cca03dc00900e6023425f802f1972164c00280df27be0024039808d198e1e643d0888f097e0bac07a807b1e81037e004807305120234017800505d603d4057847900423e2a046c073097e00240168cb90b260024023802d011a01cca6b800505d603d46778ceb01f24f7c7ab408d80e6002400282eb01ea0a240108047015e11e47de40738012029c0478005011a01cc06f80f501c6177206fc00500e60234050c05908fe037a039c00900e6028425f806f000a03d479b40a180e6011c7b740738142002403980d1805e12fc0a440a1800a02340048073025e11a405584330cf200149ef827500b20dac0538f410c4a04dc08d809b85fa298486582c906f23a6c5824073811a001433c8009097e011c68f847f00e6028479c408d80120084053808f000a023404d80f51e8e038c05cc1951805026e004808d000a19e405c80d1013602bc2c98021008e00149ea951b0fa23eea068c0090042011c6ae800504ce00d414386d718f2546c10991032b861ba4016918f004616ec04d86c1015e03cc9478f1a811b00847b8808d001202e605594fd015d02860cb849129ed023601080471ef5021e259808680130014a2c8008810f15540464041a8b20012004c0050012335c04380f527ca00840208e370bba38c2020c005010e03d4004802127ca02842ee8467015e53dc601819710a201043eb922f1bc63a32050c0870172028417d8e628143001407a8e52810f00140048cd7010e028406840dd804a0c92050c00501ba30fc05081de81bb001406e848701da016406f40ed804231947458697032e164c00282eb0cf209d460194f70082214488c87d7025604fc0a381d505a6102c84240dd853e00840cb808b0b26001425d843329d622c460188470a9a01047fd80b10566121c06e80df86d6028206ec4891c910346002800919ae38c4002808701a2065c25d80dd27be3a6493c8849108e1f147fd93230162079c72740dd810e034401084bb1d163a3493c88490f8a4c8c6b78e4881a3002425d8087032e164ca7588471ff602c41598433011622c42a682fd1c8502ee33885b10b1502e6002816b27be39b2050c0350c6e0bac33c82132b864cc416482ee813b17ac1648244810f00140048cd7097610cc04d80af1c5e4f7c23f8e5f013a0e6473084dd010e0d7c24b409d8136394a043c54d02a500260238005097601e472b80091ce253dc010884f108e39f444793df1d0601ec0858e348013011c03c8e570b2600140698e35010e065c9ef8e830c4a53ac601884700123fec62a944303ce391a039c42b04ea0374039409ba33a0012049c6a50d5e174c9cc408d830215aa043c0470c2501e6002804700020374002804722e60002039ca3b0412021a023d081000900ee0c1809a804b109c653401f82564d02002c005008e00940e68005008e00940bc8005004a011c00f80ef00e6371c01d8db3051210f201dc005008e00940bc8005004a011c25980731b8e12fc01d84cd09ba211c31d822f1ff62f9470b85471bb2498c0cd804114da142430d4073ab5200ee0028047004a007c0778e15097a00ec6e3808d02f201e201dc005004a011c70a81fb1c2d009625d8021008e0094b078092804b2974039800501de00ec010801f0512011c0128c19183a0dcc6e480f92305009600280ef0076007c14480b926862adc012841280e7028401080472c1e01cc01d859d003e02e400280ef00760a240c7930a80e70284010804700e6164c6f5407380e600ec047800501de0bac07380b9003e133c05d81ad013a2ada05cc047024e028625d8093800a03bc00f8583007700ec0238021267236d201dca5d007602840238da9000a03bc25d801f1b7602345f68078811b213c423888f00f73fec22b403b88ea09c4879911d099e011c00f800501de0bac320803b1b762fbc0fd84d90be612ac20e8d012902057c2839128808f0084049807b008e023405c8a5d1c6e318402181651806396205cc08d00f6011c049802104e231840fb408d80f6011c0498021011a02e40f98e36817301ec02395cd00f6011c049808d189e0fdc718408d812601ec0238021011a4f74733408d80f6011c0468477007a328487985e5223a043a046c07b008e11dc87984cf000a03bc175801f0c8202342c884d900fa17cca408d010a0e07b2046c07b008e12ac23b90f30bca1754a4f8509223a133c04984bb000a03bc00f82eb09ba213c423888f107a17d415993d123a6095c073818d03d2076c2c385470a9a4f6c2b38c4109fe079203dc005004201ec99c808d1daa12ec7de859109ba211c7fd954304bd023605c803900f6001407782eb052a023205cc0b9019f033c9a840b980f64ce400280b901dd01ee618933900f600140bd407b80f611eca4f85130a222fc499c80050bca17ac01085cf007232840f7407bab524ce46b5800500f6030e7ab81fb1eb101ee002807b1f0100ee2408fed0b8e16e460384af0076007c00280ef05d6190402f84cf223a)))) (q (q (ReplayFast.packedGroup 6 0x3d40ea4265a85e04da0e6c397227d0726a17815681b7071c05081c9039a036c0ea426395820a2a059cc710165005618380148077018c01d41c5864e071212fc6b90875095610b92b283d741a43ad87230ac903be07b80ef04aa07ac0fb425d83ee02ac0ea425ba1fa030a000c00114c9096600095e884af0004a20425580023082128c0011845093e0008c26849b000466742438002363a11fc00118d108f60008e90847700047474239800235f211bc0011ec908ce0008d92845f000464e422d800235e2115c00119ed088e0008cfa843f00046db421d8002396a107c0011c9508260008e92840b00046ce420380023652100c00119f907ee0008c9e83ef000471041f380023e320f7c0011f9507b60008fd883d300047b141e580023eaa0f0c00108e5077e0008f9a83b700047d641d9800235220eac0011c2107360008d5e839300046b141c780023efa0dcc0011f6d06de0008fc2836700047a941ad80023b5a0cac0011ac106460008d64831f00047e0417b8002388a0bcc0011fb505ae0008f4882cb00047b3415780023c720a9c0011d49053e0008f2c829b0004797414980023c1a0a0c001199904e60008f30826f00046ee413580023c92097c0011e25049e0008fcc824b000470c412180023e1208fc0011d0d04760008fa2822300046bf410f80023f3a085c0011c49040e0008dec81ef000470340ef80023092076c0011ef9037e0008f7281a300047c840c3800237ea05dc0011e7902e60008e68815f00047c740a5800234b2050c0011cfd02760008e7481370004636408d80023ba203dc0011d6501e60008ec080e7000464d406f8002326202ec0011dbd015e0008dca808f000471c404180023b9a010c0011dd5007e0008ecc801300040b6817d1c9603ac0cd921710e1001600080f51e91000600f8b110082007c00282eb01ea002400083fd008e3d5c24284bb0b41007e000800907fa007c01085a7013a007c00083fd0012008403d401f800a002400f800107fa0fe471e404180ae017401793610012007c0008641000a0104069919d04ed0176004800107fa001402e80d300f10176004801f00020ff40028e3d26923b4202bc009003e00041fe8047000a3b6c0698f9e801300140048053011a12f400086410cea01cc01780570b26121c02e836b099e43cca4f85e50a220c4c17294f70e7e140caf2884902da1e6c2c2865e80bb023402b8073005e4a3c0108001000a48e403740578012001406980f5015e133c02e801f192e015a039c001000a48e40108009008e3dec2678072801300040029239011a007c004809b117a0c7c74e409b8002001491c801f008e3af2004c001000a48e400f800901ea3aaa046c005011a0fe4000408d800a121c04d805906d6023404ec4cf00ad023600083fd000a023417580f50136007c71780e329ee177442487c5264604d4716409b811a001417580f5015e008400094f710921f14991831f1c910236002808d01a603d472a8021048639ca046c001003e5244719407b800a315c745407998ae39e2039c0470042173c02bc32b0001007e00080052472007a020c00107fa001407a8f4c803f007ca7e804100ae002400f80a700020ff4a7b88490f8a4c8c09a8e4e80af015c039800900f1015e00f82fb0012007c02084bf000a119c02c847d0b26065ca7b837500ad01e600f804705f63dba039c0d1003d01be18f8f0480af213c423888f107a015691d80ba8097181c15d403b842e027200fc01f000200ec028807907fa00140338f4119be002479b8231057a05a43d087990fee3fecaa582f705ea4d6c80b83e700960134b3b403b80f2000402384bf07fa3d5c31a8f590b2213744238ffb107a00ec531811a803f010403c80af000a11f400484bf00020ff472f8e55057a01547304009a922000600280010012335c00f82eb01ea0084037808f27ca015c77085dd000a000402b80470711015e02b8005003e0bac07a800900de023c9f280b900ae001403d93df00e501ee02b800900de00bc000801f004251a423c8fd280e7007c000807280df0004002800919ae01bc0208e3a80e70bec7c9406f80de0014a2c8057003e000400282fb09d101be00080410931015e002801f05d603d40008009015e335c75a847f097e4f7c7b482bd00aa3daa00fc0571622007a02bc0050002015ca2c8e7680af007c002800919ae000402b800522a606f40028009000231bc639849900b24d4474a81111c9a0004002827508fa31d40048cd70cea026a02bd1531c75015602b8004803f015400f806f000200140048cd7046a09d475a8d0508d219d404d8f6b02360c6c0db406f800a467400f4055803e001402a803301b246740028a29015d0156000801f000a467472e401f8002001407a8f4a80130004023800500123a0400f82eb01ea2c447aa401f808e00040048e81000a019c18b80a700423ee402c80551eaa11f42c981971efe007c97940558002011c002919d1f39002602380010012001417580f51eaa00847dc85c91db20bec30840098002011c00280331f3a03645148054800312ec004800100de01ea000c00900f600040028cd700e6023c057808d27ca1774755408d800a002403d8001015e335c03980a11d55000602380050156000203dc0a50012023403d40a5808e002403d8073014a001417580f5015e) (q (ReplayFast.packedGroup 6 0x3d2067c0f501de05ea062c21d047600fc11e409f81a607dc01f817a810308f40ae811e80ff034c0bd815d0249019611b815d086d00ae04083fd00ca053c015800100fe07dc33693390475021e336814880cb0004280802b0b360194040848129c6006c2e385b907d2023c0b18899028101960328001030a00aa032c02b00ca0204000820f01ea087caa187a70f8a08fc04d80eb028621c2032c00100ca0bfc015808100ca12042cd8501117e538c00d820f023e171c2dc84a8810300acac7800080ef1c8c90d402b810200ac03b8103014e19b424a811a810300ac03b8081015a13240ba90ab28361e647fc8258810300ac03b8197099200040ba93472836013c300812480ef4204000402b80024ce4840821d043e00a43d2846922e202e200ec3fd038d003605583eb046900061fe801d038e000400e802b001a028433681570052019c053807703be0384a6b809f0f3206343594077801a0284336815700c706441f9400d801a033c0dc400d886a0034aa187592bb2055a006c0290086022c3d3942f02ae03ac9bc800d195500ae000801d036656943d3879b0f8a4c8c0ab802b051642ac050402b83be01dc0db401d803a029c0008067010208ec336814f018a4bbc03184c91b1a090c0158087013e0fac0c6939d283607cc07e82a6818b363411a821907d5024ea17814e8103007461881f280c73634015806703d256943d287a707d611b43cd87c521564c8c11d814f018a08640f2401d80020074031808f00ce0bac97780810056535c3ce87930f323fec144804301161324336841f250a06340d0819f05660ad4049809f026a13342f39351003218a204fc59b02fa15543fc917d0346416400b80f314964d4428a4093805610cc0bb8833051211b48ac8fb5286e0e0c934824b21b50206000801d0056018ca6b87991ff60a2420f928505660202031c1c1011e019c036809301564bbc0ec811d0cda166c26685e726a211ec097942d002e018c0be917d034e0514214820a8127010c3369347023610dc10c816a80db029c98f846d046a07640b580df0cda02cc097401d8002007403680d7012500363118397001a083404f40d7818a033c0c394b70241031617580a700ce0394062885309665032062c43700ee043a049c2eb00ce029c04d92ef023e08fc264935104120064030806300ee08742cd8087041e03ac652816d085206ec10340878b364d44031801708f6179c015817d22fa06340d391e7028a1c243d3820b0a8a20ac1c684f3264e187203bc131032e569497b94c880db01b4236802b0f4a01dc0c380c50126166c04340c588da131401580eb2a86066c16287a70fca4e72049c4b30521021e23684c5005610cc021808b275a021c279872b088620bc414883111063fec41981770f2e405435593fb28620ad4176850b0c9a07f43274077986202ea036c46d005610cc02180b90f4a0874012820f01d64de465586230399009605c809b0165007600e8001004a0274067811c804b00948c9828b1fea016621b8135009b03ac0b78ca4804b3fd408f401d800211b4015801d096607c43d2816b030e43f406f401d813a4f5405c4001803a075400e81f7004a0074000804d005e535c3cc8ffb051204941a081c326ce226408182b3031a01dc09b404d804a0074000812501ee013c9a3825d0205009600e821f003a009408184b3030e096a012c01d004a0004092804f014e06f407292d90f4e1f1412c81810966303c0614025803a0004012919302050096092819701ae12cc3e2827b04b10076000801d0372013c01280f5036651649a380a0804b06e4012804d143a0282026d19d036500960ca819101b200cc34b8275004a0374822401d80da000400e80f5009a03d402c8005086e331c144879903863fec1599367010318ec05685550125016685581750f3e1f5450e811d00b2043a026c1ef143a07a200ec06d0002013400e8d6f06350076053823508d2467421b804f098a09d434b82eb032600bc97592df0f3206340568ffb200a0acc0c1855517d240cc0b38017003a0de48e883a1266101360538235143a078441c90ab0f3e1f543cc8ffb021e08b411c8175014e444ca999347032e165402681d303a210441bd905680db00040369459023e03d4040409383060e8c54f4081843a029c24a8493041d009617581930d2e09d424390450126113c16b8025064501b60009153233a029c08f821d009e4b643d3821d0f8a4c8c135820e80b3065cb17400180024f7c061400180024f5402c81f701ee0a2444c82aa80b3023c26680a701ea01641be8081032a11f4062825300da4bca040c08101ea029c02c808f08fa4bcc12980c5099a0df46c6806c810300d404780a701ea038c02c847d0102091c06292f304a613341be8229198e0a243d087f705ea33640364229818a03d40538059011e11f49798253099a0df4114806d80da4cc2000c0011862087a155c755026d0006266805906fa114c0008035018a144c1f7806d8c760b8403690c880ff01fc07a42a9805a03aca08921d0ef90a9e31d92bb06365752151c23102d50a7e2aa815e852708f40a687d3031d0a4687e8148851f30c4076428b83020e5206ec29f01b909ee0c082a884ef4f54076422ba7aa030a07cc16b044608ac0f481b301f205a2138c7d3025d09b610f802f01dd09ae1e482fc84d3) (ReplayFast.packedGroup 6 0xa63a584c70b2a1622012c00100f200a425b80248053000403c803504ce07ec03982872a36084c88186d72b86463c014836d0592441412283ad0be64212014c00122a6011c03c8213006a01cc36b81fb2b86463c0118c792a36099c08b80f101061744234803c804b000403c8029004a454c44e8046805300043128028807b08d40d640258002454c0238175004900ae146825500d20db2014d3d501190096000919d00f5003e0a6815d02690026014808a800f075485381568003001ca2c8009000210cc0038025099200ac026800f02f6040c312963704c9003e00380250056003c11b95a50f4e1f14991803c801f010c0008433000e009400780090c4a4de403a400f8012189400080310866009400384c90f4a02a4b1b8469054a21840078055285e04e202ad5a50f56218c3d6888f032e132400485950e96021c02a82b309120162026c0070966009405380e5281a001c01c80c3000e00e401580af0086001c01c8009000210cc312937901260522000c0a3004a001c99c80010366077c02681b68147001c051933922a60752051c029000e009405187a52b4a11a43d388bf0f8a4c8c0e440a3a67206ca012c007014602c48c980248163001c05180b10086024c004802b086603640ed940f025d03668c980068163461c8c980f68147024c00384b3030e028c99c80b101b230c40a440d98012001c2a68335051d02c617580f504b5028e0158007186202ba049d42f000d009699c81de800f024c05180070049028e003859b013608fc051830d0141028e003820f01ae087c02180090056468411e4093801200ac003823d0c4a132410e8093041e4c8c3e487ab2b4a087c84080a1086658da049c00701260274053826a8127001c10e802b047a0134104408595b22b842bb8ad680db129c31886330ca2350a027c635053d01367d082bd016100ce00680848013001c019823b0056001c11e9491013a0af4265809b047e01342cd80f5043e010c0048ffc809b00ac003823d292201b402787ab10c6083c10e8d03041100ce01984b50056029ca48818b053a18d496180a3215a004c072827f27fe0ba41b4859b115a12d477f40338532024c2598d8d048603aca9d8013006607dc02681e90b3632ac1cb853d0c7a0a0a026c04d03ed033e2cd853c8167038c07a80e081631eac43187ad111e132c3a58595032e48ec8d140ad8d761aa42de8bfe815300c423687a4811704c4082406186ae0d8c03083b8809f001c027809c810f18948d1406da92200ac05381f4809f0af4901935b256204dc07a80ac807b50bc0a6403b84d246740ea400d8b2a05fa003c0070076003405382eb007a00ac04380f900da1e647fd81f5009d021e003803b21561e647fd8fa080db05a40d9404f8076001c9ad800d015900ee015800d046e065c015800d046e42ac3cf87d502ea001cb178178800f00ac003800d046e00f40ed808f014e09ac1494007801a001c0b5800d007a06cc21980a7292209ac0f4811b0c4a490a003c03b000e013ca488270809f42ac3cc8ffb000e0904159937c8077001c01e81df007a05d4265800d014e065c01d87a701620acc8558799216a09040ab403b8f8a4c8c1358156800f00f400381df007a42ac3cc8ffb02ea42d49be81e702ad001e01d90ab0f3a4d1c027806d000e1ed40ba800d005a023c05380870b5e022c11a93e504da04742ee80de811711040f08105021220ec099956c810f00ec8559347009e1e744168301005a111c27a84cb0f323feca99883d03c220e481f850f010e4df405495d0810f00ec855879d105a0c049a3804f03c220ec42f87a1110601b4219802d088e13dc3128799010e1cc43244087811604a2036d0ab0f323fec0f2937d05661f4c17e814e807701b404387991ff6003401d95a502d500ee02180870f323fec015800d202e00ea043c06d001a437c85582a280db029c00681cb07fd01a616595c0807b42049ee80c3001a4f740219347017500eead28236801b02cc26580cf001a03743cc8ffb23ce06348ec82b3090202d401d803d0b960dda01dc087019d003607780b30056033c0218067005a023c053800d01c21a6c26c803b110a19b43a5812f1532575c3b0403b80561a6c26c859f03c9003606d80ef0156090c00687a70f3606ac975400d81b602ac07780cf001a19b40a7817d0aaa068c0f680b30e96090c0de82eb0f82029c11a84cb005647648f382b3031a06ac06c87f90eb60ea47f1803b15fe4e7c0348ab2801b01b405380cf00ce003405984cb03ca0fac15e909e80db029c0678067001a02cc021802d110a01b408e40db81de02cc26580cf00ce023c05380db0322077c1f9831b02ae095ca0d40ef81de033c33680b32bbe0c6c97587991ff6480ca48812e81df033c2cd866d2816055a059c02b040600b40778091016602ba077c02b0f323fec067866d250a1d640a682b3031a02d206ec02d0b3a0242000c001031d036635386b50756165a05ac3a32be602d2067c0cf01b2035c0d881d4819f03740de802d0cd2033c17587c101b246740ea824f09c50376016802b019e46740bd40d981ae036405581f72922036606e80d90c6a03bc95d831a81df036406e9039087e0004053835505d20da414b8ee301ae4bac3cc859b0576499485a817d026d037621f8001005a033a059c0b30635036606180d7a33a))) (q (q (ReplayFast.packedGroup 6 0xb34045803301aa32ec9e8803301aa04dc0928095044e05ea04ac4c1086a153400b821f011200cc06a8625108a1f2c0c4842b012a06342cd8206812b153400b920f043d024e004859b0205024628081d4811b093c00482510962040c15d85b7019d005e00b80f723ae00ca045c0090205005e01982eb011607546c080170205022e03c82eb008900ce0128032810f2a143b28a9880ff0474097843527c501ee02f907b293e4624b34407980f20ac4a3d8013027501e603582b128f6241c0098079094202f413f4079856251ec008806b2b6612d41f691d70e8a062c6188907115a01e414f95bb28164e841d086310e8a01fc1ef86eb00f60d0a03fc2c700f70d645a64079865609340ec824f040202dc102406f89e6429a035c06b009a12cca6c800280d756740264015a672000e0018050801b16543a584ee801306f40048025001a032c62b8cd7186e001a006c009037a01ac0048025001a0c7c66b400d80de00240de9081000e00f40068009004a06f4840801480df00240de802507fa335c035d081000d01a655f85550746432c8948a9f017e0a7a00ac01509e6001c66b82c3247d018e91f80068013005c019800923ae08ac04f4017801207dc01981bd01ee011400384ab002e087c073828902161054280817523c21e843cc879f0fee3fe43ea962f2ae60be412c818d0566091c2aa81832b8a587c1de8a36802f00240de8033008a005a004c0c307fa0024779958d057500e688e8110802f4ce4003400987fa093c01981bd00ea01fa001c007009a000c61884f3005a05d497587991ff2002401181f9002d0026016800900aa05d497587991ff21e844478017004247d4043401780ae03ac26a400982ea4bac3cc8ff9004a00cc98f8035099a4c8c1e68056800701340128033000600248538056801300e4012964f26ae0a840724003809a00940198131006200b40ba92eb247e1e742d587930f6a00248758002800f03b403180a1052a06cc03180a101da01642598039002e13ccb278fa9000d018e03781b300d2023c031818f01da005c279806b0512071ca80800680df01a40ea8027036605d490a879d002e13cc3da80092b36055c0748a6080d701640ef803f09fa071a034c0ed247206cc0ba805901a6077c031818f038e1894144889d0b560854076406381da59ac02c4017802e0284034806303bd01a60d980170142072400a81d500d20452031d1d700b1010e05080178086005c0ab854d0636071c03181df00d606cc2cd801503aa47943d088830f320a240448059297e1caca0a864d031e123c17195a9037201241544017802e01bc0ba81b280df0164b5780ec802f018c0ef801503aa010c0e391e50f42220c02c806b03660694a58817d0b36005c2b48a730e5650540c7404380b201bc0d980431556055a021c54d008600540ea802701221e647fc9565181a03b2021c191032a05b4021406f80c6077c035817103f2055a031c08f0322016403780630366057401f81b9038e01d6267826280c701bc03a81c70c4a016406a806302ae00540ea8027098e15340c4831b01120244463929a80eb0e2c02c406380de018c0e38c8b00b1018e0478059007e018c0d940738c7646b2037c277031d01ae035828901da0f940e3406b80d6071c00a81d5242a1e843fb80ed00d248d417b406b802a075490a879d0f2606f404782eb01ce009c02c813100de4f440dc804900d601d4178807280eb01649e881b9011e1e7c3ea8799011206f40e781d7031a424c0c78575242501be00a81d5242a1e843fb82b300dd01ce00a81d5242a1e843fb806faae606da034c415036d0006000822e80bb00040fd4059800206b202bc00102a50156000808c80a3000403d404d800201e2023c00100e50106000806e806b000402e40338002015a016c001008d008e000804080430004010401f8002007a00ad4592102009400a83fd19ae028406980f5036605d4840802501a600541fe8cd703be516405081c7051202543cf87d5004a59bc0c680d307fa335c0ef80f5036658bc0db4015802a05b40199081004a00d40c1802d19ae4bac3cc8ff9009a060c0129011264609340118148809b009406980f525d61e647fc8cd700a210cc0448223046e08c408d82bb01d616ac2a68161261e04a466a94110c56067427a84f723dd00b60128195032200b4026879929ae071c01180ec809b060c0ab802501a603d4b1a81b2806b516484080a1001b009466b823d01a603d410e831f041e131c006820880470a6c694863500a600d410986d718f2008caab80ad044203c40894015804a516484080150142335c04d823f008712c43a282bb063a08941894015a1020094021804d0322055c00a80ec809b009466b80430e8a07e418e824d0655010ea2c802501a603d40a5803d0086335c25887450ada0c745408547009a52843cc8ff90e8a47cc1cb913f05360c0c15d404d804a034c07a82010655010e84080eb005a009406980f5033206ca019c02501a642040ef8cd703b6001426381f9006604ba01ec03d0636087201ec31b02de083a012c001004a516402340258002009484081ac804b000403c8001004a007c01e8041051251943d08883011e02cc24381fb00e600d41379065028e04fcacc92dd0246023201ec001004a03d403d83c3063e011c98a8152804b000401294910081) (ReplayFast.packedGroup 6 0x11b41fe8203040a1d2c03c806b0df21bdc37e864107b6292c017806903c6077418d8ab2804f0294001c15b096201bc00180270e8a15aa013c07900d61404018804d001200ec279816d00d9000e779807d007e12c4037850109e601e40358003050e1d14581856b0b5605b40c48062800712c403785010e8a15ac0018189000d000e779807900d601f401f84b102be00ac03784f30e8a15ac0b68005242a1e7c3ea879d105a1e84420802707fa0e4c9058469024e043c0018189086d01be25887450ac901b61618cd480d70f9405c406994fe18142fe860f151a2a4c54e86c70bae0d249b9402f87fa12c4aee802f20d2292a033c4b10942129c07f8075063501961a8835b00a5018602280068083019c039402980ce010200bc029002d0176241801680b304fc00b4057890e005a028c147002d013606b8016806f00dc00b4049830601a201fc49b00d900060158000807701ec00240338066497a01ac02f016900c601d8006805b015c8044029807e020a002c02900ce00240024029806a011403c802d0062005c037802901260134024938700ba166c0288097050e0164414833f2415016602c854d009a03ac01a804500f200b418d808900623fe4806807f02b2188c8874051806a0114014809300621e7441682c3088900a6037805901d600d40228079005a0c6c0148077031a1034975402980de00d40228079005a0c6c9758035008a01e4016806f00b2029c2cd854d005200ac075831b09620ff403580650866064c3cc8ff918aa0554311818d02be154c2a8805100ae02540308081077204342f28709169a1172053c54d006a011403c802d114a0172037c035008a1554037802b043501be00b8035008a01e40168093009a4e1caef805c806b01bc9ee803480f708c410e400f808a071a001c00f0005000603d8000807300e4000406980d20002051c3d1000101fe007807e800b003c002409fa112000204ec00f09b1025609e80008127003c0834091801e2aea047c00f2b190236879800081172c0400040458002003c022408197e2000203bd1d3000101d61a2800080e7003c07340718182000202dc05b000101be00781de80d7003c0ed4065801e076202fc00f0d350176007816a80b3003c097405785b6000202ac2e30001014e007842e80a30b7c000404d801e0472020c00f04f100fe0298000806b003c06f4033819a0002017c1a5000100b6007809c8057133c000402980be0002012d149000100861c280210ede1da43ba8bb0804300843b6877317c100865d68765175d003e0108001001e0e2c000800f08560354175819304860b348fd826104e642a406380c10942016c01540218002003c01080ab004a03b40c881c4804b0d2c007c001005e003c1758193059a009403284cf00be2fc421285eb00820ee42008b330175009600793d50175003e0008025005e003c0a683fd029e0084ad48135005a001c34b82d909a209341758193042201cc00984ab000201dc1db40258002034c00b802102e2009c992400f80020084047802f007e003c01280330052053a019c5c3156d00a60008021011e00fc01481ec804b0004010808f007e00bc0038025029e52843cc883d006607b2012c0010cd2009403a800e8067131c3a585952cf9003e0008669001e0574014810e8047448400040218002475c0008035004200cc06240218d2e008c010400f800200bc0074021804200ce000809b038a02e2010c001004200cc16c84d1043a047c260802f041e0bac0c980d3002e28b410880730baa006400982170192054402081b52aee046402694db0d5611a4003806f05cd0136017821d041e58fc41a4021800200d401080d52b520312023c0010a6a06fa020c357262500d6000838b00f208241fe8079043a00bc1078029047900ce0408000805f17dc0004025804a0002016c00101a64ed400b4025807205741014023a3ae0002010c88d0001007e1db8000802b0a24286400b811210cc0948833098e00bc024846d27ea536c90592690a16175c27b88b2800706f42ca84150e96075c3bd812b0dfe150c2a284e50a2a0d8c55d876117490006012801500aa01ac00580e100421d2c0008003005a166c00f818928160c6c523401fa8fa54b40c4820680175244000c0030066005402a806b005a009c01186250016016421980ab003e535c14490c10f321cac62a805702fa01c4020801500aa01ac01680230112002c02c84330066009c00180ab003e535c3cc8129098e1894403854905121e8444192dd0b5a000486086cd10ca21dc0268c5500ae1fdc045879d105a223c023805d09e6482c01a85df0a064cdc159965b0426097c5a6400b800612ac023805d0ab5000e001801f001609ac02b400b8296002a001c00300460c7c005c06b00a200cc016802729be015a001c01500aa01ac0288033005a009c31294d70f32002c02b804d025a01349ee8002802b0234016809109660052048c08d005a061c25990fd009902361fe80230c7601349ea801f05121d5489f8057072e4c1a045c2b704920bd200bc0090206166c019809302f6022c046804503aa12ac00b821f01ee07dc1448009020602449d783d1026d024e045808d006601140ea84ab002e087c07b81f70512002408180910c4a024c9d7813702e606a483b40918116023401980450121022e04681f70066)) (q (ReplayFast.packedGroup 5 0x1400184b30956011402f804301420184007818f0ac20a24312809f02ae0c6c494816080070004005859b00c24ce400480010016166c0308501000e017c0018041148200f42aa856d000a29843a1801101e6114402485ab0486080c00a809a80130034000800b0b36018428080070012017c001855f0316010454c8a97079e1d9c37b853314de112c1e383910122019400983b1004a09f2006c0010016166c0308501000e000c39085a3080651f48349571063a0a04142801900e20264020400b800e000400586f903d61d843ad850106b61ad406780608017002c00e801f0036003400b401f811a0004003800900be0114001850109f6063c0dc874b17b22f0422a8bcb0a2a17b428d805b06ae0d9c30b861f035e00a200ec001000e002402f8045090201840c7801b0e961464296852f17a22f2c042832f17ba15e43b78b5b17be07741e28b4901f62e4a00bc0170002001c02f90ff003a154400f401b8002011403080330085005e000804503221404240801a8017002c2a884fb001a159a005c6fb0baa00140038009000600040068017008a002c00e801f001e063c312874b098e19c4444879b23ca00cc050401f8a0246d4194838e803b00240008007008a0cc411981950e9614045e38b9302022d22005c0070012000403085010cf646d4194800b0002018428086fb071d005e003800100bd003600080070012017c001818b031201040438a99150a2a5c3b683cb14dd002e119800d19f1001e0058001008a001c255808b00460c8400f400b801612cc019400b80020114005801d000a02841448055014600d40ab400b8116153a004c00100120014005801702ca08240f6958f0512027409c80a300bd005e99c800b800201140db4009801206f400384ab0a024e4c068400980020112001c001008a00c425580370a020174225400180f201ac001859b0002015c0058009002e011c01340098c6a00240098b6b00420012013c0030b3600040048ef30016080402b807d00b2014429b8025004e18d41fe802d0502443432a8b36804f000c2cd80010012001403c806b004308c41cb93070746046a005c04b1de50006001859b2b16001c002807900d60ff402080010042088c21b823102d208dc8ac87990f3a09243c9882d00150006001859b096200ac23d804f00010086001807900d6166cac580070b1e001409890ab02ea4c7c3cf810f0faa4942001c0030042013400482008043000c37c86f706ca0d6403c802100a601041ed82048043000c01386f90dee081401780390e8a008201ccef307fa023c37c86fd00f201ac0ff874500ce0882017c0031de6009c93080390322) (ReplayFast.packedGroup 0 0x1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45817 : (runProg 6 (evenMask 217) (s45817,get4 s45817 0) p45817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h46 h47 h56 h74 h85 h94 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s45817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z824,Z4668,Z824,Z824⟩,⟨(R u91 Z1591 91),Z5969,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2682 116),(R (R Z6805 u18 18) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z190,Z3813,Z190,Z190⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4876 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6100 u128 128),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2840,Z6998,Z2840,Z2840⟩⟩,⟨⟨(R u10 Z478 10),Z4088,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1232,Z5091,Z1232,Z1232⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6338,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R Z3074 u52 52),(R Z7308 u18 18),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u110 Z706 110),Z4388,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1403 27),Z5592,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2398 47),Z6590,(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨Z3321,(R Z7529 u18 18),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4724,Z925,Z925⟩,⟨(R u94 Z1634 94),(R Z5997 u104 104),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2699 116),(R Z6860 u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3859,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1133,Z4906,Z1133,Z1133⟩,⟨(R u101 Z1896 101),Z6158,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2920 57),Z7058,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4160,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1251,Z5131,Z1251,Z1251⟩,⟨(R u108 Z2255 108),(R Z6365 u18 18),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3142 121),Z7360,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u47 Z744 47),Z4468,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u94 Z1476 94),Z5735,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2497 57),Z6702,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3378,(R Z7651 u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨(R u91 Z971 91),(R (R Z4764 u8 8) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1726,Z6038,Z1726,Z1726⟩,⟨Z2753,Z6917,Z2753,Z2753⟩⟩,⟨⟨(R Z347 u69 69),Z3891,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1168,Z4956,Z1168,Z1168⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6254,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u121 Z2945 121),(R (R Z7087 u18 18) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z608,Z4244,Z608,Z608⟩,⟨(R u94 Z1351 94),Z5181,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2273 108),Z6460,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u94 Z3202 94),(R Z7409 u18 18),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z780,(R Z4540 u56 56),Z780,Z780⟩,⟨(R u94 Z1537 94),(R Z5785 u56 56),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u116 Z2578 116),Z6733,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3439,(R Z7746 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3752,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1022 116),(R Z4824 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1813,Z6066,Z1813,Z1813⟩,⟨Z2802,(R Z6945 u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z402 u104 104),(R Z4020 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1189 85),(R Z5053 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2067 57),(R Z6296 u18 18),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2977 121),Z7142,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z656,Z4308,Z656,Z656⟩,⟨(R u91 Z1387 91),Z5381,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u110 Z2373 110),(R Z6538 u104 104),(R u110 Z2373 110),(R u110 Z2373 110)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7460 u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z808,Z4604,Z808,Z808⟩,⟨Z1553,Z5872,Z1553,Z1553⟩,⟨(R Z2619 u52 52),Z6777,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z828,Z4684,Z828,Z828⟩,⟨(R u91 Z1598 91),(R Z5974 u18 18),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2687 116),Z6826,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3820,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1111,(R Z4887 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1879 37),Z6112,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2854,Z7006,Z2854,Z2854⟩⟩,⟨⟨(R u10 Z484 10),(R Z4107 u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1237,Z5102,Z1237,Z1237⟩,⟨Z2170,Z6342,Z2170,Z2170⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7317 u18 18),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R Z4408 u56 56),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨(R u91 Z1423 91),Z5616,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2406 47),(R Z6598 u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3339,(R Z7537 u18 18),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3632,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z931,(R Z4734 u8 8),Z931,Z931⟩,⟨(R u94 Z1644 94),Z6017,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u37 Z2708 37),(R Z6882 u128 128),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z317,Z3864,Z317,Z317⟩,⟨Z1137,Z4914,Z1137,Z1137⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6166 u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2932 121),Z7066,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,(R Z4175 u56 56),Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5136,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2261 108),(R (R Z6370 u18 18) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3155,Z7368,Z3155,Z3155⟩⟩,⟨⟨Z755,Z4488,Z755,Z755⟩,⟨(R u85 Z1487 85),(R Z5748 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2537,Z6713,Z2537,Z2537⟩,⟨Z3385,(R Z7659 u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z995,(R Z4774 u8 8),Z995,Z995⟩,⟨Z1759,Z6043,Z1759,Z1759⟩,⟨(R (R Z2774 u38 38) u56 56),Z6923,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z352 u69 69),(R Z3980 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1175 85),Z4994,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6260,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 Z2949 57),Z7108,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4260,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1364 27),(R Z5189 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R Z6464 u104 104),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨Z3213,(R Z7426 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z789,Z4556,Z789,Z789⟩,⟨(R u94 Z1541 94),Z5829,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2582 116),Z6739,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3446,(R Z7768 u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨(R u116 Z1028 116),(R Z4842 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,(R Z6070 u104 104),Z1818,Z1818⟩,⟨Z2806,(R (R Z6951 u18 18) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z406,(R (R Z4035 u8 8) u56 56),Z406,Z406⟩,⟨Z1199,Z5065,Z1199,Z1199⟩,⟨(R u121 Z2100 121),Z6304,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2981 121),(R Z7150 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4332,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1391 91),(R Z5469 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 Z2378 110),Z6558,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3270,Z7486,Z3270,Z3270⟩⟩,⟨⟨Z812,Z4620,Z812,Z812⟩,⟨(R u27 Z1560 27),Z5918,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2627 116),Z6783,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z859 65),Z4700,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1616,Z5984,Z1616,Z1616⟩,⟨(R u116 Z2691 116),(R Z6840 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3825,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1125 85),(R Z4895 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1885 37),Z6124,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2858,(R Z7014 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z520 27),Z4120,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1243,(R Z5111 u56 56),Z1243,Z1243⟩,⟨(R u108 Z2198 108),(R Z6347 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3112 57),Z7334,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u47 Z728 47),Z4428,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1427 91),(R Z5648 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u47 Z2443 47),(R Z6621 u104 104),(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3352,(R (R (R Z7545 u18 18) u104 104) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3641,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z935,(R (R Z4747 u8 8) u56 56),Z935,Z935⟩,⟨Z1659,Z6021,Z1659,Z1659⟩,⟨(R u101 Z2732 101),(R Z6887 u18 18),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3874,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u94 Z1141 94),Z4919,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6235,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u121 Z2937 121),Z7073,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z576 10),Z4188,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5156,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2265 108),(R Z6393 u18 18),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3181 u30 30) u46 46),(R (R Z7376 u104 104) u128 128),(R (R Z3181 u30 30) u46 46),(R (R Z3181 u30 30) u46 46)⟩⟩,⟨⟨Z771,Z4508,Z771,Z771⟩,⟨(R u94 Z1529 94),Z5752,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2562 u52 52),Z6719,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3412,Z7685,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z113,Z3696,Z113,Z113⟩,⟨(R (R Z1012 u18 18) u52 52),(R Z4783 u8 8),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1763,(R Z6047 u18 18),Z1763,Z1763⟩,⟨Z2781,(R Z6931 u128 128),Z2781,Z2781⟩⟩,⟨⟨Z384,(R Z3992 u8 8),Z384,Z384⟩,⟨Z1180,(R Z5017 u56 56),Z1180,Z1180⟩,⟨(R u101 Z2000 101),Z6282,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2953 57),Z7116,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z622,Z4276,Z622,Z622⟩,⟨(R u91 Z1378 91),Z5235,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6485,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨(R u47 Z3225 47),Z7444,(R u47 Z3225 47),(R u47 Z3225 47)⟩⟩,⟨⟨(R Z799 u8 8),Z4572,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1545 94),(R Z5849 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2587,(R Z6747 u128 128),Z2587,Z2587⟩,⟨Z3469,Z7794,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3780,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1032,(R Z4856 u8 8),Z1032,Z1032⟩,⟨Z1831,Z6090,Z1831,Z1831⟩,⟨(R Z2827 u56 56),Z6972,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4048 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1206,Z5072,Z1206,Z1206⟩,⟨Z2112,Z6312,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7172 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z673,Z4352,Z673,Z673⟩,⟨(R u27 Z1395 27),(R Z5504 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2383 47),Z6562,(R u47 Z2383 47),(R u47 Z2383 47)⟩,⟨Z3277,(R Z7503 u18 18),Z3277,Z3277⟩⟩,⟨⟨Z816,Z4640,Z816,Z816⟩,⟨(R u27 Z1570 27),Z5955,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2646,Z6791,Z2646,Z2646⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4716 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1628 u30 30),Z5993,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u116 Z2695 116),(R Z6848 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z287,Z3839,Z287,Z287⟩,⟨(R u94 (R u85 Z1129 85) 94),(R (R Z4900 u8 8) u56 56),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1891 101),(R Z6137 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u116 Z2898 116),(R Z7036 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u91 Z544 91),Z4140,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1247,Z5121,Z1247,Z1247⟩,⟨(R u108 Z2251 108),(R Z6361 u18 18),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3132 121),(R Z7342 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u47 Z734 47),Z4448,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R (R Z1468 u21 21) u30 30),Z5696,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R (R Z2461 u44 44) u46 46),(R (R Z6626 u104 104) u128 128),(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,⟨Z3372,Z7643,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z945 27),(R Z4754 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6029,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),(R Z6893 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨Z1156,Z4930,Z1156,Z1156⟩,⟨(R u37 Z1959 37),Z6245,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2941 121),(R Z7081 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4224,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1307,Z5173,Z1307,Z1307⟩,⟨(R u108 Z2269 108),(R (R Z6400 u18 18) u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u110 Z3192 110),(R Z7401 u18 18),(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R Z775 u111 111),Z4524,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u94 Z1533 94),Z5773,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2570 116),Z6728,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3433,Z7738,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,(R Z4803 u8 8),Z1016,Z1016⟩,⟨Z1787,Z6055,Z1787,Z1787⟩,⟨Z2795,Z6937,Z2795,Z2795⟩⟩,⟨⟨Z391,(R Z4008 u8 8),Z391,Z391⟩,⟨Z1184,(R Z5038 u56 56),Z1184,Z1184⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6290 u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),Z7134,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z643,Z4292,Z643,Z643⟩,⟨(R u91 Z1382 91),Z5276,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R Z6492 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3233,(R Z7452 u128 128),Z3233,Z3233⟩⟩,⟨⟨Z804,Z4588,Z804,Z804⟩,⟨(R u94 Z1549 94),(R Z5865 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2613,Z6769,Z2613,Z2613⟩,⟨Z3477,(R (R Z7816 u104 104) u128 128),Z3477,Z3477⟩⟩⟩,⟨⟨⟨Z185,Z3789,Z185,Z185⟩,⟨Z1036,(R (R Z4864 u8 8) u56 56),Z1036,Z1036⟩,⟨Z1848,Z6094,Z1848,Z1848⟩,⟨Z2832,Z6980,Z2832,Z2832⟩⟩,⟨⟨(R u10 Z466 10),Z4068,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5076,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2138 u44 44) u46 46),(R Z6318 u104 104),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7298,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z699,Z4368,Z699,Z699⟩,⟨(R u27 Z1399 27),(R Z5568 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2389 47),(R Z6569 u104 104),(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨(R Z3288 u56 56),(R (R Z7511 u18 18) u128 128),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z820,Z4656,Z820,Z820⟩,⟨(R u91 Z1584 91),Z5959,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2677 116),(R Z6797 u18 18),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z825,Z4672,Z825,Z825⟩,⟨(R u91 Z1592 91),Z5970,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2684 116),Z6819,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z191,Z3816,Z191,Z191⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4882 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z1859 108),Z6106,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2841,Z6999,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z480 10),Z4096,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1234,Z5092,Z1234,Z1234⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6339,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7310 u18 18),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z4396,(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R u27 Z1404 27),Z5593,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2401 47),Z6592,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3322,(R (R Z7530 u18 18) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z4728,Z926,Z926⟩,⟨(R u94 Z1635 94),(R Z5998 u104 104),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2700,(R Z6861 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z297 u69 69),Z3860,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1134,Z4907,Z1134,Z1134⟩,⟨(R u101 Z1898 101),Z6160,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2929 57),Z7059,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4164,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1252,Z5133,Z1252,Z1252⟩,⟨(R u108 Z2256 108),(R Z6366 u18 18),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),(R Z7361 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z751,Z4472,Z751,Z751⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5736,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u57 Z2503 57),Z6704,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3380,(R Z7652 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),(R Z4765 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1734 u38 38),Z6040,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2758,(R Z6918 u18 18),Z2758,Z2758⟩⟩,⟨⟨(R Z348 u69 69),(R Z3894 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1169 u21 21),(R Z4962 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1970 37),Z6256,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2946,(R Z7092 u18 18),Z2946,Z2946⟩⟩,⟨⟨(R u108 Z609 108),Z4248,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1357 u74 74),Z5184,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2274 108),(R Z6461 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u110 (R u94 Z3203 94) 110),(R (R Z7410 u18 18) u128 128),(R u110 (R u94 Z3203 94) 110),(R u110 (R u94 Z3203 94) 110)⟩⟩,⟨⟨Z783,Z4544,Z783,Z783⟩,⟨(R u94 Z1538 94),Z5787,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2579 116),(R Z6734 u18 18),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3441,(R (R Z7747 u104 104) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3754,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1025 116),(R Z4828 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1814,Z6067,Z1814,Z1814⟩,⟨Z2803,(R Z6947 u18 18),Z2803,Z2803⟩⟩,⟨⟨(R Z403 u104 104),(R Z4024 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1190 85),Z5054,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u57 Z2070 57),Z6301,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2978 121),Z7143,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4312,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1388 91),(R Z5399 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u110 Z2374 110),(R Z6539 u104 104),(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨Z3265,(R Z7465 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z809,(R Z4608 u56 56),Z809,Z809⟩,⟨(R u27 Z1554 27),Z5890,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2621 116),(R Z6778 u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z829,Z4688,Z829,Z829⟩,⟨Z1606,(R Z5976 u18 18),Z1606,Z1606⟩,⟨(R u116 Z2688 116),Z6827,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3822,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1122 85),(R Z4888 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1880 37),(R Z6113 u18 18),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2855,Z7007,Z2855,Z2855⟩⟩,⟨⟨(R u10 Z485 10),(R Z4108 u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1238,Z5105,Z1238,Z1238⟩,⟨(R u47 Z2181 47),Z6343,(R u47 Z2181 47),(R u47 Z2181 47)⟩,⟨Z3105,(R Z7318 u18 18),Z3105,Z3105⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),Z4412,(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨(R u91 Z1424 91),Z5636,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u47 Z2407 47),(R Z6600 u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3340,(R (R Z7538 u18 18) u128 128),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z4737 u8 8),Z932,Z932⟩,⟨(R u94 Z1646 94),Z6018,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u37 Z2712 37),(R Z6883 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3866,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u94 Z1138 94),Z4916,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z6168 u128 128),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u121 Z2934 121),(R Z7068 u18 18),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,(R Z4176 u56 56),Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5144 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2262 108),(R (R Z6371 u18 18) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3158,(R Z7369 u128 128),Z3158,Z3158⟩⟩,⟨⟨Z758,Z4492,Z758,Z758⟩,⟨(R u85 Z1493 85),(R Z5749 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2541,Z6715,Z2541,Z2541⟩,⟨Z3386,(R Z7664 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1006,(R Z4776 u8 8),Z1006,Z1006⟩,⟨Z1760,Z6044,Z1760,Z1760⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6924 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z380,(R Z3983 u8 8),Z380,Z380⟩,⟨(R u85 Z1176 85),Z4995,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1974 37),(R Z6261 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2950 57),Z7109,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z618,Z4264,Z618,Z618⟩,⟨(R u27 Z1368 27),Z5190,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6481,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨(R u47 Z3219 47),Z7431,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z793,Z4560,Z793,Z793⟩,⟨(R u94 Z1542 94),(R Z5834 u56 56),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 Z2583 116),(R Z6740 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3449,(R Z7773 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1029,(R Z4849 u8 8),Z1029,Z1029⟩,⟨Z1819,(R Z6071 u104 104),Z1819,Z1819⟩,⟨Z2819,(R Z6956 u18 18),Z2819,Z2819⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4036 u8 8) u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1201,Z5066,Z1201,Z1201⟩,⟨(R u121 Z2102 121),Z6309,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2982 121),(R (R Z7151 u104 104) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4336,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1392 91),Z5472,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 Z2379 110),Z6559,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3271,(R Z7487 u128 128),Z3271,Z3271⟩⟩,⟨⟨Z813,Z4624,Z813,Z813⟩,⟨(R u27 Z1564 27),(R Z5922 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2630 116),Z6784,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4704,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1623,Z5989,Z1623,Z1623⟩,⟨(R u116 Z2692 116),Z6845,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3830,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z4897 u8 8),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6130,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u116 Z2886 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u27 Z522 27),Z4124,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1244,Z5112,Z1244,Z1244⟩,⟨(R u108 Z2205 108),(R Z6348 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3116 57),(R Z7335 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z729,Z4432,Z729,Z729⟩,⟨(R u91 Z1428 91),(R Z5649 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 Z2444 47),(R Z6622 u104 104),(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨Z3353,(R Z7564 u18 18),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R Z4750 u8 8),Z936,Z936⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6022,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2734 101),Z6889,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z326,Z3875,Z326,Z326⟩,⟨Z1148,Z4920,Z1148,Z1148⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6236,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u121 Z2938 121),(R Z7074 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z577 10),Z4192,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5165,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2266 108),(R Z6394 u18 18),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3182 u30 30) u46 46),Z7395,(R (R Z3182 u30 30) u46 46),(R (R Z3182 u30 30) u46 46)⟩⟩,⟨⟨(R Z772 u111 111),Z4512,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u94 Z1530 94),Z5760,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2563 u18 18) u52 52),Z6721,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,⟨Z3413,(R Z7686 u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z4789 u8 8),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1765,(R Z6048 u18 18),Z1765,Z1765⟩,⟨Z2790,(R Z6932 u18 18),Z2790,Z2790⟩⟩,⟨⟨Z385,(R Z3996 u8 8),Z385,Z385⟩,⟨Z1181,Z5020,Z1181,Z1181⟩,⟨(R (R Z2009 u104 104) u111 111),Z6284,(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R u57 Z2954 57),(R Z7117 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z639,Z4280,Z639,Z639⟩,⟨(R u91 Z1379 91),Z5240,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z6489 u128 128),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3226,(R Z7445 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R Z801 u8 8),(R Z4576 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1546 94),Z5850,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2592,Z6764,Z2592,Z2592⟩,⟨Z3470,(R Z7795 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3783,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1033 116),(R Z4858 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6091,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2829 u56 56),Z6973,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4052,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z5073,Z1212,Z1212⟩,⟨Z2117,Z6314,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7293 u18 18),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4356 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1396 27),Z5518,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 Z2385 47),Z6564,(R u47 Z2385 47),(R u47 Z2385 47)⟩,⟨Z3280,(R (R Z7504 u18 18) u104 104),Z3280,Z3280⟩⟩,⟨⟨Z817,Z4644,Z817,Z817⟩,⟨(R u27 Z1571 27),Z5956,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2674 116),(R Z6792 u128 128),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,(R Z4717 u56 56),Z913,Z913⟩,⟨(R Z1629 u30 30),Z5994,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2696 116),Z6853,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z289,Z3841,Z289,Z289⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z4901 u8 8),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1892 101),(R Z6138 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7053,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u91 Z546 91),Z4148,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1248,Z5122,Z1248,Z1248⟩,⟨(R u108 Z2252 108),(R Z6362 u18 18),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3136 121),Z7353,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u47 Z739 47),(R Z4456 u56 56),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5713 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u110 (R u108 Z2474 108) 110),(R (R Z6627 u104 104) u128 128),(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,⟨Z3373,(R Z7644 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z951 27),(R Z4758 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6030,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6898,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,⟨Z1157,Z4934,Z1157,Z1157⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6246,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z2942 121),(R Z7083 u18 18),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z596,Z4228,Z596,Z596⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z5174 u56 56),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2270 108),Z6454,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u94 Z3193 94),(R Z7402 u18 18),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z776 u111 111),Z4528,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u94 Z1534 94),Z5778,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u116 Z2571 116),Z6729,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3434,Z7739,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,(R (R Z4809 u8 8) u56 56),Z1018,Z1018⟩,⟨Z1788,Z6056,Z1788,Z1788⟩,⟨Z2797,(R Z6938 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z393,(R Z4009 u8 8),Z393,Z393⟩,⟨(R u85 Z1186 85),Z5040,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6293 u18 18),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2974 121),Z7135,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z644,Z4296,Z644,Z644⟩,⟨(R u91 Z1383 91),(R Z5309 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u110 Z2367 110),Z6534,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7453 u104 104),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z805,Z4592,Z805,Z805⟩,⟨(R u94 Z1550 94),(R Z5869 u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2615 u52 52),Z6770,(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3479,(R (R Z7817 u104 104) u128 128),Z3479,Z3479⟩⟩⟩,⟨⟨⟨Z186,Z3792,Z186,Z186⟩,⟨(R u85 Z1070 85),(R Z4865 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6095,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2834,(R Z6981 u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u10 Z471 10),Z4072,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1229,Z5083,Z1229,Z1229⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z6319 u104 104),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7299 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4372,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1400 27),Z5588,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2392 47),(R Z6570 u104 104),(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨(R Z3289 u56 56),(R Z7522 u18 18),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z821,(R Z4657 u56 56),Z821,Z821⟩,⟨(R u91 Z1585 91),Z5960,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2678 116),(R (R Z6798 u18 18) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z826,Z4676,Z826,Z826⟩,⟨(R u91 Z1596 91),Z5972,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2685 116),Z6820,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z192,Z3817,Z192,Z192⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4885 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 Z1860 116),Z6108,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2850,(R Z7000 u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u10 Z481 10),Z4100,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1235,Z5095,Z1235,Z1235⟩,⟨(R u108 Z2157 108),Z6340,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7311 u18 18),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u94 Z711 94),Z4400,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1421 91),Z5595,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2403 47),Z6594,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3327,(R (R Z7531 u18 18) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨Z929,Z4732,Z929,Z929⟩,⟨Z1640,(R Z5999 u104 104),Z1640,Z1640⟩,⟨(R u37 Z2703 37),(R (R Z6862 u104 104) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u94 Z1135 94),Z4908,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1899 101),Z6162,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2930 121),(R Z7060 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4168,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1253,(R Z5134 u56 56),Z1253,Z1253⟩,⟨(R u108 Z2259 108),(R Z6368 u18 18),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3144 121),(R Z7362 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z752,Z4476,Z752,Z752⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5737,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u121 Z2516 121),(R Z6709 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3382,Z7657,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,(R Z4766 u8 8),Z985,Z985⟩,⟨(R Z1735 u38 38),Z6041,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2760,Z6920,Z2760,Z2760⟩⟩,⟨⟨(R Z349 u69 69),(R Z3976 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1170 u21 21),Z4979,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1971 37),Z6257,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2947 57),(R Z7093 u18 18),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4252,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1362 27),(R Z5187 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2275 108),(R Z6462 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u110 (R u94 Z3204 94) 110),Z7424,(R u110 (R u94 Z3204 94) 110),(R u110 (R u94 Z3204 94) 110)⟩⟩,⟨⟨Z784,Z4548,Z784,Z784⟩,⟨(R u94 Z1539 94),Z5788,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2580 116),Z6736,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3443,Z7766,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨Z1026,(R Z4831 u8 8),Z1026,Z1026⟩,⟨Z1815,Z6068,Z1815,Z1815⟩,⟨Z2804,(R Z6949 u18 18),Z2804,Z2804⟩⟩,⟨⟨(R Z404 u104 104),(R Z4028 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1193,Z5060,Z1193,Z1193⟩,⟨(R u121 Z2093 121),Z6302,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),(R Z7144 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4320,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1389 91),(R Z5439 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2376 110),(R Z6540 u104 104),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3267,(R Z7466 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z810,Z4612,Z810,Z810⟩,⟨(R u27 Z1558 27),Z5894,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2623 116),(R Z6779 u18 18),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z830,Z4692,Z830,Z830⟩,⟨Z1614,Z5981,Z1614,Z1614⟩,⟨(R u116 Z2689 116),(R Z6828 u128 128),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3823,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z4893 u8 8),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1881 37),(R Z6114 u18 18),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2856,(R Z7008 u128 128),Z2856,Z2856⟩⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,⟨Z1241,Z5108,Z1241,Z1241⟩,⟨(R u47 Z2188 47),(R Z6345 u128 128),(R u47 Z2188 47),(R u47 Z2188 47)⟩,⟨(R u57 Z3106 57),(R (R Z7319 u18 18) u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨(R u91 Z1425 91),Z5640,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 Z2408 47),(R Z6618 u104 104),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3341,(R (R Z7543 u18 18) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3635,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z933,(R Z4741 u8 8),Z933,Z933⟩,⟨Z1649,Z6019,Z1649,Z1649⟩,⟨(R u37 Z2714 37),Z6885,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3868,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u94 Z1139 94),(R Z4917 u56 56),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1937 101),Z6233,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2935 121),Z7070,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z566 10),Z4180,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5152,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2263 108),(R (R Z6372 u18 18) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3160,(R Z7374 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z761,(R Z4500 u56 56),Z761,Z761⟩,⟨(R u94 Z1527 94),Z5750,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2547,Z6716,Z2547,Z2547⟩,⟨Z3388,(R Z7665 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3692,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1010 u18 18),(R Z4777 u8 8),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1761,(R Z6045 u18 18),Z1761,Z1761⟩,⟨(R (R Z2777 u38 38) u56 56),Z6929,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z381,(R Z3984 u8 8),Z381,Z381⟩,⟨(R u85 Z1177 85),Z4999,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1996 101),(R Z6262 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2951 57),(R Z7110 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z619,Z4268,Z619,Z619⟩,⟨(R u27 Z1369 27),Z5215,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6482,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3220,Z7432,Z3220,Z3220⟩⟩,⟨⟨Z796,Z4564,Z796,Z796⟩,⟨(R u94 Z1543 94),(R Z5847 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2585,Z6745,Z2585,Z2585⟩,⟨Z3451,(R Z7774 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3775,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1030 116),(R Z4852 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1822,(R Z6072 u104 104),Z1822,Z1822⟩,⟨Z2821,(R Z6957 u18 18),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z417 1),(R Z4040 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1202,Z5068,Z1202,Z1202⟩,⟨(R u121 Z2106 121),Z6310,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2998,Z7170,Z2998,Z2998⟩⟩,⟨⟨Z671,Z4344,Z671,Z671⟩,⟨(R u91 Z1393 91),(R Z5490 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u110 Z2380 110),Z6560,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3274,(R Z7488 u128 128),Z3274,Z3274⟩⟩,⟨⟨Z814,Z4628,Z814,Z814⟩,⟨(R u27 Z1565 27),Z5953,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2632,(R Z6785 u104 104),Z2632,Z2632⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z866 65),Z4708,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1626,Z5990,Z1626,Z1626⟩,⟨(R u116 Z2693 116),Z6846,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3833,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1889 101),Z6132,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2889,Z7034,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z531 27),Z4128,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1245,Z5115,Z1245,Z1245⟩,⟨(R Z2222 u111 111),(R Z6354 u18 18),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u57 Z3117 57),Z7340,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u47 Z731 47),Z4436,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1446,Z5650,Z1446,Z1446⟩,⟨(R u47 Z2445 47),(R Z6624 u104 104),(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨Z3355,(R (R Z7565 u18 18) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z938 27),(R Z4752 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6024,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6891,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z331,Z3876,Z331,Z331⟩,⟨Z1154,Z4924,Z1154,Z1154⟩,⟨(R u101 Z1941 101),(R Z6237 u18 18),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2939 121),Z7079,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z579 10),Z4212,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5168 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2267 108),(R Z6395 u18 18),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7396 u128 128),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R Z773 u111 111),Z4516,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u94 Z1531 94),Z5767,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2565 u18 18) u52 52),Z6722,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,⟨Z3415,(R Z7687 u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1014 u52 52),(R (R Z4795 u8 8) u56 56),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1773,Z6053,Z1773,Z1773⟩,⟨Z2792,Z6934,Z2792,Z2792⟩⟩,⟨⟨Z387,(R Z4000 u8 8),Z387,Z387⟩,⟨Z1182,(R Z5025 u56 56),Z1182,Z1182⟩,⟨Z2016,Z6285,Z2016,Z2016⟩,⟨(R u57 Z2955 57),Z7128,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z640,Z4284,Z640,Z640⟩,⟨(R u91 Z1380 91),Z5244,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6490 u128 128),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u47 Z3227 47),Z7450,(R u47 Z3227 47),(R u47 Z3227 47)⟩⟩,⟨⟨(R Z802 u8 8),Z4580,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1547 94),Z5851,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2594,(R Z6765 u18 18),Z2594,Z2594⟩,⟨Z3472,(R Z7796 u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z172,Z3784,Z172,Z172⟩,⟨(R u116 Z1034 116),(R Z4861 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u108 Z1846 108),Z6092,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2830 u56 56),(R Z6974 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z455 u74 74),Z4060,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5074,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u10 Z2126 10),Z6316,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7295,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z682 10),Z4360,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1397 27),Z5529,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2386 47),(R Z6565 u128 128),(R u47 Z2386 47),(R u47 Z2386 47)⟩,⟨Z3283,(R Z7509 u18 18),Z3283,Z3283⟩⟩,⟨⟨Z818,Z4648,Z818,Z818⟩,⟨(R u27 Z1572 27),Z5957,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2675 116),(R Z6794 u18 18),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,(R Z4719 u56 56),Z922,Z922⟩,⟨(R Z1630 u30 30),Z5995,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u116 Z2697 116),Z6854,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1131 85),(R Z4902 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1894 101),(R Z6139 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2915 57),(R Z7054 u18 18),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4152,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1249,Z5124,Z1249,Z1249⟩,⟨(R u108 Z2253 108),(R Z6363 u18 18),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3137 121),(R Z7354 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u47 Z740 47),Z4460,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R Z1470 u30 30),Z5716,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2490 57),(R (R Z6628 u104 104) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3375,Z7649,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z954 27),(R Z4759 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6031,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6899,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z336,Z3883,Z336,Z336⟩,⟨Z1158,Z4935,Z1158,Z1158⟩,⟨(R u37 Z1961 37),Z6247,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2943 121),(R Z7085 u18 18),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4232,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u94 Z1344 94),Z5177,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2271 108),Z6456,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u110 (R u94 Z3194 94) 110),(R (R Z7403 u18 18) u104 104),(R u110 (R u94 Z3194 94) 110),(R u110 (R u94 Z3194 94) 110)⟩⟩,⟨⟨Z777,Z4532,Z777,Z777⟩,⟨(R u94 Z1535 94),Z5782,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2574,(R Z6730 u128 128),Z2574,Z2574⟩,⟨Z3436,(R Z7740 u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1019 116),(R Z4816 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1799,Z6062,Z1799,Z1799⟩,⟨Z2800,Z6943,Z2800,Z2800⟩⟩,⟨⟨Z396,(R Z4012 u8 8),Z396,Z396⟩,⟨(R u85 Z1187 85),(R Z5051 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6294 u18 18),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2975 121),(R Z7136 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z645,(R Z4300 u56 56),Z645,Z645⟩,⟨(R u91 Z1384 91),Z5316,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u110 Z2368 110),Z6536,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R Z3259 u128 128),Z7458,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z806,Z4596,Z806,Z806⟩,⟨(R u94 Z1551 94),(R Z5870 u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R Z2616 u52 52),(R Z6771 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3483,(R Z7852 u128 128),Z3483,Z3483⟩⟩⟩,⟨⟨⟨Z188,Z3810,Z188,Z188⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4866 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z1853 108),Z6096,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2837,Z6992,Z2837,Z2837⟩⟩,⟨⟨(R u10 Z472 10),Z4080,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1230,(R Z5084 u56 56),Z1230,Z1230⟩,⟨(R u108 Z2145 108),(R Z6320 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7304,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u110 Z701 110),Z4380,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u27 Z1401 27),Z5589,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2394 47),(R Z6571 u104 104),(R u47 Z2394 47),(R u47 Z2394 47)⟩,⟨Z3317,(R (R Z7523 u18 18) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z822,(R Z4660 u56 56),Z822,Z822⟩,⟨(R u91 Z1586 91),Z5966,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2679 116),(R Z6803 u18 18),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z827,(R Z4680 u56 56),Z827,Z827⟩,⟨(R u91 Z1597 91),(R Z5973 u18 18),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2686 116),(R Z6821 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z193,Z3818,Z193,Z193⟩,⟨Z1095,(R Z4886 u8 8),Z1095,Z1095⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6110,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2853,(R Z7001 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u10 Z482 10),(R Z4105 u56 56),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1236,(R Z5098 u56 56),Z1236,Z1236⟩,⟨(R u110 Z2160 110),Z6341,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7312 u18 18) u104 104),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u110 Z712 110),Z4404,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1422 91),Z5596,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2404 47),Z6596,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3337,(R Z7536 u18 18),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,(R Z4733 u8 8),Z930,Z930⟩,⟨(R u94 Z1643 94),(R Z6000 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u37 Z2706 37),Z6881,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨(R u94 Z1136 94),Z4909,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1901 101),Z6164,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2931 121),Z7065,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4172,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,Z5135,Z1254,Z1254⟩,⟨(R u108 Z2260 108),(R (R Z6369 u18 18) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3150 121),Z7367,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z753,Z4480,Z753,Z753⟩,⟨(R u94 Z1483 94),(R Z5747 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2519 121),(R Z6710 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3384,Z7658,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R Z4767 u8 8),Z989,Z989⟩,⟨(R Z1737 u38 38),Z6042,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2771,Z6922,Z2771,Z2771⟩⟩,⟨⟨(R Z350 u69 69),(R Z3979 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1173,Z4993,Z1173,Z1173⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6258,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨(R u57 Z2948 57),(R (R Z7094 u18 18) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4256,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1363 27),(R Z5188 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2276,(R Z6463 u104 104),Z2276,Z2276⟩,⟨Z3211,Z7425,Z3211,Z3211⟩⟩,⟨⟨Z787,Z4552,Z787,Z787⟩,⟨(R u94 Z1540 94),(R Z5813 u56 56),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2581 116),Z6738,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3445,(R Z7767 u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨Z1027,(R (R Z4834 u8 8) u56 56),Z1027,Z1027⟩,⟨Z1817,(R Z6069 u104 104),Z1817,Z1817⟩,⟨Z2805,(R Z6950 u18 18),Z2805,Z2805⟩⟩,⟨⟨(R Z405 u104 104),(R Z4032 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1194,Z5061,Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z6303,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2980 121),(R Z7149 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4328,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1390 91),Z5466,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 Z2377 110),Z6557,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3268,(R (R Z7467 u104 104) u128 128),Z3268,Z3268⟩⟩,⟨⟨Z811,Z4616,Z811,Z811⟩,⟨(R u27 Z1559 27),Z5907,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2626 116),Z6781,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z852 u18 18) u21 21),(R Z4696 u56 56),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1615,Z5982,Z1615,Z1615⟩,⟨(R u116 Z2690 116),Z6839,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨(R u85 Z1124 85),(R (R Z4894 u8 8) u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1883 37),Z6122,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2857,(R Z7013 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u27 Z518 27),Z4116,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1242,Z5110,Z1242,Z1242⟩,⟨(R Z2194 u44 44),(R Z6346 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3111 57),Z7333,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z726,Z4420,Z726,Z726⟩,⟨(R u91 Z1426 91),Z5644,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R Z6620 u104 104),Z2435,Z2435⟩,⟨Z3351,(R (R Z7544 u18 18) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R Z4744 u8 8),Z934,Z934⟩,⟨(R Z1657 u128 128),Z6020,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u101 Z2729 101),Z6886,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3873,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1140,Z4918,Z1140,Z1140⟩,⟨(R u101 Z1938 101),Z6234,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2936 121),Z7072,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z570,Z4184,Z570,Z570⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5153 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2264 108),(R Z6390 u18 18),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3180 u30 30),(R Z7375 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z764,Z4504,Z764,Z764⟩,⟨(R u94 Z1528 94),Z5751,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2558,(R Z6717 u18 18),Z2558,Z2558⟩,⟨Z3390,(R (R Z7666 u104 104) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3694,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1011 u18 18) u52 52),(R (R Z4780 u8 8) u56 56),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1762,(R Z6046 u18 18),Z1762,Z1762⟩,⟨(R (R Z2779 u38 38) u56 56),Z6930,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z382,(R Z3988 u8 8),Z382,Z382⟩,⟨(R u85 Z1178 85),Z5000,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1997 101),(R Z6264 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2952 57),Z7115,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z621,Z4272,Z621,Z621⟩,⟨(R u27 Z1377 27),(R Z5218 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),Z6483,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u47 Z3221 47),(R Z7433 u128 128),(R u47 Z3221 47),(R u47 Z3221 47)⟩⟩,⟨⟨(R Z798 u8 8),Z4568,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1544 94),(R Z5848 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2586,Z6746,Z2586,Z2586⟩,⟨Z3456,(R (R Z7775 u104 104) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3776,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1031 116),(R (R Z4855 u8 8) u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1825,Z6089,Z1825,Z1825⟩,⟨Z2824,(R (R Z6958 u18 18) u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),(R Z4044 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1203,(R Z5069 u56 56),Z1203,Z1203⟩,⟨(R u121 Z2109 121),Z6311,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7171 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z672 10),Z4348,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1394,Z5493,Z1394,Z1394⟩,⟨(R u110 Z2381 110),Z6561,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3276,(R Z7502 u18 18),Z3276,Z3276⟩⟩,⟨⟨Z815,(R Z4636 u56 56),Z815,Z815⟩,⟨(R u27 Z1566 27),Z5954,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2639,Z6790,Z2639,Z2639⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4712 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1627 u30 30),Z5992,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2694 116),(R Z6847 u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3835,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1128 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1890 101),Z6134,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u116 Z2892 116),(R Z7035 u128 128),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z541 91),Z4132,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1246,Z5120,Z1246,Z1246⟩,⟨(R u108 Z2250 108),(R Z6356 u18 18),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3118 57),Z7341,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u47 Z733 47),Z4444,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1447,Z5671,Z1447,Z1447⟩,⟨Z2455,(R (R Z6625 u104 104) u128 128),Z2455,Z2455⟩,⟨Z3359,(R (R Z7566 u18 18) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z941 27),(R Z4753 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6026 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2738 101),Z6892,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z332,Z3877,Z332,Z332⟩,⟨Z1155,Z4925,Z1155,Z1155⟩,⟨Z1958,(R Z6238 u18 18),Z1958,Z1958⟩,⟨(R u121 Z2940 121),Z7080,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z582,Z4220,Z582,Z582⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5171,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2268 108),(R (R Z6398 u18 18) u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R (R Z3184 u30 30) u46 46),(R Z7399 u18 18),(R (R Z3184 u30 30) u46 46),(R (R Z3184 u30 30) u46 46)⟩⟩,⟨⟨(R Z774 u111 111),Z4520,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u94 Z1532 94),(R Z5770 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u116 Z2568 116),(R Z6723 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3432,(R Z7733 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1015 u18 18) u52 52),(R Z4797 u8 8),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1786,Z6054,Z1786,Z1786⟩,⟨Z2794,Z6936,Z2794,Z2794⟩⟩,⟨⟨Z390,(R Z4004 u8 8),Z390,Z390⟩,⟨Z1183,(R Z5032 u56 56),Z1183,Z1183⟩,⟨(R (R Z2032 u38 38) u56 56),Z6286,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2956 57),(R Z7129 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z642,Z4288,Z642,Z642⟩,⟨(R u91 Z1381 91),Z5245,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R Z6491 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u47 Z3231 47),Z7451,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨(R Z803 u8 8),Z4584,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1548 94),Z5852,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2606,Z6767,Z2606,Z2606⟩,⟨Z3475,(R Z7815 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z184,Z3786,Z184,Z184⟩,⟨(R u116 Z1035 116),(R Z4863 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1847 116),Z6093,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2831 u56 56),Z6979,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u10 Z463 10),Z4064,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5075,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u10 Z2137 10),(R Z6317 u104 104),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7297,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4364,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u27 Z1398 27),Z5550,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2388 47),(R Z6567 u128 128),(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨(R Z3285 u56 56),(R Z7510 u18 18),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z819,Z4652,Z819,Z819⟩,⟨(R u91 Z1580 91),Z5958,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2676 116),(R Z6796 u18 18),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,(R Z4720 u56 56),Z924,Z924⟩,⟨(R Z1632 u30 30),Z5996,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u116 Z2698 116),(R Z6855 u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3858,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u94 Z1132 94),Z4904,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1895 101),(R Z6140 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2916 57),Z7056,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4156,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1250,Z5128,Z1250,Z1250⟩,⟨(R u108 Z2254 108),(R Z6364 u18 18),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3138 121),Z7359,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u47 Z742 47),Z4464,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5734 u56 56),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u57 Z2493 57),Z6701,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3376,Z7650,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3663,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u91 Z967 91),(R Z4761 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,Z6032,Z1712,Z1712⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6900 u128 128),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z346,Z3886,Z346,Z346⟩,⟨Z1167,(R Z4948 u56 56),Z1167,Z1167⟩,⟨(R u37 Z1962 37),Z6248,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2944 121),(R Z7086 u18 18),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4240 u56 56),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1348,Z5178,Z1348,Z1348⟩,⟨(R u108 Z2272 108),Z6458,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u110 Z3201 110),(R Z7408 u18 18),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨Z778,Z4536,Z778,Z778⟩,⟨(R u94 Z1536 94),(R Z5784 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2577,Z6732,Z2577,Z2577⟩,⟨Z3437,(R Z7745 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3750,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1021,(R (R Z4822 u8 8) u56 56),Z1021,Z1021⟩,⟨Z1812,Z6064,Z1812,Z1812⟩,⟨Z2801,Z6944,Z2801,Z2801⟩⟩,⟨⟨(R Z401 u104 104),(R Z4016 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1188 85),(R Z5052 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6295 u18 18),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2976 121),(R Z7137 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z647,Z4304,Z647,Z647⟩,⟨(R u91 Z1385 91),Z5340,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u110 Z2371 110),(R Z6537 u104 104),(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7459,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z807,Z4600,Z807,Z807⟩,⟨(R u94 Z1552 94),(R Z5871 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R Z2618 u52 52),Z6776,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3486⟩⟩,⟨⟨⟨Z189,Z3811,Z189,Z189⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4867 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u116 Z1854 116),(R Z6098 u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2839,(R Z6993 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u10 Z475 10),Z4084,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1231,Z5087,Z1231,Z1231⟩,⟨(R u110 Z2148 110),Z6337,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨Z3052,Z7305,Z3052,Z3052⟩⟩,⟨⟨(R u94 Z705 94),Z4384,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1402 27),Z5591,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2395 47),(R Z6572 u104 104),(R u47 Z2395 47),(R u47 Z2395 47)⟩,⟨Z3319,(R Z7528 u18 18),Z3319,Z3319⟩⟩,⟨⟨Z823,Z4664,Z823,Z823⟩,⟨(R u91 Z1590 91),Z5968,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2680 116),(R Z6804 u18 18),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45817 ok45817)
