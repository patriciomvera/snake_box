import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s35801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 999889283538255884) (lf 57349)) (node (lf 1368103) (lf 1116999921515298860) (lf 8707863110767084290118) (lf 1368103)) (node (lf 12953575583) (lf 1135006072613863476) (lf 12953575583) (lf 12953575583)) (node (lf 1108016365720617126) (lf 16577003528) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9740061028098481635332) (lf 3195205) (lf 1071934784022069262) (lf 9740061028098481635332)) (node (lf 90673421238059478307651596) (lf 1116999922857476160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 180324806475784) (lf 837756396941819934) (lf 180324806475784) (lf 180324806475784)) (node (lf 62129856946225) (lf 882803943590625306) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516071190661) (lf 3506547) (lf 882790193923702810) (lf 99516071190661)) (node (lf 1532083) (lf 1117019160754192486) (lf 1532083) (lf 1532083)) (node (lf 1098995421161226388) (lf 94565516771372) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410315284664) (lf 1153057307581481030) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6375596055) (lf 116558702665812) (lf 12616957994) (lf 6375596055)) (node (lf 34638576050203) (lf 9371954879332323426328) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862871) (lf 9298113881832055013440) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023743073) (lf 8781388844198808289288) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1138823) (lf 3277089) (lf 999895880608120844) (lf 1138823)) (node (lf 22542605918217) (lf 878304193998700596) (lf 140753461313646) (lf 22542605918217)) (node (lf 8657575993) (lf 1035933477881299008) (lf 8657575993) (lf 8657575993)) (node (lf 1126030764565946594) (lf 108863664209932) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1171595) (lf 3293515) (lf 130851414065166) (lf 1171595)) (node (lf 25841409253391) (lf 13087146056) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695883) (lf 9371720700947792756776) (lf 1695883) (lf 1695883)) (node (lf 2007219) (lf 1062939679999754276) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 3539325) (lf 108861986488346) (lf 10671562903)) (node (lf 6936804533563976614036) (lf 711654513232298008) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255893) (lf 9372080991117006307372) (lf 15101255893) (lf 15101255893)) (node (lf 9372081034554964132026) (lf 16577839214) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999903581552427150) (lf 139648446849150) (lf 1071978764487606314) (lf 999903581552427150)) (node (lf 68723839311931) (lf 86871888494622) (lf 68723839311931) (lf 68723839311931)) (node (lf 1056865) (lf 9372062987713613070400) (lf 1056865) (lf 1056865)) (node (lf 141304359002337) (lf 8781442887394336833544) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1153030364848504844) (lf 1409392645)) (node (lf 828755251310133384) (lf 1116991672963498036) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 565315) (lf 1135023664799907924) (lf 565315) (lf 565315)) (node (lf 1135037413930598604) (lf 999897533097164814) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7600842271574514024582) (lf 3211615) (lf 1153002877057581076) (lf 7600842271574514024582)) (node (lf 26941189365801) (lf 1117009268907638868) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731087) (lf 8486511172588747358248) (lf 7449731087) (lf 7449731087)) (node (lf 8389566549) (lf 846773490995847216) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393353) (lf 810731505138958360) (lf 999889283538305060) (lf 12416393353)) (node (lf 1564823) (lf 9150296712871999160344) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 1008901981559586862) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 1152996279987568648) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15235080355) (lf 1144001176099864606) (lf 8707755012281399296048) (lf 15235080355)) (node (lf 139100906021045) (lf 1144006674798854184) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520101) (lf 1144052852273938504) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195139) (lf 8707863076682223829000) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 81373390077966) (lf 2617319431)) (node (lf 24741897609229) (lf 1135014320964337722) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026932878448541828) (lf 1135043456009207928) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110621361578709332567834670) (lf 999880487445356564) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161240211) (lf 3309933) (lf 108861583835156) (lf 14161240211)) (node (lf 106114751783085) (lf 1026943873429831776) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 783720900679024684) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 1112497972765573188) (lf 991351) (lf 991351))) (node (node (lf 8043492070650799079562) (lf 1135014318682636312) (lf 122056797306916) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 9297942723055982067736) (lf 8120639513) (lf 8120639513)) (node (lf 8389353557) (lf 9298023806540972556346) (lf 8389353557) (lf 8389353557)) (node (lf 140204578824383) (lf 8707529810309797806088) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 95119098552483) (lf 1134999474403246120) (lf 8191246189211708604484) (lf 95119098552483)) (node (lf 9298023808194401697948) (lf 837765198671986734) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008066820260004) (lf 1144052852273938544) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195149) (lf 999880487445102604) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 96760244813836) (lf 155655)) (node (lf 6912598055) (lf 810743599766863918) (lf 130855172161606) (lf 6912598055)) (node (lf 17114325179) (lf 954865386053599290) (lf 17114325179) (lf 17114325179)) (node (lf 8255283307) (lf 1153019920025387016) (lf 8255283307) (lf 8255283307))) (node (node (lf 9740205152083657170948) (lf 3342661) (lf 7231970431693979353102) (lf 9740205152083657170948)) (node (lf 130304812884133) (lf 1144021520621748288) (lf 130304812884133) (lf 130304812884133)) (node (lf 745539) (lf 86868935376926) (lf 745539) (lf 745539)) (node (lf 13577380161132323242032) (lf 1062934181702950938) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7822122132367603810436) (lf 3408249) (lf 1071941381091835930) (lf 7822122132367603810436)) (node (lf 33538661720085) (lf 136348770959472) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 8412724198492798189612) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389615707) (lf 16577708126) (lf 8389615707) (lf 8389615707))) (node (node (lf 52228882915343) (lf 123158389817440) (lf 999906875724562474) (lf 52228882915343)) (node (lf 94905178124557991190806554) (lf 9298275989428408090648) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612319) (lf 9150593972437638709312) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889590881) (lf 882780298319052808) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1153018270220419084) (lf 1204363)) (node (lf 31339370061833) (lf 107214463893556) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197744829) (lf 1144019868938387520) (lf 141300197744829) (lf 141300197744829)) (node (lf 68727060930661) (lf 417804) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 147337511018506) (lf 3359063) (lf 84672327663636) (lf 147337511018506)) (node (lf 91276186993368266130636814) (lf 138551552344136) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1794187) (lf 864783492264230952) (lf 1794187) (lf 1794187)) (node (lf 2056403) (lf 96760446189610) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 3441023) (lf 8707863086577828479002) (lf 14429708439)) (node (lf 466983) (lf 837755302798901272) (lf 466983) (lf 466983)) (node (lf 15101255833) (lf 837765193034842158) (lf 15101255833) (lf 15101255833)) (node (lf 8658067565) (lf 1153051258992459884) (lf 8658067565) (lf 8658067565))) (node (node (lf 6510092319) (lf 810734803673841694) (lf 17180917802) (lf 6510092319)) (node (lf 35738221977645) (lf 774711505353801768) (lf 35738221977645) (lf 35738221977645)) (node (lf 2105569) (lf 123152819290184) (lf 2105569) (lf 2105569)) (node (lf 141304358772929) (lf 7305793433487435923464) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 1153043558988234764) (lf 4630683653)) (node (lf 58827026571307) (lf 1144013270727770164) (lf 58827026571307) (lf 58827026571307)) (node (lf 1614019) (lf 1026943870812586080) (lf 1614019) (lf 1614019)) (node (lf 9298226494919463764140) (lf 16577052686) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1450121) (lf 3514795) (lf 96766955749396) (lf 1450121)) (node (lf 62125695688745) (lf 1144030866671910996) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695887) (lf 9371954888128416448552) (lf 1695887) (lf 1695887)) (node (lf 7852433461) (lf 12013928496) (lf 7852433461) (lf 7852433461))) (node (node (lf 10404368998033136959498) (lf 83572212432920) (lf 7305703376888051138596) (lf 10404368998033136959498)) (node (lf 2023575) (lf 6420241640352802766872) (lf 2023575) (lf 2023575)) (node (lf 745499) (lf 1116988373153480750) (lf 745499) (lf 745499)) (node (lf 2089087) (lf 6936615357632695353352) (lf 2089087) (lf 2089087))) (node (node (lf 55528088969251) (lf 878300894658461736) (lf 8781650074967428808752) (lf 55528088969251)) (node (lf 106115557138605) (lf 864785696924631084) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604257418382426148) (lf 9298185957018279116896) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326211) (lf 130851011411976) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3473723) (lf 6493947546356924235790) (lf 9597689991)) (node (lf 59926403964941) (lf 954868683447631936) (lf 59926403964941) (lf 59926403964941)) (node (lf 56630687899719) (lf 6420223629252828135454) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361574202983892762670) (lf 12013699092) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801155093) (lf 3285391) (lf 122055723565076) (lf 46732801155093)) (node (lf 12953460911) (lf 1117015865977405536) (lf 12953460911) (lf 12953460911)) (node (lf 8043744303020015894674) (lf 810742498443296812) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 13154312260) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186389) (lf 92369446854696) (lf 129753378816036) (lf 103914386186389)) (node (lf 16711622837) (lf 837753101091291160) (lf 16711622837) (lf 16711622837)) (node (lf 191323345518682) (lf 9150611983537613340730) (lf 191323345518682) (lf 191323345518682)) (node (lf 9445881521099734106302) (lf 6936669400828223897608) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413531813) (lf 878297596391964716) (lf 9445624786226239815748) (lf 99517413531813)) (node (lf 4362592315) (lf 963865988238589998) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820014244) (lf 693629112828510216) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3326221) (lf 738675003700232204) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548883) (lf 3195163) (lf 122052099260428) (lf 548883)) (node (lf 15503532199) (lf 954870335063883822) (lf 129757271130206) (lf 15503532199)) (node (lf 9371810785588751483038) (lf 1116994972639232058) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7449960491) (lf 98416222961676) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268778629) (lf 3342663) (lf 8781532962685419290638) (lf 10268778629)) (node (lf 1062952877965025444) (lf 117660831105096) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1695949) (lf 6420241649148895789096) (lf 1695949) (lf 1695949)) (node (lf 958563) (lf 90163376373796) (lf 958563) (lf 958563))) (node (node (lf 7822230220957885309060) (lf 3506553) (lf 96767358402586) (lf 7822230220957885309060)) (node (lf 93091568007182266614972436) (lf 139647305891952) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248573974) (lf 9371954890327439704108) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 1153043562411065438) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218076303) (lf 10470121584) (lf 1153029265336860714) (lf 122606218076303)) (node (lf 855787295844221082) (lf 783713207050420254) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194654) (lf 9150611986836148224064) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889394241) (lf 1062924286098227208) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597587) (lf 3162411) (lf 999906875724562444) (lf 1597587)) (node (lf 97318121824421) (lf 1008905281906409524) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197695665) (lf 10469900360) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788193594314408036) (lf 129749620252684) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9961593097067773902854) (lf 3490135) (lf 90169885884436) (lf 9961593097067773902854)) (node (lf 131403384938639) (lf 139651063988296) (lf 131403384938639) (lf 131403384938639)) (node (lf 1941709) (lf 864783494948585512) (lf 1941709) (lf 1941709)) (node (lf 1728691) (lf 122052099334186) (lf 1728691) (lf 1728691))) (node (node (lf 3825410057) (lf 3211649) (lf 130852219371546) (lf 3825410057)) (node (lf 1564857) (lf 1116978479696379928) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 1008901980485648430) (lf 16711852185) (lf 16711852185)) (node (lf 8389500989) (lf 74769609359368) (lf 8389500989) (lf 8389500989))) (node (node (lf 158336117375006) (lf 107212987498526) (lf 8707709976285125509168) (lf 158336117375006)) (node (lf 11658630518499585720364) (lf 92369446305832) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6778806307) (lf 1144039658134208584) (lf 6778806307) (lf 6778806307)) (node (lf 141303956119745) (lf 8781532959386884407304) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13221568645) (lf 3473717) (lf 1071986461069115404) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 102263910105146) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1613893) (lf 1144037461124431968) (lf 1613893) (lf 1613893)) (node (lf 62129856929839) (lf 1152999578523328526) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812111379) (lf 3359079) (lf 8781496937186935144468) (lf 1812111379)) (node (lf 62126769446957) (lf 117660831318102) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 1144006672785473576) (lf 16040845519) (lf 16040845519)) (node (lf 16712114357) (lf 1153018270220443696) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008792731) (lf 1008889888743620632) (lf 103365099356196) (lf 102815008792731)) (node (lf 3825639465) (lf 8412490000317058220056) (lf 3825639465) (lf 3825639465)) (node (lf 14967070931) (lf 864790092018352180) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634747966) (lf 9445372551661757775880) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528894308389) (lf 954870334661230632) (lf 8781713125362212110384) (lf 55528894308389)) (node (lf 139101174472877) (lf 1008900885000749100) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681093) (lf 1144037459111051360) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 9445804897225986129928) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3326269) (lf 7305649321597894688782) (lf 10134610055)) (node (lf 33538393350157) (lf 1008911878976176192) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217821732469624815622) (lf 756691606333358110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773255855) (lf 1062930883906732052) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645083369476) (lf 3441009) (lf 129752305074196) (lf 10182981059645083369476)) (node (lf 12953460905) (lf 1144037463741677664) (lf 12953460905) (lf 12953460905)) (node (lf 5704818709) (lf 864785691287486508) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 1153029265337278532) (lf 2039929) (lf 2039929))) (node (node (lf 103364630364308) (lf 95667981738030) (lf 882802288551657514) (lf 103364630364308)) (node (lf 12416524441) (lf 9298023787849274884120) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 1026926274868215872) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105473) (lf 8707556831907562078216) (lf 2105473) (lf 2105473))) (node (node (lf 125906229502117) (lf 878307491996762156) (lf 9445732872617296904260) (lf 125906229502117)) (node (lf 4228341807) (lf 95667981516846) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012121219110) (lf 882780301741817864) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260687) (lf 999883785980035084) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3326235) (lf 140746078633996) (lf 1138821)) (node (lf 15503581351) (lf 1116999921649516590) (lf 9445795937305731367006) (lf 15503581351)) (node (lf 4362575921) (lf 954868684588482624) (lf 4362575921) (lf 4362575921)) (node (lf 15906726115) (lf 12012830732) (lf 15906726115) (lf 15906726115))) (node (node (lf 106507) (lf 3162443) (lf 9445624756539425865742) (lf 106507)) (node (lf 26941189349391) (lf 125357412614216) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679499) (lf 8412490009113151242280) (lf 1679499) (lf 1679499)) (node (lf 2023669) (lf 11006271524) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 3375485) (lf 8707745992987516633114) (lf 5838675991)) (node (lf 101716973625493) (lf 1144050654123114616) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038103) (lf 1135001672419770412) (lf 14967038103) (lf 14967038103)) (node (lf 17114816731) (lf 15839158380) (lf 17114816731) (lf 17114816731))) (node (node (lf 855771350710796430) (lf 136349911810115) (lf 1071965570347876394) (lf 855771350710796430)) (node (lf 1126004372998078618) (lf 954849992890810398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 1116998268758130752) (lf 1843297) (lf 1843297)) (node (lf 70926084087873) (lf 7305703361494888349704) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 872488965) (lf 3457325) (lf 1153029265336860684) (lf 872488965)) (node (lf 101716168319113) (lf 1026927929504596020) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231151792) (lf 1008922875233304660) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139104127639781) (lf 130853897093132) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671480967) (lf 3277149) (lf 999880487445282836) (lf 10671480967)) (node (lf 1071953480082833550) (lf 1026937272601968724) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449731143) (lf 1008898681950765096) (lf 7449731143) (lf 7449731143)) (node (lf 8121131109) (lf 2023466) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893321) (lf 878294296514854936) (lf 9445804907121590779930) (lf 10268893321)) (node (lf 1564851) (lf 6346391613663047041048) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227672) (lf 1116988373153153070) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224719037) (lf 999873890375270408) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2886000675) (lf 86870747643934) (lf 8707746005082144538672) (lf 2886000675)) (node (lf 106115557187765) (lf 1026913084487008296) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 138546787516488) (lf 15504007331) (lf 15504007331)) (node (lf 1157564759124213952) (lf 8707754990291166740488) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 882795696851320965) (lf 3408183) (lf 666610812995141646) (lf 882795696851320965)) (node (lf 33538393350187) (lf 102263910432826) (lf 33538393350187) (lf 33538393350187)) (node (lf 11953940559313576148996) (lf 1144039660147687524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856700463) (lf 792714901700608020) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 3539303) (lf 8707745989688981749780) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 1135024766928781398) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15034073292) (lf 6641611587432091074604) (lf 15034073292) (lf 15034073292)) (node (lf 16443547861) (lf 12617441340) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194820755) (lf 107212585173016) (lf 9445615761434799013924) (lf 120407194820755)) (node (lf 4362543129) (lf 783709902878392344) (lf 4362543129) (lf 4362543129)) (node (lf 16846119067) (lf 8412724202890844700724) (lf 16846119067) (lf 16846119067)) (node (lf 141304358985951) (lf 7231790284410349322248) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88255274378863047984037892) (lf 92368305782824) (lf 122058407919676) (lf 88255274378863047984037892)) (node (lf 139100905971869) (lf 1116987276057837612) (lf 139100905971869) (lf 139100905971869)) (node (lf 134706081079461) (lf 1135032458745348196) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227913) (lf 81366679191564) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 792711602964348942) (lf 13356032135)) (node (lf 59927477723173) (lf 1035935129564659776) (lf 59927477723173) (lf 59927477723173)) (node (lf 1035941177349128326) (lf 774706004842872862) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144045712696787118) (lf 738675004706947098) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 99516339626131) (lf 3359091) (lf 9445795896623801139220) (lf 99516339626131)) (node (lf 483379) (lf 1135032459752079460) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 9150449846254446313516) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756623416) (lf 13288529990) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 2080595983) (lf 105563586388032) (lf 1062946276330831914) (lf 2080595983)) (node (lf 1531963) (lf 1143997876692123672) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664186958) (lf 1135012667535720512) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841345) (lf 7231862342004387381256) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412490009117514285188) (lf 1026927928967725100) (lf 8781713136357328388164) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 837768497206870068) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 999873892053663752) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490067) (lf 90162772344844) (lf 3490067) (lf 3490067)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 11006148620) (lf 155653)) (node (lf 2751782947) (lf 1135001673426501676) (lf 8781650087062056714310) (lf 2751782947)) (node (lf 17114341567) (lf 1144013271868620852) (lf 17114341567) (lf 17114341567)) (node (lf 9076870067985174806694) (lf 1062924286836965384) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9740205143286557491204) (lf 3227973) (lf 7231916388498450808846) (lf 9740205143286557491204)) (node (lf 103915728511141) (lf 1135012668542779456) (lf 103915728511141) (lf 103915728511141)) (node (lf 745551) (lf 864777994706092062) (lf 745551) (lf 745551)) (node (lf 70926084202545) (lf 999883785980239898) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117110136316053) (lf 3539315) (lf 891797393312661530) (lf 117110136316053)) (node (lf 1466531) (lf 1117019164512288870) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1135001672419442732) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 14898937907) (lf 2056315) (lf 2056315))) (node (node (lf 4228112399) (lf 116561320050772) (lf 1062952873400696874) (lf 4228112399)) (node (lf 67623924883483) (lf 1116976278525575192) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202833862863) (lf 9371900858127027437632) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023743041) (lf 9445471630853560107016) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1204359) (lf 3326241) (lf 11811553292) (lf 1204359)) (node (lf 26940786663433) (lf 864790093830291508) (lf 9445804952201567518828) (lf 26940786663433)) (node (lf 8657575985) (lf 105563586166848) (lf 8657575985) (lf 8657575985)) (node (lf 1941613) (lf 135802974158860) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 3342667) (lf 140747018862606) (lf 1269899)) (node (lf 34637770743823) (lf 136348770959432) (lf 34637770743823) (lf 34637770743823)) (node (lf 1794243) (lf 783718698971414568) (lf 1794243) (lf 1794243)) (node (lf 2056439) (lf 1071946878650048548) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 3359103) (lf 8707755000186771390490) (lf 14429659287)) (node (lf 9002857885867424759972) (lf 756690509506084888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868629) (lf 810743595270570030) (lf 16711868629) (lf 16711868629)) (node (lf 2072701) (lf 17181335680) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140077751713934) (lf 139651064234110) (lf 1153043558988234794) (lf 8191210140077751713934)) (node (lf 33539064504365) (lf 1116979579476443166) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 9372081002112122585152) (lf 1843423) (lf 1843423)) (node (lf 141304359002305) (lf 7231970428395444469768) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 14898937868) (lf 2483134469)) (node (lf 828759099802173576) (lf 1116999922052169780) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 581699) (lf 1144030864054665300) (lf 581699) (lf 581699)) (node (lf 1135037413930598572) (lf 9529876494) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11879440521) (lf 3277151) (lf 7231916391796985692180) (lf 11879440521)) (node (lf 35737416622125) (lf 1135023663659057236) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695943) (lf 1008898683024703528) (lf 1695943) (lf 1695943)) (node (lf 8389566517) (lf 891809487940640816) (lf 8389566517) (lf 8389566517))) (node (node (lf 828746454143238280) (lf 837753102903230488) (lf 11006197796) (lf 828746454143238280)) (node (lf 2023615) (lf 6346436649659320827928) (lf 2023615) (lf 2023615)) (node (lf 778331) (lf 9150593962542034059310) (lf 778331) (lf 778331)) (node (lf 1153060609606910140) (lf 5460875831733246869512) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1017911383462019235) (lf 878296496611885096) (lf 8781541988576371720240) (lf 1017911383462019235)) (node (lf 103916399599773) (lf 783720903631814700) (lf 103916399599773) (lf 103916399599773)) (node (lf 55531981545509) (lf 9298167936022699835476) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227907) (lf 8781650052977196253192) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 8707529813608332689422) (lf 4764803079)) (node (lf 59926403964965) (lf 1144021520219095098) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026937276495052932) (lf 1144050655263965304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110620845065368920025317422) (lf 999897533499818004) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 8707754996888236507156) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 123154631360608) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 9150368781461153497132) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 999906881429028932) (lf 1040503) (lf 1040503))) (node (node (lf 8043618172539944263818) (lf 1143997877564981272) (lf 8707863092075386617892) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 9371729699350954491928) (lf 12953526453) (lf 12953526453)) (node (lf 8389402709) (lf 102262098165818) (lf 8389402709) (lf 8389402709)) (node (lf 140204578693311) (lf 8781316786604770230280) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 99517145063587) (lf 1135014319756378152) (lf 108864805060676) (lf 99517145063587)) (node (lf 9298023808194401632412) (lf 864786796436258862) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1062975421309026468) (lf 9372081032898448162936) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244301) (lf 9932275724) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286727) (lf 3490073) (lf 103358119886860) (lf 286727)) (node (lf 11342766243) (lf 864786795295408174) (lf 140750776959046) (lf 11342766243)) (node (lf 12819226783) (lf 1008908581582143546) (lf 12819226783) (lf 12819226783)) (node (lf 7315742763) (lf 1152996279988445192) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268778631) (lf 3162439) (lf 103363622961166) (lf 10268778631)) (node (lf 103365905588388) (lf 116557561364552) (lf 103365905588388) (lf 103365905588388)) (node (lf 876611) (lf 1144001175227007006) (lf 876611) (lf 876611)) (node (lf 1657395039200722992) (lf 1062934182441615386) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 7822230220957885309074) (lf 3424633) (lf 7231916395095520575514) (lf 7822230220957885309074)) (node (lf 93089501971846011145191444) (lf 136352529055856) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672326) (lf 1008900882047959084) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615675) (lf 1062971569863491678) (lf 8389615675) (lf 8389615675))) (node (node (lf 87421577519247) (lf 125357413072996) (lf 13153894442) (lf 87421577519247)) (node (lf 105016045559963) (lf 9372080980121890029592) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579551) (lf 9298167925027583557696) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590849) (lf 891787497708011528) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1335435) (lf 3375401) (lf 882808885621522444) (lf 1335435)) (node (lf 10920724719606218145828) (lf 954862086377865268) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197744817) (lf 116558702215240) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129722662957) (lf 1466380) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1206988890263601156) (lf 3408215) (lf 738671705568083988) (lf 1206988890263601156)) (node (lf 91277957943850287122169894) (lf 139646433034251) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925259) (lf 7822284270745919422504) (lf 1925259) (lf 1925259)) (node (lf 2056371) (lf 103358119960618) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 3473791) (lf 8781650062872800903194) (lf 1253401)) (node (lf 516135) (lf 864776900563173400) (lf 516135) (lf 516135)) (node (lf 16711868569) (lf 864786790799114286) (lf 16711868569) (lf 16711868569)) (node (lf 70926889492541) (lf 666607512983797768) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6510092313) (lf 864777999202385950) (lf 1153051255569743914) (lf 6510092313)) (node (lf 68723839311925) (lf 783718704608559144) (lf 68723839311925) (lf 68723839311925)) (node (lf 1859683) (lf 1117015860944044104) (lf 1859683) (lf 1859683)) (node (lf 141304224751841) (lf 8191237149027105013768) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630814725) (lf 3375413) (lf 15838576652) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 1144021519816441908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630403) (lf 123155772211296) (lf 1630403) (lf 1630403)) (node (lf 1135037413527748780) (lf 1062947927880466446) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11812323464) (lf 3375461) (lf 8707655917696434176020) (lf 11812323464)) (node (lf 62126769446959) (lf 1008923973604081750) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972615) (lf 1026913081534218280) (lf 14966972615) (lf 14966972615)) (node (lf 16980582645) (lf 11812134960) (lf 16980582645) (lf 16980582645))) (node (node (lf 10404369013426501148682) (lf 107212584845336) (lf 8191147092427720228900) (lf 10404369013426501148682)) (node (lf 9076653869361316282518) (lf 7084324427007554584600) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 7084387492795500675124) (lf 8255168603) (lf 8255168603)) (node (lf 70927023726687) (lf 8190993954647226564616) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 29140078370853) (lf 864783496760524840) (lf 129754184122416) (lf 29140078370853)) (node (lf 106115557138589) (lf 94568469561388) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134568224772871192612) (lf 1035951067114553440) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3416479) (lf 140746616209416) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 84671925010446) (lf 10134560903)) (node (lf 33538393350181) (lf 954870336271843392) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821735768226848834) (lf 7084306415907579953182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140203773485287) (lf 9933086740) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10182836929063844724740) (lf 3309935) (lf 8707863083279293595668) (lf 10182836929063844724740)) (node (lf 106114751766697) (lf 1135030260728823904) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 9297969755648862617644) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 16577495108) (lf 2089207) (lf 2089207))) (node (node (lf 103364630364308) (lf 107213659275304) (lf 130852890460196) (lf 103364630364308)) (node (lf 12953526441) (lf 864774696171208728) (lf 12953526441) (lf 12953526441)) (node (lf 191323345469524) (lf 954868679756546112) (lf 191323345469524) (lf 191323345469524)) (node (lf 9445881521099733975230) (lf 7231817306008113594376) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95119098552453) (lf 878300894926897196) (lf 122058944790596) (lf 95119098552453)) (node (lf 4362592303) (lf 1008901984512376878) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 738665109102297096) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 84665214124044) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3244315) (lf 344076) (lf 548899)) (node (lf 11745419427) (lf 963865987097739310) (lf 130856782774366) (lf 11745419427)) (node (lf 1581121) (lf 1135009371148746810) (lf 1581121) (lf 1581121)) (node (lf 7181459499) (lf 98416625664012) (lf 7181459499) (lf 7181459499))) (node (node (lf 11342651529) (lf 3375433) (lf 9445615749340171108366) (lf 11342651529)) (node (lf 1433647) (lf 123154631229512) (lf 1433647) (lf 1433647)) (node (lf 1679555) (lf 7084324435803647606824) (lf 1679555) (lf 1679555)) (node (lf 958547) (lf 792723697793630244) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 3539321) (lf 8707655920994969059354) (lf 1237015)) (node (lf 93091568025196665124454420) (lf 139651063988336) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967038163) (lf 1026915280557473836) (lf 14967038163) (lf 14967038163)) (node (lf 16980599003) (lf 1153043558988439646) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592731) (lf 13087506544) (lf 999907975236206634) (lf 122608365592731)) (node (lf 1126004373065261234) (lf 837756402578964510) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161129118) (lf 9298185939426093072448) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926621089889) (lf 1071931485487185928) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1597603) (lf 3195179) (lf 13153894412) (lf 1597603)) (node (lf 92919941079177) (lf 1008905279020490804) (lf 92919941079177) (lf 92919941079177)) (node (lf 869299194305118384) (lf 136349911810120) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13429734148749317144620) (lf 129754385448972) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961593105863866925062) (lf 3539287) (lf 8707601874500905631764) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 963886877818667092) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480325) (lf 9150449844055423057960) (lf 15906480325) (lf 15906480325)) (node (lf 9224480056518695862450) (lf 417834) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330428896601853558792) (lf 3309953) (lf 140747824168986) (lf 10330428896601853558792)) (node (lf 1515687) (lf 1134992878205894680) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 1026916379263565870) (lf 16711950489) (lf 16711950489)) (node (lf 114852675792889672658419772) (lf 792708304429219848) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 158336117375000) (lf 954849991749959710) (lf 7305793455477668479024) (lf 158336117375000)) (node (lf 11658900736126696767532) (lf 954855490448949288) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15504023779) (lf 126451354222664) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124410592) (lf 9445615746041636225032) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 11074183301) (lf 3506485) (lf 1153051255569743884) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 107214866546746) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 55531042054213) (lf 125354795466852) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574823) (lf 693635709898276884) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 3408231) (lf 7305793440084505690132) (lf 1812127763)) (node (lf 62126769446953) (lf 1117010364661170262) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972559) (lf 9298275998224501112872) (lf 14966972559) (lf 14966972559)) (node (lf 16980549861) (lf 999902477677985843) (lf 16980549861) (lf 16980549861))) (node (node (lf 120407194837147) (lf 1026904287253135384) (lf 8707709969688055742500) (lf 120407194837147)) (node (lf 3825639449) (lf 774702706307989528) (lf 3825639449) (lf 3825639449)) (node (lf 16846151899) (lf 9298023803242437673012) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634616894) (lf 5682263782215928414216) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 55528894341157) (lf 1008898684836642856) (lf 107764756545596) (lf 55528894341157)) (node (lf 139101174472861) (lf 1026915283510263852) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 9298276029010826690656) (lf 130307497681061) (lf 130307497681061)) (node (lf 3383707) (lf 9529573388) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 90169483231246) (lf 11208351879)) (node (lf 59927477755949) (lf 1008913531800387648) (lf 59927477755949) (lf 59927477755949)) (node (lf 98531217821735768159698950) (lf 774706002158518302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144045712696983758) (lf 1071938082557026324) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10182981059645284720644) (lf 3457393) (lf 130851816718356) (lf 10182981059645284720644)) (node (lf 864788446912544936) (lf 125353654616164) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7852433429) (lf 8265006130714777223212) (lf 7852433429) (lf 7852433429)) (node (lf 1693423836756623476) (lf 999907975236206643) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12617752724) (lf 107214464581684) (lf 891809487940616234) (lf 12617752724)) (node (lf 16711622825) (lf 9371810764144247308312) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 1035933474257174592) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 8781343808202534502408) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229436549) (lf 94567328710700) (lf 129755526299716) (lf 125906229436549)) (node (lf 4228341791) (lf 1116988375569465390) (lf 4228341791) (lf 4228341791)) (node (lf 13208400238163494748198) (lf 891787500996575240) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293455) (lf 10334978060) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 846773490995822604) (lf 1204357)) (node (lf 15503515783) (lf 1135002772938129454) (lf 9445804944504986124382) (lf 15503515783)) (node (lf 70922862567473) (lf 963875883843240000) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 16576233484) (lf 16846266603) (lf 16846266603))) (node (node (lf 122891) (lf 3195211) (lf 122055320911886) (lf 122891)) (node (lf 61026184060971) (lf 126453166161992) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695939) (lf 774711502401011752) (lf 1695939) (lf 1695939)) (node (lf 2056437) (lf 12013830180) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 3391869) (lf 8781532969282489057306) (lf 5838725143)) (node (lf 103915996881045) (lf 1144050657881211000) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 1144008871808729132) (lf 14430036119) (lf 14430036119)) (node (lf 17114816699) (lf 15838666860) (lf 17114816699) (lf 17114816699))) (node (node (lf 999886538786652302) (lf 136352529350776) (lf 1153030364848504874) (lf 999886538786652302)) (node (lf 1548349) (lf 963857192145567774) (lf 1548349) (lf 1548349)) (node (lf 8657838175) (lf 1135012667536048192) (lf 8657838175) (lf 8657838175)) (node (lf 116061638510497148659564608) (lf 8191147077034557440008) (lf 116061638510497148659564608) (lf 116061638510497148659564608)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 13288128524) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 1035926879670681652) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231119024) (lf 1026937273742819412) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104127639725) (lf 140749501890572) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222791) (lf 3293533) (lf 9932455956) (lf 11745222791)) (node (lf 1071961176731410574) (lf 116557561593940) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5302181903) (lf 92366493515816) (lf 5302181903) (lf 5302181903)) (node (lf 8121131093) (lf 129754385449002) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715094446217) (lf 774702708119928856) (lf 792723697592254500) (lf 101715094446217)) (node (lf 1466535) (lf 6641539518842936737816) (lf 1466535) (lf 1466535)) (node (lf 136353804877976) (lf 1135002771931070510) (lf 136353804877976) (lf 136353804877976)) (node (lf 141304224653501) (lf 9126903816) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6644129827) (lf 1116979578335592478) (lf 8781532981377116962864) (lf 6644129827)) (node (lf 106115557187741) (lf 92369446633512) (lf 106115557187741) (lf 106115557187741)) (node (lf 8634112179769926238370) (lf 139646433361992) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564758855778496) (lf 8781541966586139164680) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1105927) (lf 3424567) (lf 6493920524759159963662) (lf 1105927)) (node (lf 26941055131661) (lf 107214866874426) (lf 26941055131661) (lf 26941055131661)) (node (lf 11953940565910645915652) (lf 136349911810160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438324271) (lf 1112485874916261908) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403094675) (lf 3178861) (lf 8781532965983954173972) (lf 10403094675)) (node (lf 11216124835161333678120) (lf 1144031962425442390) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839167571) (lf 7084333445201925619756) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 1071960072789655603) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073901723) (lf 1116976279800709144) (lf 108862657576996) (lf 120409073901723)) (node (lf 8120705081) (lf 8264925054926368129048) (lf 8120705081) (lf 8120705081)) (node (lf 1126021967331868826) (lf 1008905280094470196) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358887647) (lf 7305577260705321746440) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414891845003001860) (lf 107213658914856) (lf 129754989428796) (lf 88255274414891845003001860)) (node (lf 139100905906333) (lf 1135001674567352364) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497435301) (lf 1135033558256975974) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260681) (lf 792714901499052044) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3522881) (lf 882783596853936142) (lf 1122313)) (node (lf 59926403915789) (lf 105562445316160) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466157489704943750) (lf 7084333437505344225310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1144045712428351662) (lf 84665818234906) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 86321931657349) (lf 3391859) (lf 6493992588950267789338) (lf 86321931657349)) (node (lf 417827) (lf 1135032463510175844) (lf 417827) (lf 417827)) (node (lf 16443416773) (lf 9298023798844391161900) (lf 16443416773) (lf 16443416773)) (node (lf 17249018101) (lf 16577511494) (lf 17249018101) (lf 17249018101))) (node (node (lf 4228112411) (lf 107215269888064) (lf 1071953475719790634) (lf 4228112411)) (node (lf 34638710399003) (lf 1008889886931681304) (lf 34638710399003) (lf 34638710399003)) (node (lf 105784551419033653416149022) (lf 1144019866924679232) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808625) (lf 8191093033839028895752) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8412526037914533249156) (lf 94567329038380) (lf 9445795923012080205892) (lf 8412526037914533249156)) (node (lf 8523341855) (lf 864790094971142196) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846534) (lf 9127223304) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3522835) (lf 792723697592205324) (lf 3522835) (lf 3522835)))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 1062939679260966924) (lf 286725)) (node (lf 3154452519) (lf 1135014320024813612) (lf 9445732873716808532038) (lf 3154452519)) (node (lf 12819325103) (lf 864793393506025530) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 1071955126732570632) (lf 1925227) (lf 1925227))) (node (node (lf 9740205152082650513412) (lf 3260741) (lf 8191147080333092323342) (lf 9740205152082650513412)) (node (lf 130304007577765) (lf 1135014321366990912) (lf 130304007577765) (lf 130304007577765)) (node (lf 876623) (lf 864777997390446622) (lf 876623) (lf 876623)) (node (lf 70926084186161) (lf 10335182874) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 99516339626117) (lf 3252619) (lf 999883785980166170) (lf 99516339626117)) (node (lf 1466515) (lf 1135033563021803622) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 1144008871808401452) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523849851) (lf 14899634270) (lf 8523849851) (lf 8523849851))) (node (node (lf 6375596047) (lf 117658214293590) (lf 1071960072789655594) (lf 6375596047)) (node (lf 94905178124558541550665770) (lf 1134990677303492632) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862815) (lf 8412724209487914467392) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023611969) (lf 792708304429465608) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335431) (lf 3195173) (lf 1062946276330831884) (lf 1335431)) (node (lf 26940786647049) (lf 878307492533633076) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268288241712) (lf 1116998271174115392) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68727060930667) (lf 122057803939852) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 147335430619140) (lf 3391829) (lf 7231817312605183361044) (lf 147335430619140)) (node (lf 61026049810447) (lf 136352529055816) (lf 61026049810447) (lf 61026049810447)) (node (lf 1925315) (lf 8264925063722461151272) (lf 1925315) (lf 1925315)) (node (lf 2023603) (lf 1153019921904435236) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 3383707) (lf 9445624763136495632410) (lf 10671546515)) (node (lf 9002857885867424759956) (lf 774704908015599640) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150809) (lf 8264952088618760306734) (lf 14430150809) (lf 14430150809)) (node (lf 8658067579) (lf 17180917879) (lf 8658067579) (lf 8658067579))) (node (node (lf 4362330137) (lf 774706006654812190) (lf 15838576682) (lf 4362330137)) (node (lf 68723570860085) (lf 1134993977985957918) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248821471) (lf 1144030862041055304) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969569) (lf 103363220307976) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 1062971565098647564) (lf 4630618117)) (node (lf 828759099802157192) (lf 1135006071473012788) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 680003) (lf 1008923974744932438) (lf 680003) (lf 680003)) (node (lf 1067481769849749676) (lf 12013649934) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171593) (lf 3318163) (lf 7305703368091958116372) (lf 1171593)) (node (lf 62125695688749) (lf 1135023667417153620) (lf 62125695688749) (lf 62125695688749)) (node (lf 1827023) (lf 9150593959243499175976) (lf 1827023) (lf 1827023)) (node (lf 7852564565) (lf 999895880608145456) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 864774700667502616) (lf 1062939679261016100) (lf 1269787)) (node (lf 1368215) (lf 8264898033328603856920) (lf 1368215) (lf 1368215)) (node (lf 745555) (lf 9371954891426951331886) (lf 745555) (lf 745555)) (node (lf 1139548161054703804) (lf 6051171642093026263048) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351717) (lf 878297596123529256) (lf 122057602613296) (lf 1351717)) (node (lf 139100906021037) (lf 810742501396086828) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745918533) (lf 1135023662652325972) (lf 64328745918533) (lf 64328745918533)) (node (lf 3252619) (lf 9445732839631948070920) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 8781316789903305113614) (lf 1543626759)) (node (lf 33538124898317) (lf 105562444988480) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412670172895966150788) (lf 1144052854287220860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110621361578709332567638062) (lf 1112511163684077588) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1220629) (lf 3162479) (lf 8781541973183208931348) (lf 1220629)) (node (lf 106114751783081) (lf 123158389456992) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 6862999537914772619308) (lf 14698602707) (lf 14698602707)) (node (lf 974951) (lf 13153894451) (lf 974951) (lf 974951))) (node (node (lf 8043618171440365453450) (lf 1144021517937393688) (lf 8781650068370359042084) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 8264952076524132401176) (lf 12416622761) (lf 12416622761)) (node (lf 1567320846489043028) (lf 1144016568389795898) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 140203773386943) (lf 9445399573259522048008) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125905692565667) (lf 1144006673658003496) (lf 8707755023276515573828) (lf 125905692565667)) (node (lf 9298010295745849426076) (lf 95667981189166) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099004218327990436) (lf 2023475) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260685) (lf 1062930883167813644) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548871) (lf 3522841) (lf 107756703268876) (lf 548871)) (node (lf 11745435815) (lf 878307492130979886) (lf 8781713137456840015942) (lf 11745435815)) (node (lf 17114325167) (lf 1026922980091658298) (lf 17114325167) (lf 17114325167)) (node (lf 7449960547) (lf 1153057303420731400) (lf 7449960547) (lf 7449960547))) (node (node (lf 11342520455) (lf 3211591) (lf 7305793436785970806798) (lf 11342520455)) (node (lf 129754184655012) (lf 116561319460936) (lf 129754184655012) (lf 129754184655012)) (node (lf 876635) (lf 1008893185466564638) (lf 876635) (lf 876635)) (node (lf 1657395039200706608) (lf 1071955127940530202) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7305703371390492999706) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 138547794247792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672278) (lf 9150593961442522431532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833403) (lf 1112518865231642718) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218076311) (lf 126454307315814) (lf 1062957271447273514) (lf 122606218076311)) (node (lf 138001528627387) (lf 756691609286148126) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371954918371161194702) (lf 9371954901322555981888) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889525345) (lf 999873890375516168) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1597579) (lf 3408169) (lf 12616957964) (lf 1597579)) (node (lf 10920724715757726105608) (lf 954870335466537012) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 141300197728441) (lf 123155772080200) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930605) (lf 974860) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3424599) (lf 6493992585651732906004) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 139647305891912) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8634058124478226382986) (lf 8265006128515753967656) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1859795) (lf 108856349188138) (lf 1859795) (lf 1859795))) (node (node (lf 1677910025) (lf 3506559) (lf 9445732849527552720922) (lf 1677910025)) (node (lf 93696104730989123072213014) (lf 1008892088639291416) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950549) (lf 7822284274044454305838) (lf 16711950549) (lf 16711950549)) (node (lf 8658067517) (lf 693629111150673928) (lf 8658067517) (lf 8658067517))) (node (node (lf 158333969612824) (lf 878307491057238046) (lf 7231970450385677025328) (lf 158333969612824)) (node (lf 68723839311917) (lf 837761900137103400) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 1135030259721961544) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 107761266884616) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 15972810764) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 864793392365174842) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 1117015863360159840) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1071955127135223822) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3391845) (lf 8781442893991406600212) (lf 1204243)) (node (lf 35737416605737) (lf 1026938372113596502) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714439) (lf 1116985074618597416) (lf 16040714439) (lf 16040714439)) (node (lf 16712114405) (lf 16577331248) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404369013426299748362) (lf 954846693215076376) (lf 96768029491236) (lf 10404369013426299748362)) (node (lf 1515577) (lf 774702703623634968) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 9297996781644673400884) (lf 6376087579) (lf 6376087579)) (node (lf 69826438225983) (lf 78074452492296) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 24741763391493) (lf 878307491728326696) (lf 130853695766576) (lf 24741763391493)) (node (lf 139101174472885) (lf 954857689472204844) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604253569890156580) (lf 1117015860944175200) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3449251) (lf 8781713103371979554824) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3277117) (lf 738668407033200654) (lf 11208302727)) (node (lf 26941055082509) (lf 963875882702389312) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 756691603649003550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773485231) (lf 16577101844) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981044251920580612) (lf 3342703) (lf 8781650059574266019860) (lf 10182981044251920580612)) (node (lf 11879686313) (lf 1135030264486920288) (lf 11879686313) (lf 11879686313)) (node (lf 5704933445) (lf 7084387488397454164012) (lf 5704933445) (lf 5704933445)) (node (lf 2023655) (lf 1062957276212330564) (lf 2023655) (lf 2023655))) (node (node (lf 10537353364) (lf 94568470110252) (lf 140748495257636) (lf 10537353364)) (node (lf 12953526425) (lf 8265006119719660945432) (lf 12953526425) (lf 12953526425)) (node (lf 191323345518676) (lf 963875879145504832) (lf 191323345518676) (lf 191323345518676)) (node (lf 9445881518900173848766) (lf 8191047997842755108872) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125905692598437) (lf 878304193461829676) (lf 8707863109667572662340) (lf 125905692598437)) (node (lf 4362592287) (lf 1026916383021891630) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365639) (lf 792708304630841352) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211535) (lf 792718200033984524) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 129749620178956) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 95666840666158) (lf 140752387571806) (lf 15503515811)) (node (lf 4362592305) (lf 1144016570403504186) (lf 4362592305) (lf 4362592305)) (node (lf 8255266859) (lf 98417296834572) (lf 8255266859) (lf 8255266859))) (node (node (lf 756688309476966532) (lf 3408201) (lf 108861181181966) (lf 756688309476966532)) (node (lf 26941189349415) (lf 123158389325896) (lf 26941189349415) (lf 26941189349415)) (node (lf 1794253) (lf 774711499716657192) (lf 1794253) (lf 1794253)) (node (lf 1007715) (lf 891802890870874148) (lf 1007715) (lf 1007715))) (node (node (lf 1677910035) (lf 3187075) (lf 8781442897289941483546) (lf 1677910035)) (node (lf 103916265447589) (lf 1135043454868357240) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134471) (lf 9371972904725949218860) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 1153057309192093790) (lf 16980598971) (lf 16980598971))) (node (node (lf 122606218043535) (lf 136349911810059) (lf 13288128554) (lf 122606218043535)) (node (lf 9224227824150620029082) (lf 864778000343236638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918370892693662) (lf 9371972915721065496640) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926621089857) (lf 1152996279987814408) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 1062957271447273484) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 1008913530995081268) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595545776) (lf 138548935098440) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13429788193594314407980) (lf 129750358917132) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9961593105864873598986) (lf 3178845) (lf 792714901499232276) (lf 9961593105864873598986)) (node (lf 855780697969049742) (lf 1008922874092453972) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 9298023796645367906344) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1466410) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 107212853936152) (lf 8781713113267584204826) (lf 84122774184073)) (node (lf 1515671) (lf 1144000077460652056) (lf 1515671) (lf 1515671)) (node (lf 136354475983060) (lf 1035923578652524590) (lf 136354475983060) (lf 136354475983060)) (node (lf 141304224768189) (lf 882780298318807048) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1335331) (lf 1008893187278503966) (lf 8191237171017337569328) (lf 1335331)) (node (lf 11658900734477227950124) (lf 963862689703706664) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15772459235) (lf 1144040757645852744) (lf 15772459235) (lf 15772459235)) (node (lf 1157564759124410560) (lf 8191246156226359771144) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 1153052355081388044) (lf 13221666949)) (node (lf 1417261) (lf 954870335869190202) (lf 1417261) (lf 1417261)) (node (lf 46734143692805) (lf 1117018062383415396) (lf 46734143692805) (lf 46734143692805)) (node (lf 62129856897071) (lf 738671706172063764) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570256915) (lf 3424615) (lf 8191237155624174780436) (lf 5570256915)) (node (lf 11215908654132681343016) (lf 1117010368419266646) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714383) (lf 9372062974519473537064) (lf 16040714383) (lf 16040714383)) (node (lf 16980549845) (lf 12616958003) (lf 16980549845) (lf 16980549845))) (node (node (lf 120409073885339) (lf 1035911486507892760) (lf 107763145932836) (lf 120409073885339)) (node (lf 8120639541) (lf 9297933715856727310360) (lf 8120639541) (lf 8120639541)) (node (lf 14967070875) (lf 98963563282484) (lf 14967070875) (lf 14967070875)) (node (lf 115457138711701987074490430) (lf 6051198663690790535176) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88253503491431971867082756) (lf 1026927928699289640) (lf 8707746011679214305340) (lf 88253503491431971867082756)) (node (lf 103915996946589) (lf 1035922482765021228) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 9372063005305799114848) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178761) (lf 693635708220506124) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 8781388847497343172622) (lf 13355835527)) (node (lf 59926672416781) (lf 1026926277485690944) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575865442498) (lf 8264916051025648255006) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1144045712696983726) (lf 1071955127537877012) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86321931657363) (lf 3482023) (lf 140747421515796) (lf 86321931657363)) (node (lf 1466419) (lf 125357412712548) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 8412580083304722071596) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872528070710259515448) (lf 13288128563) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1302559) (lf 102265051504698) (lf 999895880608120874) (lf 1302559)) (node (lf 16711622809) (lf 1008889885857742872) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701855) (lf 105560633049152) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841393) (lf 738665108498317320) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6641602578041397330052) (lf 107213927022636) (lf 130855037943876) (lf 6641602578041397330052)) (node (lf 8523341883) (lf 1135002774078980142) (lf 8523341883) (lf 8523341883)) (node (lf 131407143526599) (lf 999873890375589896) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326223) (lf 1062934181702746124) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 882802288551657484) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1135014320159031342) (lf 130857722298476) (lf 8486285992611741450374)) (node (lf 8657575997) (lf 1008911880117026880) (lf 8657575997) (lf 8657575997)) (node (lf 16040943843) (lf 103366105989132) (lf 16040943843) (lf 16040943843))) (node (node (lf 221195) (lf 3244363) (lf 9445732842930482954254) (lf 221195)) (node (lf 26941189316623) (lf 126456924258376) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794255) (lf 9150359772062875484200) (lf 1794255) (lf 1794255)) (node (lf 2007267) (lf 11006828580) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 9445615755937240875034) (lf 84023517438318590189256710)) (node (lf 134702859460757) (lf 1144052853146370172) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976631495) (lf 9298276000423524368428) (lf 122609976631495) (lf 122609976631495)) (node (lf 16846250171) (lf 15972810803) (lf 16846250171) (lf 16846250171))) (node (node (lf 999903581552459926) (lf 138548935221372) (lf 14898937898) (lf 999903581552459926)) (node (lf 35738222026805) (lf 1008893188419354654) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 1144019866925006912) (lf 794719) (lf 794719)) (node (lf 116061638501487749844697152) (lf 96766150443016) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 2483101701) (lf 3440943) (lf 1062958370958917644) (lf 2483101701)) (node (lf 828759099802173604) (lf 98965375549492) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1153027620096901296) (lf 116558702444628) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 139104127590605) (lf 806225706689396750) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745353871) (lf 3342685) (lf 1062930883167993876) (lf 11745353871)) (node (lf 1071961176664227982) (lf 116561319690324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449862223) (lf 1144006672785145896) (lf 7449862223) (lf 7449862223)) (node (lf 8121131061) (lf 140746078707754) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268876937) (lf 774702703288090648) (lf 882795691481841700) (lf 10268876937)) (node (lf 1466519) (lf 711652308840333336) (lf 1466519) (lf 1466519)) (node (lf 136354475983000) (lf 1144009971320029230) (lf 136354475983000) (lf 136354475983000)) (node (lf 139104664527037) (lf 1062924286097981448) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11208532131) (lf 1134993976845107230) (lf 8191246178216592326704) (lf 11208532131)) (node (lf 139101174472891) (lf 1116985077034582056) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 1135043453861691464) (lf 1876069) (lf 1876069)) (node (lf 1157563659344150720) (lf 9445624753240890982408) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1006706695) (lf 3473719) (lf 7305577264003856629774) (lf 1006706695)) (node (lf 59926672416811) (lf 1116999922454822970) (lf 59926672416811) (lf 59926672416811)) (node (lf 1026937276964839618) (lf 138548935098480) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438291503) (lf 891794094777851924) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 3195245) (lf 9445615752638705991700) (lf 14161191059)) (node (lf 11216124835161333661736) (lf 1144031966183538774) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5704933395) (lf 783720897994670124) (lf 5704933395) (lf 5704933395)) (node (lf 16443416757) (lf 1071960077420576828) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073868947) (lf 1116999920173121560) (lf 8707755005684329529380) (lf 120409073868947)) (node (lf 3825541145) (lf 783709905562746904) (lf 3825541145) (lf 3825541145)) (node (lf 6510305365) (lf 1135006070466281524) (lf 6510305365) (lf 6510305365)) (node (lf 141304358887615) (lf 8191020976244990836744) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414894044026257412) (lf 1116985075893731368) (lf 130854501072956) (lf 88255274414894044026257412)) (node (lf 7084401006900703232156) (lf 1144008873822109740) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134705543946405) (lf 1135043453861691504) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326217) (lf 846758097832804364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134925950983) (lf 3547567) (lf 891790796242894862) (lf 40134925950983)) (node (lf 59927477723149) (lf 107215269527616) (lf 59927477723149) (lf 59927477723149)) (node (lf 40136939708425) (lf 783713204097630238) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372022478413690945710) (lf 792718200235491354) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516339658901) (lf 3424627) (lf 90170288537626) (lf 99516339658901)) (node (lf 417811) (lf 1144039662764933220) (lf 417811) (lf 417811)) (node (lf 14295802005) (lf 9371810775139363586092) (lf 14295802005) (lf 14295802005)) (node (lf 16712114361) (lf 1062958375723958342) (lf 16712114361) (lf 16712114361))) (node (node (lf 6375596059) (lf 10470121544) (lf 882808885621522474) (lf 6375596059)) (node (lf 33539064422427) (lf 9150593950447406153752) (lf 33539064422427) (lf 33539064422427)) (node (lf 105785658228184424664121374) (lf 954868681635692608) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808609) (lf 90169080578056) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8412526040113556504708) (lf 107213927350316) (lf 9445804930211334963268) (lf 8412526040113556504708)) (node (lf 12953575611) (lf 1008905283047260212) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846502) (lf 12013600776) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178773) (lf 846766893925957644) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3375385) (lf 1071946878649925644) (lf 90119)) (node (lf 6912548903) (lf 1144021519279570988) (lf 129755660517446) (lf 6912548903)) (node (lf 12819325087) (lf 102265050955834) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 1152996279987888136) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205152083657170950) (lf 3293509) (lf 96766553096206) (lf 9740205152083657170950)) (node (lf 130304812916909) (lf 1144019867797536832) (lf 130304812916909) (lf 130304812916909)) (node (lf 647179) (lf 1008893184392626206) (lf 647179) (lf 647179)) (node (lf 1657395039200723052) (lf 12013748250) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 6641530511650192507012) (lf 3375481) (lf 1062934181702877210) (lf 6641530511650192507012)) (node (lf 1482805) (lf 1144040762276560998) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 954857686519414828) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615723) (lf 14899142750) (lf 8389615723) (lf 8389615723))) (node (node (lf 6375858207) (lf 123155772432480) (lf 891820483057057834) (lf 6375858207)) (node (lf 94905178124558541550665754) (lf 1143997876692451352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612375) (lf 1008911877164236864) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889590897) (lf 846751500763217928) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1597575) (lf 3227941) (lf 1071953475719790604) (lf 1597575)) (node (lf 31338833158153) (lf 98965375221812) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115691421873) (lf 1135012669683630144) (lf 106115691421873) (lf 106115691421873)) (node (lf 68726792478821) (lf 135804584968204) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1206988890263601156) (lf 3490133) (lf 8191048004439824875540) (lf 1206988890263601156)) (node (lf 61026049777679) (lf 138547794247752) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925339) (lf 783718701655769128) (lf 1925339) (lf 1925339)) (node (lf 2056419) (lf 1153011673151234084) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 3408255) (lf 122056126218266) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 810733705034629144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950551) (lf 810743597954924590) (lf 16711950551) (lf 16711950551)) (node (lf 8389615725) (lf 17181892736) (lf 8389615725) (lf 8389615725))) (node (node (lf 6509813785) (lf 783713205909569566) (lf 15972810794) (lf 6509813785)) (node (lf 68723570860077) (lf 1144001177240715294) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248821471) (lf 1144031961552699464) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 8781496930589865377800) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 1071978764487606284) (lf 2483200005)) (node (lf 32438747504683) (lf 1135014320561684532) (lf 32438747504683) (lf 32438747504683)) (node (lf 811075) (lf 1144031963566293078) (lf 811075) (lf 811075)) (node (lf 1135037413930401964) (lf 9530433550) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1450127) (lf 3342687) (lf 8191147083631627206676) (lf 1450127)) (node (lf 35737416622121) (lf 1144030862913814612) (lf 35737416622121) (lf 35737416622121)) (node (lf 1958095) (lf 9298167911833444024360) (lf 1958095) (lf 1958095)) (node (lf 7852564533) (lf 11811577904) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404224882845061103626) (lf 878307490654584856) (lf 6936768495413189017636) (lf 10404224882845061103626)) (node (lf 2023591) (lf 756688307798474776) (lf 2023591) (lf 2023591)) (node (lf 1007707) (lf 8486529190285791756334) (lf 1007707) (lf 1007707)) (node (lf 1153060609204256956) (lf 639585916695986184) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 29139809902627) (lf 810740301231980584) (lf 8707863098672456384560) (lf 29139809902627)) (node (lf 139100906021021) (lf 837764099160358956) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162274341) (lf 1026943867859796064) (lf 59930162274341) (lf 59930162274341)) (node (lf 3318163) (lf 129751499767816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3440955) (lf 9445399576558056931342) (lf 4764852231)) (node (lf 59927477723179) (lf 107215269199936) (lf 59927477723179) (lf 59927477723179)) (node (lf 1630279) (lf 6346436652957855711262) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332299202606) (lf 9932529684) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801122323) (lf 3211631) (lf 9445624759837960749076) (lf 46732801122323)) (node (lf 11879702697) (lf 1117015862219309152) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 7084360466799689891884) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 13154803780) (lf 974935) (lf 974935))) (node (node (lf 8043618172539877081226) (lf 86871888715806) (lf 9445732855025110859812) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 810731503327019032) (lf 12416622745) (lf 12416622745)) (node (lf 191321466421332) (lf 8412724206189379584058) (lf 191321466421332) (lf 191321466421332)) (node (lf 9445881521099734106334) (lf 693629112224530440) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125906229436579) (lf 1144021519011135528) (lf 8781541999571487998020) (lf 125906229436579)) (node (lf 1564735) (lf 954858788983832622) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 98415417589768) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293453) (lf 1153002877057400844) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3162395) (lf 108856349114380) (lf 286739)) (node (lf 11342766215) (lf 107214061240366) (lf 9445795924111591833670) (lf 11342766215)) (node (lf 17114325151) (lf 102265051283514) (lf 17114325151) (lf 17114325151)) (node (lf 8255299691) (lf 98415820259340) (lf 8255299691) (lf 8255299691))) (node (node (lf 92919001325703) (lf 3227975) (lf 107761669537806) (lf 92919001325703)) (node (lf 129754989985965) (lf 117657073008712) (lf 129754989985965) (lf 129754989985965)) (node (lf 12175328519692063621130) (lf 9150593953745941037086) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1007733) (lf 1112519960179884058) (lf 1007733) (lf 1007733))) (node (node (lf 7822230220957683957892) (lf 3473785) (lf 8191147086930162090010) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 138551552344176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104419007622332438) (lf 9298167914032467279916) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114833147) (lf 1153043558988234803) (lf 17114833147) (lf 17114833147))) (node (node (lf 105014032031887) (lf 126456924700774) (lf 1071964470836232234) (lf 105014032031887)) (node (lf 138001394393243) (lf 774706007795662878) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 1026926275673751616) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889525313) (lf 9127149576) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1335443) (lf 3457321) (lf 1062952873400696844) (lf 1335443)) (node (lf 10920724719606218145800) (lf 963869285632622644) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 141300197728433) (lf 125354795368520) (lf 141300197728433) (lf 141300197728433)) (node (lf 68726792429613) (lf 2023436) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961448981879698046982) (lf 3473751) (lf 7231862348601457147924) (lf 9961448981879698046982)) (node (lf 131403519221903) (lf 139646433034307) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679557) (lf 8412580081105698816040) (lf 1679557) (lf 1679557)) (node (lf 1859763) (lf 108859637678122) (lf 1859763) (lf 1859763))) (node (node (lf 1677893641) (lf 3539327) (lf 129752707727386) (lf 1677893641)) (node (lf 1515699) (lf 85772108431384) (lf 1515699) (lf 1515699)) (node (lf 15101239449) (lf 8265006131814288850990) (lf 15101239449) (lf 15101239449)) (node (lf 8389566573) (lf 738665108095467528) (lf 8389566573) (lf 8389566573))) (node (node (lf 158336117096472) (lf 86870747316254) (lf 103365904662576) (lf 158336117096472)) (node (lf 68723570810925) (lf 864783497901375528) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181475939) (lf 1144037459110920264) (lf 7181475939) (lf 7181475939)) (node (lf 141304224555201) (lf 8707745983091911983112) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 17180917772) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 878307492936286266) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1859779) (lf 1135030261869674592) (lf 1859779) (lf 1859779)) (node (lf 69826572574827) (lf 1153019920428040206) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 3457381) (lf 103364025614356) (lf 1543675923)) (node (lf 62125695672361) (lf 117657073221718) (lf 62125695672361) (lf 62125695672361)) (node (lf 13893165199) (lf 1134999473396514856) (lf 13893165199) (lf 13893165199)) (node (lf 16712114389) (lf 1071953475719815216) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421711769747) (lf 963853892469833752) (lf 8707655926492527198244) (lf 87421711769747)) (node (lf 4362543157) (lf 8264916047727113371672) (lf 4362543157) (lf 4362543157)) (node (lf 6107586587) (lf 864790089333997620) (lf 6107586587) (lf 6107586587)) (node (lf 115457138711704186634747998) (lf 8781289765007005958152) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 55528357437477) (lf 107213658587176) (lf 140749300564016) (lf 55528357437477)) (node (lf 106115557073053) (lf 963864888726962220) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418382180388) (lf 1135030259722092640) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3514795) (lf 9445795890026731372552) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3309885) (lf 7231862345302922264590) (lf 13355786375)) (node (lf 59926672416805) (lf 963877535526600768) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 8264898036627138740254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452463) (lf 1062930883168067604) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981059645284720658) (lf 3375473) (lf 9445732846229017837588) (lf 10182981059645284720658)) (node (lf 12953460909) (lf 1144037459983581280) (lf 12953460909) (lf 12953460909)) (node (lf 7852433477) (lf 9297996777246626889772) (lf 7852433477) (lf 7852433477)) (node (lf 2023639) (lf 1071964475467087940) (lf 2023639) (lf 2023639))) (node (node (lf 12617752730) (lf 107213927710764) (lf 846773490995822634) (lf 12617752730)) (node (lf 16711688377) (lf 864774698855563288) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1008911876090298432) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 84671522357256) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229469349) (lf 864785695783780396) (lf 8781650085962545086532) (lf 125906229469349)) (node (lf 8523358271) (lf 1035923582276649006) (lf 8523358271) (lf 8523358271)) (node (lf 61029808136231) (lf 882780298319126536) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244303) (lf 882790193923571724) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 130849266024460) (lf 1106053)) (node (lf 11745419399) (lf 107214061568046) (lf 8781713150650979549278) (lf 11745419399)) (node (lf 8657575999) (lf 105563585839168) (lf 8657575999) (lf 8657575999)) (node (lf 16040960235) (lf 135800692178956) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3457353) (lf 8707754993589701623822) (lf 1138699)) (node (lf 34637904994347) (lf 125353654517832) (lf 34637904994347) (lf 34637904994347)) (node (lf 1925325) (lf 8264916056523206393896) (lf 1925325) (lf 1925325)) (node (lf 111830139851395718072385586) (lf 999889283538378788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 3219847) (lf 107762474844186) (lf 2080579607)) (node (lf 103916265447573) (lf 1135043458626453624) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038151) (lf 1116987273641852972) (lf 14967038151) (lf 14967038151)) (node (lf 17114816747) (lf 15838576691) (lf 17114816747) (lf 17114816747))) (node (node (lf 122608365592719) (lf 136349911965816) (lf 1062958370958917674) (lf 122608365592719)) (node (lf 1126003273486450842) (lf 86871888166942) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371950412022486253726) (lf 1035933474928508992) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926620958785) (lf 7231916385199915925512) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1071964470836232204) (lf 1089541)) (node (lf 97318121808009) (lf 1026919680415924276) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620231151800) (lf 139648446742600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13429788191944845590572) (lf 135805524606988) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 81605370723245044522893318) (lf 3195229) (lf 882786895388819476) (lf 81605370723245044522893318)) (node (lf 1071961176731410598) (lf 1008922877850550356) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989319) (lf 9371810772940340330536) (lf 6375989319) (lf 6375989319)) (node (lf 8389599349) (lf 974890) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 711652313336627224) (lf 9445795899922336022554) (lf 10268893333)) (node (lf 2023609) (lf 6198817661073102192664) (lf 2023609) (lf 2023609)) (node (lf 123159665344664) (lf 95665028399150) (lf 123159665344664) (lf 123159665344664)) (node (lf 139105067180221) (lf 891787497707765768) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2885984291) (lf 1035914785042776094) (lf 107763951239216) (lf 2885984291)) (node (lf 11658900736126696718380) (lf 1008898685977493544) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 15772475619) (lf 136347495825480) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171569856) (lf 108860778528776) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 6051198666989325418510) (lf 13221798021)) (node (lf 26941055131685) (lf 963872584167505978) (lf 26941055131685) (lf 26941055131685)) (node (lf 11953868501719538221060) (lf 1135032460892930148) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69826572574767) (lf 81367283351572) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82814444134824463330082835) (lf 3457383) (lf 107762072190996) (lf 82814444134824463330082835)) (node (lf 11216124826914795126824) (lf 1135024763170685014) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1843405) (lf 9372080988917983051816) (lf 1843405) (lf 1843405)) (node (lf 16980549813) (lf 12617932860) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008776339) (lf 83572212760600) (lf 8707745998485074772004) (lf 102815008776339)) (node (lf 4362543145) (lf 6641611576436974796824) (lf 4362543145) (lf 4362543145)) (node (lf 14698569883) (lf 1144013269854912564) (lf 14698569883) (lf 14698569883)) (node (lf 141304358985967) (lf 666607514460258312) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88255274414894044227608610) (lf 1035935127954047016) (lf 108864268189756) (lf 88255274414894044227608610)) (node (lf 139100905971885) (lf 94568469889068) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079493) (lf 9372081019704308629600) (lf 134706081079493) (lf 134706081079493)) (node (lf 3211529) (lf 738671705165299724) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 9445471634152094990350) (lf 13355901063)) (node (lf 33538124849165) (lf 1026927930309902400) (lf 33538124849165) (lf 33538124849165)) (node (lf 963883583311200390) (lf 8412490003615593103390) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1076488969238724782) (lf 1153019920830693396) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 99516071190675) (lf 3539313) (lf 8781713109969049321492) (lf 99516071190675)) (node (lf 434227) (lf 1117018065000661092) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 864785693971841068) (lf 14295916741) (lf 14295916741)) (node (lf 1693419988264583224) (lf 13289021510) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2080595991) (lf 107214867234874) (lf 11811553322) (lf 2080595991)) (node (lf 9150449853405299277976) (lf 83570400493592) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364418591) (lf 1116998268757803072) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841377) (lf 6493992579054663139336) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113757855906) (lf 1008900883859898412) (lf 140750642741316) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 1144009973333737518) (lf 4228243487) (lf 4228243487)) (node (lf 127008828350631) (lf 999897532694511624) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391763) (lf 1153006175592333324) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 891809487940616204) (lf 1597573)) (node (lf 1384489) (lf 1144021519413788718) (lf 140753327095916) (lf 1384489)) (node (lf 4362543153) (lf 1026926278626541632) (lf 4362543153) (lf 4362543153)) (node (lf 16846282987) (lf 107764152565772) (lf 16846282987) (lf 16846282987))) (node (node (lf 352267) (lf 3260747) (lf 129751902421006) (lf 352267)) (node (lf 61026184060943) (lf 9329049672) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925327) (lf 9297933724652820332584) (lf 1925327) (lf 1925327)) (node (lf 2007251) (lf 16577232932) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 3441021) (lf 8191246166121964421146) (lf 10268893331)) (node (lf 134702322458773) (lf 1144052856904466556) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 9372062976718496792620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 15973376110) (lf 16846119099) (lf 16846119099))) (node (node (lf 999903581552459918) (lf 138551552606332) (lf 1062971565098647594) (lf 999903581552459918)) (node (lf 35738222026797) (lf 1026907586928869406) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838175) (lf 9298276011418640646208) (lf 8657838175) (lf 8657838175)) (node (lf 141304359002361) (lf 8707655911099364409352) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 1071965570347876364) (lf 4630585349)) (node (lf 792726454291169416) (lf 107214464221236) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1597507) (lf 1117009266290393172) (lf 1597507) (lf 1597507)) (node (lf 139104127590573) (lf 882803942785318926) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892837519) (lf 3162463) (lf 1071938082556952596) (lf 13892837519)) (node (lf 1450033) (lf 1117009265149542484) (lf 1450033) (lf 1450033)) (node (lf 6375989263) (lf 8412724196293774934056) (lf 6375989263) (lf 6375989263)) (node (lf 8389566565) (lf 140746079264810) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 878296495538143256) (lf 891802890870800420) (lf 12416393365)) (node (lf 1564839) (lf 711652311524687896) (lf 1564839) (lf 1564839)) (node (lf 136354475966616) (lf 8486511175887282241582) (lf 136354475966616) (lf 136354475966616)) (node (lf 1153060609606975724) (lf 1071931485486940168) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15235063971) (lf 1135014319085289502) (lf 108863462883376) (lf 15235063971)) (node (lf 103916399665325) (lf 1134999475544096808) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162520133) (lf 1144050653250650184) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162371) (lf 122054918258696) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 8191020979543525720078) (lf 1543577607)) (node (lf 33538124898341) (lf 1135009370007896122) (lf 33538124898341) (lf 33538124898341)) (node (lf 954875284410613892) (lf 139648446742640) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 110621361578709332567834702) (lf 891794098066341908) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10403111059) (lf 3244397) (lf 8191246162823429537812) (lf 10403111059)) (node (lf 97318524526761) (lf 1026943869671735392) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 8264925065921484406828) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040562678857908) (lf 891820490371940420) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6862900449933387776138) (lf 1134990678310223896) (lf 9445624768634053771300) (lf 6862900449933387776138)) (node (lf 8120639529) (lf 9150368770466037219352) (lf 8120639529) (lf 8120639529)) (node (lf 8389402715) (lf 864793387868880954) (lf 8389402715) (lf 8389402715)) (node (lf 140204578824415) (lf 81372987424776) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88255274414894044227608580) (lf 1116999921246863400) (lf 140750105870396) (lf 88255274414894044227608580)) (node (lf 9298023808194401697964) (lf 810743600907714606) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008066820260036) (lf 1144050653250650224) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178765) (lf 891794094777597964) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 9529802766) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 1116998270033264704) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 180324806475844) (lf 8264952079822667284510) (lf 180324806475844) (lf 180324806475844)) (node (lf 70926084202605) (lf 846761396367941658) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108525703317) (lf 3473779) (lf 792718200034115610) (lf 117108525703317)) (node (lf 1482931) (lf 126456924340326) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 1008900880974020652) (lf 16443416725) (lf 16443416725)) (node (lf 17249018041) (lf 1153030364848906310) (lf 17249018041) (lf 17249018041))) (node (node (lf 2080563215) (lf 13087506504) (lf 891816085010481194) (lf 2080563215)) (node (lf 67624059232299) (lf 9298167903037351002136) (lf 67624059232299) (lf 67624059232299)) (node (lf 140202833862875) (lf 9150539929242110165056) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808577) (lf 8707601867903835865096) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8412526040113757855876) (lf 1116987274916986924) (lf 122059079008326) (lf 8412526040113757855876)) (node (lf 12953575599) (lf 98966516400180) (lf 12953575599) (lf 12953575599)) (node (lf 1108012517094375590) (lf 9127780360) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227925) (lf 882795691481792524) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p35801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2844db8a13144625043c2811714924adc4d44a13803200a4374870106d20dd4086836f142629a44a28a6514a303a449d4a13803200a4374870106d20dd408683350662028c050878514a2045c50989b3256e2b1a528c78506ea0cc437489630e1e1dac2c58937835224da468c92511a1284e08b80e9142624ec5564a138e1e1dac2c5893b135d26de05180a12562045c4aa8563150626f43c281a30b162c724aacac30f2229a215dc6cb0d9e1b4415d8a2b145e2914293856314610aee01586d100321b340fd86cf0d962774014802112aa149c2958095021a0aec4db894d929a2ae454581d100fe3df24dbc9b703a2158c57c49b7936e27962b1895e936f03a47aa856300fe2a9a4aac6cf0d9627745598ad712aa158c56549558d9a2b340e886cf156600ac368801903f600a40108533021a253c04a8a8f01d201fc7aa45e986de0dd42f485230a5a250e536894f03562b2a2f4c94306ea0dbc2f4894d156629a429381ab1569250e1b4837506de25045118a2f0a4e06ac51845e9805200641b48375021a17a452b80e91cd517a61b7833306622774050894312aa29b44db85e9040a284c15e866f159e1e0c56d495593ba295c074802900320da41ba810d06de008404a89e5003200841ba80950a4e27744a18a5701d200a41b4810d066a0ccc19886e90942028c050802d15361a9c2ff928f034606ac5498f431369250e4a1802900320da41ba810d066a0cc405180a114a2068c4aa4a9b8a4e295c54d81ab15de1e0c5714a9b86620cbc0518399003200841ba80950a4e0da437e86e913ba00ac3b4876b0cde144c35985b303f60aec3cc8a59142a08142f44a5786ea0dbc4a2894f0a4e25443cc8956928700a400c836906ea04341b78331065e028c10392c90bd2250c4dbc331065e028c52b83990e361c5456d877915ad2556010801912aa26dc074809515363d0e03f8f4294a300a400c836906ea04340108a5112aa03a404a893b15352946014801906d20dd4086836f06620cbc0518207259217a496589438a4e29444a192b10e2a0e62528c0e914a14b2e19a8331065e12a425080a30142295c1cc871b0332165a528c37506620cbc05180210032149c04a893b152629443c283990e362ab2964c37506de008400c894501d202544f2ca65127701fc7af45e98d920bdc1ba86fd06de0d3424c802d00320fa41ce832d10ae1f4c425830f061a03a40e281cb03a2253c49d89530a4e117c958863f0bd127764ee89d90dd24b244e985a32596272c1b787010d361b2c94989e10eea2792965c6e90f1e1e0c4f089e50d961c3c38083310ed54b2637487990f1a272c4f0836f258f1b2c38048f391ea23ca08fc11f0ed54b161e9816ea5871aac1a552c18e1e1aca08fc4a90942028c050802d0056008400c858f023e066295dc6db064d3d4e375894525761e3c17992bf12bd3d0e05180a11e863d740c48f528577126400c802d08c2254455a8adf14622a4c22981d105754afe387873f050e1d0295eca7f0f322b9a95dc9450f1e1e0c4af89630e1e10343b552b98f9e202a95bc58b034548ce1809232a56b0c04375871b0d650c8e17f8322864f0bfc19352b3863607ea958c95112be1e444a252af80420064956c13d01294a9e95392ad22f209ec80452ad84c2098c812516f84fa45ba955c3f1048e4aa6385838585f20e12919c71b24654a9e8a78ffb227709a489d52a591a2249441552a384d2182c31a52a1924a22a294fc70f0ed10aee03f8f7885730ae419f82baa53b06f410e480191d220023a3c30107261a8c1a5432185fe0c823a1c7470d361d0a94dc6a70bc14926180839090eb0cb492888748bc71bb410a85b90bf910f62f1869d0bd110e621e83310871001e00680070002150c24780ab2492226294ccd8d1ba21e546ea52979b3237743bc8ddea52b1b642ef52938f52100c3b5529186e2090a218c43108560d2a947c51708ed237e46f8883920a220a946c33f086914463738510a5170ab4944c32d107a243442d4479889611e2943cb1915ce1e1453f483f91ea20fa942c75b0b4e19e4253858c848b0844300423f847e0ccc122411f8242047c2c784a900694a0e10c85b30bf94a06021826d014e49fe16b927d8fc2245c421424d813e0932418c91510611f1605387e30f8a220c22c527b86c610da93cc7e524ef23a445c52758882171c22c52738882171c0258458a4e308541098676906b1b4c35947c78f8e20d2937c617095920a64628828a4db1544359526b8c2e1912419c917106549a614f80b2a4cf02cc91fd23f106549962aa84ac904f010c41380a6a4c71cc431b40a78132029a930c4c70ced497e025822508fa018c042525d8c220a6c12640b3813602ca92dc36d087522ae28686971156496648e88fa9117245444552578d0218ca92ac60b0c65494e196884b24a3249442b524f8a8615f2926c12f035d492e4189249922a1f7a923c067016548e6207870f247149163ef87eb922a1faa921c915101d4906408923f922e1fb291ec8e1118a1f9a413c1d90fc62414413523b89b6143291cc6eb0b0a1e843b5523781ea03ec01a52358dda08441a5523388120e62918c4d5018148be375866f0432180a916c2110bf948ae2d685c8a4530bb41485227869e0e7421252258b5a17c26a4c2d1058635220f5c1e103d600d2379c6e10de5) (ReplayFast.packedGroup 6 0x27be4e5879513b1215e08b83610dc2028c42b86d30e821cfc31f82f313de1e5452c8a1513f60be410282c7048e4a2c87f818922e927be1cd89ef10a625e41ec8a2290af1b845498795149a282c42b8a7495271b8452c8a1515e6215e17c82050d72215a541c9ab0f2a26e2522c6eb0b464a4a518c925120d067e0cf809713c327843c5878714f527865868795150520f61af86e1157120be54b822e857723d4417419f812e067c15d8a030f0e27ea15dc403012e0aec52280a105d21f3621d833305690aee2018a93012e0aec1b086eb02e21b8454f8787058a2be44f08a3105f2091c1f88205065a216c3e6883d055619342d1876c953f05c415d8acf13b226e408b82c1040a05c456784031526025c1b086eb0dc2008400c80950b461db457c89b9153e193417c824707e201fc7c6818525152b3e05180a10b0a047a549c0a306021c6c1cc42bb8576025a0cfc19f079e025c4afc99d0f0e264242bc32d10ae1f4c48386f6833f025c15d819f13c21e1c4ec42bb92be1e1c4ab419f812e100c549927b148a08140cf8119022e28c43c38acf057626e2549c0a105c20ad41998434948b28543c38a1a833f0d7c4a086e101462be417c83f1065a215c3e9890702de26441af86e10f0e291435e86f682e3025c0cf817115d627dc566870f15262afe538879515c52a4e1e887430e821b5c1778a9282e3025c3c9877d1622025c0b88aea9463046408b8ad7057626f20b8d0a9012e1e4c0cf80a313f60f4458a81711321067e04b8adb157e067c543879715dd067e04b8adb033e1c3c85489d314e24a1c51886d70e820f644c3487990f2242e486890aa50f0ea442950a99482025a56dc09715b62bae5758ae30f122c32575c7870f262baa57cca5f0f0e296256dc09715b60e6c1e68af91ea7214c518879314792be604b8adb07a625a256dc25515b61e4c3c4877d15f13d0e8a6915104e2400a58ac02900321c3c3a086d50dae043257cc4ab09322c4458687430e1e191456fc6d30e812b6e051816f130d2b1e5638acd95de1dec5714acb834a26d2563c7930efa2c42561c1a713552afe3be877f14e1277617b83550d7a27724a0c0a30602250255cc22f0dee2a5e41788f5121d2a4e0158019151f0a2c31f81fa95170bfc1b1832494831e4c4ffc79714f52776187884d12c71f2c48486f6914f28c4429c35f0dc20bdc35e81cb10131bdc1868455927624220cfc19f15d61e2c538419f8f121e5c541419b881e066208fc19b0682067a04bc11f01462a2c04b811f12c629044ee80a30056006455192af08aa20240b780ff07b6256c4ff81f500fe072c7be4809823e265a22aca410052006458a86c308aa041c2978ae70f1a2c2222ac0e506a20bdc05180a102de03fc1cd895b061e01fc42687cb101204cc0898119022e2b4c4dd852103320aec2009286812f047c4b18a4113ba0d4400c8aa314822afc36482f70146028404b8029151e0394086810f255e04dc095816f07360c3c42987cf114e2a4c54b84551e9a3dbc79d8179014a168455ac1af155b1f84553c91710392a5e55184a1093211f426c84a10146028401680210a52168c23b819b23fe4254890818913752a4e27a84db0b422b4c2948ae6951f028c545c16d132d2946353873e8577103c15d4963823e258c4cb49e58dae1d024b1c0a302de0f641e58955962a29fc3c78b0890f71f4443d4953880610ea4a4c5b30bbd25061fe83908577028c0508129256d047e374811f03460aec367852d0e02254c51842bb823e0aec4ee8941034628c437489490e02254e1b78a230f3228f24a4c6cb148a1e3451e48af915e235e47a88d69283068c5158503094212640168021003214cc04a847708be2504513807f12c628ec4a68949146d253637486cd13660ccc380494988a63eb20d1c6e90da20da4380411f8dd2277424c802d005600a40108019060e068c38086cd0d9e11940fd811f0a66043404a894d1292254c5288a96929307445598a8f1291047e015830700321ba40d187010d9a07ec36786cb13ba2a4c08f8ac30f1a2aea08fc9dd05761ba40d187010d6a1b3436586cf00560c1c00c81fb1526255424c802d08ca1a6c08f8af90f1a2bca08fc5030dd2074455989e5154e1ddc5568403023d27960e8835113ca0bdc373811901d20c44425859b0fa62a2a549c499005a00642328a9292ab00b424c801908ca2554549cab515be07445598a92951f03a48584955951e00b424c801908ca1e444aa8af903a22a9c559c45322a92a6e48e8808951f29a45388563150523e63e988f90d2d2a2e454923a94af4a844034a13927620224dbc33306621da435385fc8347068c29689ae936716cc2ff49af8942126426c496388d23eda0d1c2bb0a06008400c8375012a1bf41b789dd060e0284014810d0a6e068c4a285a30196255c3c18f5312c5253e43b893b923a21320d1c1a3127629a24a1c71b0ed524ee19a8331014602840d281991365068e19a833101460284074893b0b46068c4d790e920c2062485445e98fa6215c19642bb8dd22774014802100320aec380837506d217a42968527021a2acc517894f151e025452845e98dd20aec38085e906ea0dbc4ee8021003202544db8523128526de374870106d20dd40148019021a26dc5188ab512a2294454949b78dd21c041ba853706d20dbc19a83310146)) (q (ReplayFast.packedGroup 6 0x127c253858e92871bac20489428ed71bac3b549b981b600d24dac05108c526be38286e30eea195c3a849a585fe03f41b3832487230c041c8495593c225524bac1b7104d228e451848e8723101c1c84967880610d23ecc9050fb10c3e187899692a725d41d3896c92a30ad410c86728f9b259c3e689af0f5e25423e6c9af134a26d44b384ab0942169c3e689b912a619e24d2c9b50142259c4d282b9143626bc2d38b0d087226e44ce843b079e0eec2018a0314be2c74123865722f526d64d280a30142047c4de49239462248a4b3c967135d26ae3f688dd922e23720b8c77102e1259e5058a4912ce29248e789bb095212842c98a41136a26ac3c289c0949316a44d7494f929e257a4ddc9af159e26944dd87a10b4e26f652089bc937726bc5678967934a254452489bc92a305c48e740ff81fe05b24a2c16d12cd24de49b895114e124de4dd8937128926ee0d58ac2934b26bc52489a493730dac1b680190042028404a80ca934b26948e78a0b14b226ac4dc87750f0e27044dd840306de10ea3e6c0a107fe1f324d2ca0b14b226944d585a71481269650580a30b4e29044b3816f13721c8c2558499079e2694323862d23950e1e17c83869417028c0508a0a94cb0cd4198819894b316a48e7878f0ef229645678b1094b316a48e7878f149226e2526c925124529262d18a4181460284520910f02f24212520c0a3014205f40c29068947b15340c48148946f0d0421d4a2381a205224fbc8a9014d27663f68881922e22024d9c1491343490c3ef4985814a115c454c7e910e62222453c3cd020d218e44789050fdd213e486884e909b03a44af4807924a218a37cc6e10df11f4e08d89ca88cb08442ff417182e211943e98a7b100e14b42978b0912ae1dfc5889239034a26e2403c0a3100e05b4403846502e21f4c53d80e51576028c0b787cf07b214cc51e8b09069e1b24426480788ca26423e9c8071321119604b846506d61f4c20182f108751f4e04b846513ee201c4cb877b134111964538171012e12640168029003227dc53f86e10ef62a1c375870f247226ac4d9869d0d6a1b5436b86d314d2288c2328a7506aa1bdc48387d3115226143b589d9067e17fc23389dd14da14a45328945021a114c4f7c0e921ad277608d84db0a1d26162b78581130a29b24d9c70f13ee29fc37080a30e820e6c4bc816d07b203944ee8a2292b711544af48a782e2025c3ca88a70dd627bc51b8211146e1c3c37584a1005a008456789bb136611dc29481a512b526ce2ff89b30d3a265c2558499014605bc39f8a3b87b6191251bc9d90b02161401084a108f2028c0508aa316022b4c4dd8469224205e484a49d98e1e1bac25584a113b128ae1ed816e914f1e0c3ca809713ee2c620b8c09702e227dc453417182e20f4c4c8809706d628ac369819f02e20f4c4c38793132d28ae0b8809707a200641e6802b03fa0dac51582f1047928be37492c6945712ac250833f068e08341088677253e2b1c9638b0916321e045734a27867e10ea404c2f70d7a202250ac5170b1d2546565895094130dc4049814293ff100421d49fb86d6254a404c6e106aa20220b8c09702e227de37489ef86e64b1a4ecc76b10ae258e2068676914f229c57189ff1611229e95e89630f2629c20b8c09713b205c45738781114e2c620b8c097158e258c3c9817114e1276604b8ae316121e5c563817114f5274e201843692c71e543cb8ae2914f2c240b892bc8e031ba41b98700833f1ba4380417186d6100c1788434812f025c0b88a41114d05c604b88a70efa1e4c4b1819f02e20db44ec8b11080610dc1cd83d1079a3d4c4fd49cb8dc21aec91d86f7146222a2453c963033e05c404b89d313962b341b68403086e0e6c1e883cd114e27da4e5c097033e2afa4e3c22b13530cb4928882a930b046c91d4963812e067c575430f930e1e244ce419f82e2025c051819f061e05b23e5c20510790c3e05180a10b46047c294852f01ca03f409e830f0d761af4515430f930a1b843e589c712c60bdc051830e8f9726142508021005a11dc37080a1109a26a45158a27145e046c26d86f7120e24243e987cb1152229491d850f09ea15dc23e846908a6292451d8a370b6648bc5048205107a215615f80ca909b0bdc37080a30dee24243e5830f909a0c3c1cd816e8fa31f4442a498586be0d544e3495f85ee0c3a0cfc09702e214bc4c086bb0a5226144b4835f0dc225f437b89070fa622a40cf895e931b01ec0a148578dd61c3c3b3450b923a22920cfc4db0dc2067c234898d0dda142c4b3811b247615bc2bb89a10e1e4a4c4bc87951321142e05180a1023e04842c28199134210043bf8978833f028c050850f0a16046c2b7811f12cd05c604b819f02e2215c58e87871621215e04b81710ef61dcc5864171812e067c0b8880713421dec4c8480b85fe0f341b186d70649201e05192c48d271bb44d94171833e05c404b885701ca1f3c34987950efe2c42349ca87128a1a4c4e547cf814600a400c8109021a0f640b7469386c21b8405180a10a422994536807f023204cc403880b0fa61f3c45489110dee1a4c286856f0aee047c4d5485790ae27ba505c5a3023d215e051816d0efe26820cfc09702e2067c2d1885693df028c0b6897890af1c3c37592930ed61d9c1f38409081e10343268a8313de215c4a2879512ad) (q (ReplayFast.packedGroup 6 0x10405345dd891a15a22eac5d50bba1aca984c4f108b54bf636685b30bc14af692185490292004442c529f8a9203440a6528f81b60582942c039014902ae2a680aaa4bb0174058523b84ea2a4a913c4cd08ed489602e80b295cf133c03a80c095c7182c14c824e94bf164c51ec71b08120e4a4f0c29f248d27760c488ff138f002405849c18c0e0a7c33249858166002c12649338072271a492c0991309247604e8a5e923702644e047c5808a1f12055c0410155245e13992d2922b1344942490d88824bf2482c4d52579240e2688ae692031b9c4ee48ff813a28f247ec6e513c123ee265928e8497027c1254251813e094247ac6e5244917ce37285f28be31b942f844578882115a129c09f04a5093e04f824e91d3027c92e445b8882116a22cc44108b10e2617c83888a1b1b9c28648c98dce48ea37ac6e10de91bde37086f68a1f1b9c28747538dc61d4a3aac6e30ea91d3e371874e8ea31b8c3a84473888611ca0a3c09d028d053604e814c829702740a5446b888611aa238c44308e111be221846e829302740a440b5813602d2189c2f706250c2e17b830a861b0bdc186431185ee0c42057c09b015d02de04d80b68163026c058446d888611b244dc3e9244d029604c80a481530264054487d86022b8a3fbc87d0fed21ae43e886a901b21f44064873921a226a3fdc90d0ff51f2643987c890e321cc438483790e620da40cc8731031200e43988028feb21cc3fa485d922e217200ac9170029209648b882481af232406b48b1919222c2467c8f5119d20e647a8838912f23d444b48e5923a23ea3e0c91d0f81233648e891a918b24744664865923a219241dc925107522fe462893290df2314437411d91d204723e1c9050f85223e482888e90b3245442c47bf922a1efa450c91511c9227e48a88be8d2f240c34b489d92021a5a44dc8fd0d2d226647f8696891f227c247485f913a123a42ec89b091d216e450848e90b32264247432d90be0cb2402c85d06591fee42d832c8ff32164196411d900a047206bc7f901ad1fde3fd80d68f831fdc06b40158f8200523e4c7c900291f0e3e180148f7f1efc00a52938146028408f52478976026c92349b5889226d24d7c3f9135d11963768464a5071bac94f459588921652918c6eb252548b63769282848b1bb412241638146058a0afc0a302bd0596051816482cf028c0b3447b889611ea23ac44b08e929ee05092308183028406047678dd61d9a1ccc30107310e5e18083968edf1bac3b747698dd61da20b0c0a302c113a622684e888bf112422f476d8dd61db2071c30501c50c9617f83248bff1bb42ff46038dda180a2fdc6ed0bf526ce376922c8bfb1bb42fe46018dda180223bc44b08ed16ee22785ba88bb112422e44638892118a230c44908c1070e18181c28a3f1bbc28f46a58d4a29ea04bc771012d230e47488c28157026406889b301554c1e44087d6a60b13342564a1589962852475c8c511d54c0e3a58664838f071c0755301855e19da97fc05303f14bf6022827b0b8e1f12036c06b00da0d2a97dc6070cc9271e536808306ba271a952d2a50455237e46f8632a5f313ac97c47dd90e61f7297cc503025614da97bc7310ad149660318a6c83ff0cb434b925910b107de0ff801d03ed4bd636987448317062c1a5480f901e2454979c81b03614bc65208636a5df1f1c40b4861865a21f44304811922e2042976c02f02194bae1b58432a5d324a4973c90b0de54b962b48aa7836622de55388b6a5c70a3c0ff52e1889212bc22f52d384ea4b4a96fc7d70fc3245c3f052dd83da08fa96dc27504b6460a96cc5a309b14b5e224805708c14b5621191dea5a709748054a9f81462a7a45cc8b911d22212968c7190ed54b3e3988634a59b250c33c52cb99a6331c3be8cd6a59343c427891f2a58f49f416c52c58e860a3c68c52bd8eba0acc33c43958602101c1ca52b789061cb4958c5a10ad14abe1808394a51701ec065528788320b6246ac90d11a921264398848a153005c85444df89be1aca47dc8fb0d2d494601281f8a15300940fa4487890e02a2563c75f0d6502263dc8ac70cf1021e0448001010d42163f28821036541a607887ff920a1ffa7a9c80f122a21fa456c90d11592c7610682b687270c041c94b19901e245440d4ab98eb62ae2411c87310452c5630f861d0d652c4620c81b0961b005c012828f03f12c261b1843296031124028846095f307ec18c834a95370a3c5e448a595362292579c03109592bbe095810895d71a74353874495cf1d6c33c4ae38e2a0e4a56dc44f0d652b5e1b6843295a7166c2b44acd86d610d2565c3190219288e243848314452b1e149841305b12b0e275810c90db23a443647e990e61fa2410c8e910412afe42182d89577245c45b4ab98b4a164a551c42305b12a7e06d855502c12a4e01c80a6950f1bbc3758596950712542488a7f8dde1bac2c64a7b86761abc2fe49b78dd61bfc4db4a7584720252538c30703f529b601c808494d304241e5810c94bf280c06889b2902b23a440a47398e6a1ce43594a598dfe14f250dca1b014d292631a8a41937a22ea518c305060600d250dd23d0c69282e11281d491c323144708634908f23144234985808a2612501c099008202924f0c2072449270602080ab247a18ca4dec8c511c1165602b84628b23165424e85909377) (ReplayFast.packedGroup 6 0x1f7c3f187e510b2220c93b932f08b51ff609780d101da1ff43f5924327f952961349142a94750948a154a1812a14ac23b4a138622284c099549f840e08b2a4ec1a303e9192e35c86f28c87190c24b864aa93708642fe549980fe20f2918c5812461525e106823ca92b15540b14a31806a28c4109834aa9271c4438984ac87f30fe43a85491802e00940fe548f8536093aa46c70f0f421cfaa45c6bd0ded52263868386a90f0f2c21b54858d820d641d5884ca90712bc580548187b22692a3fc6170c8d51f6387876aa54b12c426c4ad38a862b4a93ac7e30fc2220c93a92a508b151ee021947984f6029aa3bc001014920b6432882ca8eb103c3b7547389d24e42a38c067016151be30287230c8d51b62749392a8d706e4104824ca54b018c3eb888d01060214237835d254951a630b8640a8cf4c5c47e543380c6150ca19546586a20744186822b28c70aec428540fa81e4a3a462c22b118a1722a30c4a70c892316462882ca75300ec9d4533789a24cda9c8c64b0c8a1c449c8535f813209840db935ea8bf1f0c3f1545d82f202c23e0c7c10ff1516e3ad859092eb09844ba545980c64de601c9378a8af06dc0ec545589a6163aa29c54910b921063f5884094eb04ec53a5451897e061405a544f8fd650daa26c0230129512e2aa81a094e316f45384ae384ba017457182990f8e1fcc057544984ba12ec93349d9807e12ec23e925d13b2116254fc191153d50be36d942ea4bf11f401f925ea7c30a4c9f05447a71615ea957c715255d5116095810ca88700d407c81fca6774cec22c531f8046043292fd25f0b8e4c7aa20c009010150fe2d986b2a87b154c2a89404a877012c2e3845aa873182c42c543780ce12ec05854358a3611da577c03f08ae2bbc04154338a8e151401f847d08da020c08c943295df13ac577543388ae1164236846f09de16b44555431918e1fd49dd542f83e20c8aa16c60b10b950ae26886170eb619caa14c57b0a0611daa13c29f01695096305825d0499508e14c94218c160932a0fc06f283b112c47d5269898249a2a0dc7290b4215b2a0cc3550de9505e1529246a82b221444488010fba505407653078092018c23e9306a82b0024041541381a24f62204c71b08121da2a08c05d00924c1e9d4930726cd503e2038164a6cf01249b3540d919a1ccaa05c0790bfa11d2a04c1850b3a4f0aa03c5590aae50162e885d70d65500e46e9256a8034d0c9dd87f511794ffe47587f2a7fb017451153fb82f249720e1c2150b72070a9fcc5c724ad4fae0ba928ea4af181c92b414180a211242598b0108be17449a493eb268d04e60a0813906954fde3f08a02a7eb1b4c2f053f3897a21629f8c3670649200e40188bca7df114c53b53ed805e03340fd830701d50ac615882b3069506560ca819706954d0e2ce9342a7d7156425653e9858e325a9f3c4ad02ca1c741c953e58fae4f8e3f09284a7c305d406053df83ce00d29eec86b0d2d4f6e198819ca7b305f42a68148838f071c3df5379a6f24ea2565c13f15954f5e2378471096e14329eac61104994f4e03880730695062e0c7818aa7a34e4c25652a5840e4a9447e53cf8a9205e40a48b19035d4cc62a48179266205229e6c02503f54f2e2f4882b045d499658a9264a79304fc09b834aa78f182c1348251249602a29e2c05306454e9e22593a6a7874eec0d793c190421fc2956c04d25594efe03c834aa77712fc9dd4a2382f2288c05853bd81a203b29ddc18501614ee628984e8a76f019c25d8179276b02c49d9d24501494ec615280b4a75f185c932c0a324c94eb602e8082a7574e5c05253a9825e020a0ffc381070607fa9d3c61726094e964549308a74720043f253a184da029a9cfd395248d4e761b5823c831312fc0c480b4a737041c36e8108a733029c9cbc8a908b14e563f687e1014d4e4e30d93918c321aca9c7c46f052617ac33b53158c2206dc98a538d8132096c3088a930fd2228a9c5c85d11814e2622484b309594e1e10f8084a70312cc9c0538581ba13a29c1c02f03f14e062ed92d6a5ff4bfc192411188de218c923410b8222006c085537f84da089454992df14d94df62ab86b2a6f7101443e5379a5be02929bbc617050a19129bac26d24be4b7c549537389e224929b8c7d901054d4e3ef87eb26a54dbe27880ec930b1f9c3ef87c70fd626129b6c00b01654dae02181b7014e4da692588e8a6cf13c422b5365a6a64d8e3f693618fc202a29afc7bf26bb1f7c053535b8e1e1dba9acc4090e361dba9abc5b30bf94d562e488cf11314d4e14c9246a6a34894242824ca69f1e7c3a0534d89820a94912534b8922127c322480591ae201298cc4c126314d2630d8619268f13dc27d86b2a68b15240a653438a86159a9a0c889267f1fa4052533d8fbe029299dc88b10fd4ce636a8740a65b4cb499a53378eb6163299ac0d102910e5638f8394a6671fac0585331902a1fc4058532f8c4e15aa996cf5326114cae0db824ca4cb134493253298db21782993c06f00694c9639486850c694c8e28b8474a64320cc04d860b05322174009824ca63f4c1c22c52678532499c571531d88fa115a41bc83704994c6e45a8566906f20dc451531980ba49a298bc8e511a54c56152824c88e7140c23953138a86228a988c4cf00ea0a4c060530f837a00d2986c549029524be435892ea617)))) (q (q (ReplayFast.packedGroup 6 0x81c2d685f2aa6b060c92e553389aa01d42fa847895e7028c2ac838f15e554a625d9528a5af12bc96b553184b6029aa97c6070c1e4d529c7c0670fd6222c9c780b2891f0274305826706fa123c42d88150f8e053400794a8aa5b16742a192f6aa57011422b5317895e1172304c5ad0c124c5c47a54298a86227c3f5859d2776061402d9428aa53222c3f58067296a02c428194cca8d751ac47a446f80c611baa93c275014d549622b952391721592a90c5692a3f4cfc45e551d8d5a1a74a8e84af0a015476356869d0b661184280551b81c213a2a8cc4b12a2f169c26c551593420292a89c07528395446a6180a8aa1f046c46453bf80ee4efa9e2c10b01b61b441b493c50211543626184c50a3d364602e93789aff35fc2298d90959b0bc4566550b80c611f4041550980c217a2a83c79319ed541625c846caa0700bc00e810ca5db014c97681fcaa0308aca7fca970ded53f628b8534a9f70c4449d8909291553e620094f2a60b112c98254f780ea133c23b54f5982e30642298c1ea9e70db421b54f188a647caa77c1cf03a20eda579caf302c953b600b93cca9d7115418854e985de10e2a73c053021a539601781faa9c710e41bb54e1897652d2a6fcb2b17f603a460c54dd84ee029aa6dc6d50e7d5366839908f0b8e427aa6acbc7178a0e745e4501ba036469413e9180a03709a413291da99db0994138916f22f109ae67694d504d533b6676916f203633be133900899db40bc8124ceb99da33ec675839d19dd33b6a6c8ced074a339aa6cc3a1075633928b7c26922dd454e0819152a9af011405354d584ea40baa69c5c72065277692187eb097e2772a68c05d00ce3cda9d5c0452755532e3f280a6a2a71b74193427984f2406a8a3c27d04f6451a817d02f236209dc8a7502f84e209b48a9426ba94a40bc1359004a983400c2e3904aa9771f4434b40b780ce12ec05b54a584ea09bc1398ffc96ab2d545a9862916a1528e25384950c814cce35e9418a483242c4784efd900e2462725c04513ee115a6b3c4a7093a2ff637686eb0ce523fe033805d1f31225602e808484f309e47fd487780ee11e2433c053020d1f1622087c48313062492088fe8e9f392c9238efc8c4b01b404a455f8896507c47d80750195157626384d88113022425791548627017499987de811352943f292770c4a02242cc85a30ad2150c8b04089811252943ef92430fce1f1c2589169092e125424883130b4216742ae916d22c2157c87e874f22d61d6c48193370b260a4c205851902ea06640a482af001e528c8a6474f8b3a4584044855d294a1f7c8018099096245a422084930c0e532c42c455f862616748b085a122da1254248874f0abe41cc0c885930b1e1d6c28b916b0972456a3a7c3130b3a45842d0916d01121574a5287df0fd6400c04c84b122d2110442c874f0c0e1d6c8b5455f89761304a5d43138c4a022427890b109da13bc80194a50fca49dc41087df0fd61f9c43789bd08a212c421e9169092a3a7474c85690abe120c24685430a92151c8b090fd01b61d3c43b85bf0c5621cc34b88670fa20c4c6ac8379112a059c8b581750eb606c420e916c862742c406d9151062605a45fe8bd1077e059244ad0fd06f222540b381750322530244ac3f1112935661da83b3069e0c4244ad0fd06f20e240b382a5032241ca43bcc490c6e05a413e91508c4b022427684f109de52943f387c708a212c421e91691d3a3a642b187290e621c9c8b691510b52157c31286290c5a312468483cf07aa0f0c6c28d591ace0c4c1f4884b1276201c47c8877070a06ec44d82cb0499157e6e384531b51022674e84b122d2400c02294a50fc6220c22d85bf0b8a02242a38e990a8a2394469854921fa123424187e524ee4d0c8b087d90fbe222c3f587e711d6168c2af916b0e9e1d2444a86290cbe199410485f328663df4064914d1382031483948958abe45ac80194a5011212343f389bd096245a4a38914d112a533e0639072a8e309d43408634912b157c8b59003294a1f9493b934322c2168c74e84b122d201143f1888308b616fc2e280890a8e3a642a288e5112a120c22089250fb21f7c44587eb092a1244a38915b0902145c92e94cd82ea163aa38c4831d3a3a64a1992471efa0a7c064914c8e9f125424885930b1a05d40c8851720e651c48ad455fa00652943f29277268645842d18e9d096245a402287e31106116c2e28e990112151c2df854510e624a43ef87eb092e1254248855f0ada16848b6875b266e240c2c98517052602f48ad924720e5157e326854722c21ca4314855f22da1d3c3ad8dd08113400ca5287e524ee4d0c8b08441008a1f8c441845b0fce211c3ef8099096245a424b84930922159c2b585990b421c8c39886270c5e18a48b6915110b2532c8b5875b01121ee4217914ca997130425c907322b601d447d54a5a006011425894a522d153264e38148a98f15240a454c59406530e93c8566a97745aca5d915aa85b027ca1654c1816a41caa5fc52308ed52f6033846ea94b529405354bb8a2e4cdaa5cc275015152de3a5857c91db1fa447654b580ce11b299ac549266952ce45c856a90e321c445e54b18072017491280b114da020c1fb81170582081449954af827652b618b8106a957096c12554a98c160942a53c06308d94ff602280a4a65f110402284f1014a) (ReplayFast.packedGroup 6 0x55c60d29570aa7709f4a9d4a1386a6284a9afc04326bd4cb6024932ca4cf0974933532184ba4c8295ec09d2579573635f95ccaa930964aa454a180de5282a24c06728914dae12d936a93831a044e0560f8092583ab06c03b2c19282e01e8a0aa96b12eca5a445586aa1152addc7872b7512260098488a9fb168ca7e47fd80761ff2676c39b19d9451e13a9146a2df09d48b754af809a52baa43c363290d56d61b99496a6e711049b940d785fa035a3fbc2fd0fed4c260249308aa830134aa055b386aa56d2ad6c3ef2b5952f625d94bcab3f0fd4acf5519898a5462a45c355291552261fa9488a77315449dc48df91be1162a5bc4d3032e103406054ab879a56ca8a9c36722a5520636b9480a7431b3438052ff893e191a6f2c0451bc93c7697f81f69de718447614ec5a4960942761c2f905f609941284e9582420682741c3630875398634086629bcb4e8413687e71052584a3e1c8db0c6d0bd62a1857a84930bd478e84c10882026c6f2961b1cc23a0c3e182490882026c9fe87e70fbe1f94a2f88290f8e49dc02d8067255a3bcc10f80c9098652ac7628e9504da5822730c2490882026ca0f93fd0fce517c3e3806701923b0a3e1d0690492110404d94b71cc2507c3e18e5ca96f0bd478e8ef58982110404d8de58a864ff42ce81850fbe1fac44f885911f702d432d857c8f93166ca5b42f5813609243e4961b20d21104a2f93fd00b61f9c43784c71d0a399c6f28ef52aae11dc2fc85f511f63b540b4851b05e923eeb0380c91d8d0bd606d804d05ea0be417b94af06960e2c0b28bf90ab2155c18e86b28f93110404d87c28493110404d82490f87019ca2f42499dea0114220809b05fa0bec225961d11f637ec781805d097e150c3df87c30f92228c3ef87ef014e02cc1248eb2a95b04fca564e959d2a507c1ca8e96ac0f09c4b0354ab81b6028c11b813d009e112ca0f803503c6043427593431d8a52ac7584ec39d8652ac75656238db6177ab10c2890c89587e12d8e56ac3b110402d945eac374ff44d0934585fa0be49a2545f85fa0bec022945f27f9258e4b18672ac33013422580a301b6556c01a56178b6626cab0ac2fd05ee01040785069808a0bf417b8a0309e241a2aa2c0532a894e9602293a51405584e17d82f700860772a55c2f905f60a64a555069a0d21f8ab08c4411249583e17e82f709e203c2b06c2fd05ee582e09780ea94170bec17b8a0aac130bec17b804303a9581e17c82f708320ec29fcc26f27f158162ce96038a865312b00c5eb08e6163aaffc8a9261557f609c8094abf7130c23b54b190fe22243f587dd296157e696f8086abef03dc01a55f580ba4eeaaf9c5430ad12b6e2268ada95df016c57755f191f22462af7c12f277957b62d695eb9132233c2e655e98102002c0ec55e78a4211d2af2c4430a8612dc42c55e38b0a1daaaf0d3390c81577e2a1856a872b12fca14415b82b60e52a5ac47d296955460c284bf0b3a150caa855dd8a2e14daaedc4bf01614f0e2a193f2a6f706149e1492f878a4dea33dc3f50e1a0e1449787508ceb19ec24f867488ab56d422a9332abb3036c0af530f889601e498755d78a32163a338c66d0ce212b2aeac6bf0e1618a439955d38d8e257aae3c6bf2b8d57462b9950ea7e31b7408193f0ab0703f4ac155cf8412195447a55cd875a18bc39955cb8d7257261af86f4ab8f18bc38583a70e6557161af86f8ab370fd4acd52e7a5ce247a120c07b0481570e0498242ab8348f405455bfa4965082adec807109521e621286bd10f156ee35b86f4ab73081411555b78d86257aadac6bd061956ce1b195b18dae0c8a0b5c0fd02d556be3858386ab5b1de4ad5c7050ea510162028398a833101433c52bf8d964afa43cc87928310c4e1899284ab5320c4921824f04961234007814cab4f2334484466589821992a3cc04528f222a4a1d55a5881a51f2ad1c5490292268405455a189d6116aacfc70d0ea54f9601c805d27ca0212acec3650db607bc193559b8e1a15d43a95599ab1a0522acbc401086d4d463ef87eb0fce1f1c9a84937a52624daacac3690649564e1b486d106454e3e25d938e90db21b43f2559189561264ac7c2850c8d563624180b0ab171cec3235589949a20aaac3c7d9010156161438646ab07028c0b5558184d2029a9b2c25b26c955fe4c085631339259e1b787a712cd55f616c927d014d5546aa8857aaaf71fd446355498a920df4aa492ef291d55e61e78438aaef0b5c1ab82d8aaeb06dc474557380864e82ab8c07f034e35baab7c22504da0b72ab6c5a12499542606981170291017e02f9508aad7017c040556980ea00d2ab3c51b0bf20d2a420c84105ad19f6252867caa9b106caa6548f8c22523aab2c3710475558e1b3832094eb013c53a532389964c8a332c665016555862528034aabf01940bf80b0a3ab463481a826523a9557620981b0a4a3005c92846658fe623ac332555b804a178c23c5559897211baaabc4c32aab01bc23c55538b6617eaaa8c8c70fea02c2aa7d27f0151553639683b2aa9740d412d918c89131224008848b2a920df440b87c704a155261be814caa8f05e40d8881d103620443f580b5015e120c0048148aa8b0c6c0fa554382d22a7aaa0c0d9026a0432a9fc299016554f62ec85d30d65518624a9460aa771cc43038a1aaa730be41f98860aa6f)) (q (ReplayFast.packedGroup 6 0x155473e569f843e5a7618381f6accb0364b32569b8e52286ab4cc47d24b12b2e0298acaaa2b54549ec5697884606caa2dc2ff02192a8e3428aa28c1f1694a2d454b8c1e152c42c56958c9e15e2b49c6d30bcd5a46af48f8ea4ff49fca93568f86c60d2ab46c25b234944ee13d913aad1709b412d9144a65b1524996568986f21c8c1f0568789fe0c7c086568591725a02b41c50302ea0bd2b40c5492cff13c42b3567d90ba239aa1cc09f287159ee3059016acf350b4809552f8c1a54bab3bc7a3250559d61ff8434ace71ba429e56538c0e4f0a94ec6812ca5062e0c5807325392a9e2ce8aa72a5950ce220888b28662162b38c60709722162b37c8b12a1d22ae27784ed1155505601f812f26ce13c4a0a476d88061db2b31c083010a04ac10f94e6a8d713e4b31487190e20eda3cec6850b421e72457c8c9115e51aab36c60b2bc959ae38e8396acd305f42a6857caccf0df4124566581b60672b31c0dd27711e7621187290f39591e0ba81a52c8d59860df85ba953f027c54f5647ac8e2b9ab2fc21f03f5597627594e6acb7144c99b56598c0e18d2b2bc7311f4959560fd802f021d594e14d825905b1594618d94e6ac9f48ac47a88d1119559360d780cd2889237e303868111bd592eaf48886ac93171caf4564387aa07ea418c8312849590635685deac7f0eac22a40df81be00d246fc04b0b8e09bc46f563d85fe0c0c0fd563b8006531ab1cc2ff06061a8435785df03f504d6026813501b20422b1bc33f033958c611c823306952b0e2b38297819a2b0a14ac295052e1fe2b0fc16902c94a1e16682c319493af61399286824b049475e561b82fa2c42b04c25d2025581e3059012891f15242474ec38c223b0a3dbc58b0f6d3bce02782391de54c4616c8175262157fe1598ae688f7133c23d55e984de26f4305932b24a9511e01f812f01a24dba9f9c273259d495612e9254a6571f1c414945705924caa9efc5490acd205e0d988b70ad9204e0979413102e204c9eac82927531f64af441978566065c53d53878846167c0d8538381b605a4084531b916a54b297fc5430b3a13c498d529d831602f494e506981be059a779c31903e915ee0be854d0af52926a96873114913b6e46e88429dab1d2c6ce4ed381b605a44334ed189e24d0a767c5430b3a511a762c5552c613b0e14d86629d8310042194ebd880e055c0ce4eb388460b72758c59d2a5a22dc58848a19142236a755c5a11d5310740d84ea383e64f7a74bc01b27053a4e02d938724a13a460b9963102dd3a1693c80a69cff15242b44e7d832229ec01181669cf71254253864688f71bb4377807508f539e62a485431ed939ce27890b09cb357fc9b34e578b0a162c29c4e558dda11ea729c1b727a937d6a0e8fbe9bd7124497f4de98972529a6f2cf8f04ca3e92672c31b25da07dc095821f010d2a7e2a1861127e526e609793a9001203aa125c235062909262a6817d02950796182830102c9076e12481db008a110404c82fb05fa054c12a80a70fbe1efc02d889f0fce21bc3e384c905f20794b0d8ce51d8a23a41258485091a181414980c102ea581c73f81911db626e476941e583b60114220809905f60bf40a98255014e1f7c3df805b0fca208444f87e70f8e20a426482f90512586c7598ec511d2092c242848d0c0a0a4c06280c102ea07940c88a9f141637a20f2c29303ca282c7518e9713731674729867883cb37ac6fa96090b3a0b1c0d841db808a110404c82fb05fa054c12a80a70fbe1efc02d87e710de1f1c25884c901420be417b8de51caa0ed4391872d018e39641458ea903b63b440298ef304963b3c14986790c8224143ab81e503e20e4c51089b91cf939560638ec099cb33947554e538e9215f26f6c4d303220b8c0604de582a60a1c763415382a60922672c0452c712f16053886d07612a7eb0d8e7882a701140a98ed52c7919262d484d88783168c2c941db8c0a3b0a0a9ce85078216f4b1b81db0962132405082f9008a4ff43f187e5110649dc22d84eb20d2192454f81691cae39cc12d8ec502a6054430289ed09592a7eb218e668c9341a41e085bd1bca12c472a8169153e3a5c2a1859d0ad21c8c7488ec50c0a191a0edc2fb05ee011422080991cfa39649fe80db02d2517c9d587e70fc620a4441845b09d619240ed96411d25192602d821f00fa4ab46f643c1ac7a12c417c82f72c7e0f04b0d90691cf2394c18d8e7b04b63b145e28ce50c0a0f1c32443c1ac7a4ff43f2927720d258ec17c82f70e760f041e3816907b2587c67243c18e460f0412d8ebd1cae2b4c54f8eb0ac8f0a4c16d53eb82d24faab22c0db02d25902b21c0db2c83014c18d810eac7f58f417c82f704da58ec1e083c707b233921e0c2f905ee2f141e08bc6ac7712c432486052c754df62ac937c9cf7586c73d4e85ac363a12b1ed6371d8d3b56b1c8ed4ac773b147594ec39d863aa2739c2fd05f20bec02284410132096ca988ec50fce1f7c30887c70f7e39cc125805b052629ea72cd0691cb139f6b0d8e7c9d8b0be417d804504b63b14a98563984e2581c43680a6ac6f031c12456358a2a1acab19c01f006607d218ac31503ed58c606d8166ac5f1b6c191562d8d361a9c2f24e73a0d239cab15c6ef02520d2ab14c73b28f94c0e25e9302ac4f1b4c2f242498492390ab12c5bd0e46190ab0ec31b03ed) (q (ReplayFast.packedGroup 6 0x4ac3ef87e31c961fac3ec888309d6225422c835d044207243df84dd022a4eec49292110976168caee92069db3130ca144eb793ba3dc26f2c5a3142924969fd95350f8109de6d4878f1add054e0648efb04aa3b640a9892504ee09941cd8045057e406c2588de51d6e5b249d591a70b7a4dda80dc92504ca41fa77dc92504ee09948a14ed9924a0e6c80d4ce58e5a15b2492c92519ca422c76c80c91f493b6676c825502a612c402282bf27564f942de81cf24d65b248ee4ce5924a0c648ed4925819209540228441057e5afc258815319ca24949d580a509d616f43ef87e324d61f64b3196ed1df5598eb31804527ca073c74e96b122d5339612a804508823d3449293ab014a13ac2de87e30fb241fc1308ce520e55afe18c8fc7213e5afc10f93e4ad7f0c649f293ab039e16f4b619168a99f12f42ce8543299d51cea309472ad7705e4a6356af827a3b4a8aed19704c24572b31cf7d04c23e3ab1ed16904c24692a67c74b0af10c660648318a8b70614a1b543380de4ab293ac4030cf13dd6182945a9d274674a0f91949c0305a49474d03ab7a0e1a577c0452d7522be0ba943686ff130405a4319818e2bbc1bf80451a0637f47008f4d0f8a029c72585bd0fce1f7c3f284eb0f8e1fac921888b24ee5b2c77d8fa52a5a3efc26285a3063208d4457431986fe392c02280a70fca49dc57787c50b7a1f7c27596cb1df63e94a968fbf0b4613143f188831116490c3f587e70f8e38046fe8319115f3e3c3058e93115e3dbc7db8555283a145c50a93bf081e163277dc28306365914a488f6f276e27746fa8fb6915f12ec03394bd29c2505caaf93bb115d3a4e0bc96e09a0709a41bf8f8e95f3182c7c94aef808a2bbc57c89f724e52be61bf8f7c95df0dfc7ba472b80a658f4012807115f10dfe063837e8cbf50848ca437f808a5b9c05387e30fb21f7c3f5890d057e0dfc3958aef00ba5b149bc812d1cd6399c870865f24e92bbe830945921291cae02280a70fbe1fac72584eb2d7e0174b6293bb26f204ac87485a32bb9197e02e84c12a6a5abc059437fa99e0114b7380a70fc61f643ef87eb0fce1f1c72584eb0f8a16f415f96ed06fe197c3b8872b15de131c681805d24ea4eecb3191d71df6465477b91ff063e182ca35875b162a19e414980af049e5ab40ba83791d8a4482681c0e5008a029c3f3886f0f8a16fc2e28e4b121a5bba395c90d008a029c3f188830fb21f7c3f582bf01321104395805d2d8a4d34260812d2a6a02cc153945f1d6e24ca395ce432866425232fc045014e1f8c3ec8e4b09d61f142de96ed0fce21bc15f865f1a06017493a966323ae482c183872a9a07422c851909500c61cac183966295df482493a90a086ff0114b7380a70fc61f6472584eb299e1f142de96ed0fbe1fac3f3886f057e3a4c68187710b52014c0728045014e1f8c44187d90fbe1fac3f3886f1c9613ac3e285bf0b8a16f448696ef00ba4eecb318aef23b246747838f0306fd5bbe0228e431c8e422c1bf907e9a075bb4681805d2776598c18381a329fa485439591d89a07188c3a1908b21461cc420e8d0305de35e2749c4c32dce533c2258053008a029c3f188830fb21f7c3f58e4b09d61f142de809908821934303955b0cbe16a426c849927865bbc1768e9328862f2ab77c05303f62bbc84d8ebfa69a4672577c517283a14dc07e8aee8cbf193402280a70fc61f6472584eb0f8a16f4b7687e7137a0afc75f865f2d893afe850908b2cb2428a32fc12d00ba1f8c3ec87df0fd6243402280990882181c9a684c12a6a02cc153945f1266197c33f8ebea99f0114b7380a7121a5bbca6756f189064ac2b77c90d01123a6474e87df0fd60afc022805d2d624eec8b59161098e4b62b47c2ff2d1d5b9e31180450882095413496e7203602949d589250fc616f427587d90ffe5bb4b4f90ba8cbf1f9c47596b10982197ab76c28319c95a7e097969eadd7087c0fb56e98b4a4cda0dfc05306365b0caa2802f037e4a54087569f810e5a7c4dc56e784d224348a154339116556437280990c0e12e4a1956e5955a0292b52c2832a890c6618c813f2d495b8e06d8acaadc30df4a54800f028d1cae395841d076d4d7654f935cadbf3e3c23e9194acb31cacb2c424b8506092aa80c35f2a015b767e596db88fa482ab6cc5c722d922a698588a926115b5e7d2847d23ad3a3e2e380889d1b3a34747834aadab12fc42c56d3910a200407956d1a4ee15aab67c6a90e7d5b36369873ead9739647af56c9ad6202926acce011bfa0d2a1bfc4ed0e62182c50d868b11e2213c6ac837f10e55b1e311901a8c63181c33f8630a4eb011493a56598cfe596293ac4bb24e95b1654992df27595b0e141961ca73316f49cc56c18dd21bac3dd56bf9cb24182b58c4c100ba1f7c3f187eb0fb202c405996b10105559e26687bd0f721bfc3ae93bf08ee559c23c56bda77e50727bac27b04d23dd2b5dc4c12d730a944c2c985014d5ade9be8166ad6b029c3f387df0f8e1fac9b69420ad67158442c56b1822e0fdcb57c2a712655ab61be95a926b95aae1498175015d5aa609f84ff0a7d5a9e0be9386a5631ca4958564da7b205f4b26465f8dc61b9432f4f6389e23d8a769c31b1da55a9602284592a5659762de965c95df008c57755f9844a57e4ab956a3860e0ec2af9c59d2be55a8620c83b69cfb) (ReplayFast.packedGroup 6 0x9d414c96b4a67b022457752c78b464f928b5ce91292945a60ba9143898a15547628a3d0781050605181409db70a6c12d96fb08464b1a74fc045088202642a48e9b90b24cf2739c01700f24d5c2304d138c0e1a049f94d078322164a559c27501521f9c3f289bd24ee4c9424692b08493092483984bf1d352a8e2d3855c855f097414c93251db62a8a124d14322c23a7c15780c7229a400c1249169018a3df401c95270fca49dc410827515ce05d425e916b29ee5c2c8589667087a39cc290828d26aa1a146808d131566341ab85c089025e06bc2cc855caccf015497084eb26850abe801914322c212f48b5824922d212d40448293055e453413a80c509b23df454987e7108e2a8c9aac5a922d9450e1249169096a121404480c5018e400c7be914d250a09d43f384d9137a169c992916c9e8711f47254e9fa2b612dc74dd1610b4639ce25a89a181121362124c24922b612dc8b084b51243168c9524249aa26458425e916b014202249d386171d3e3a6c06280c720063df48a6824921fa155c2ac92850fca49dcaf993430e4613ac320940522aa39cc9f285a92a6653dc8b686b30a5216c436d810b02d2454240ac5af0c4e1c1c9aa454d92421cca124c9a10736400c3118e991d3a05f42a6881504924f64007800301aa034c05287e70fca1f1c4109277270e16742b3856903621c2c360841f082a1ccc48f8919119a21cc403838504b60a54309824c902b400c40a87e5018a4a147be49a1a0064544b859161018e3d0cb3389a122855c2eb859151028a05bc063914d1e8610645e4951908715c2e063828aaccf2a4c0628f7ca287599c8a145b9842a16e42ff570982f250da2eec0a90fce1f944de92770bba18dab1fc78b2c7d5c1e1a980e906215c1619985fca8cf1b942d69466ae0712c4323570198be316c3be8c4aa9ab5354b808bf9073e2feab80c3a9074630126ead7012e0636243c18dd4ae071e043cc8da0ae031e543c9877b1b195bfe029831b03f916ee30c85baa79b013c9e68094adfb1c341c245838b0615fc2564ab989a22ae2b4bc5a12d2d049e273812701c5576e02e95daadf7096c05456f980ea133c23c56f7800a23a2b7ac2850bc90c0e18182ff00a607eab79c25b054155a60508303060a112cab44ebb85323aea709ce0f02f2384ab77c84f12515bb614483deadcf1dbc3d956e1883227c2595cb2b034e3072a25d24527f9384e0ba8301060a383c709818502ce155471241e586720cf4180830502be512c0f256cb8f1e06c2b62c26505413b8ea2787de9d030c04182817502f2061474096c51dc55b2621783dea64f0cec19c832f067a35624a7c303060a112c993489b869e0e744a7889aad8b15540b356c3984e0e946024f75809a04f47ba535d84ca4d72b5fc7df27f9587e06d838f2c3d5ac69e187deacb309f4b2c569f801e508244cc5b70bf9225e44b8898a94f19545ea533ba676529ab37c2691f11091612295530bc607e2b31c1910181589ea168fd8a8ab15540c89454ac0703849dc55fb8e4615b2aeec90b0c9523060be94130a9a2302055c17d015554d623e9458a9df064476254dd81b6587a9ccc549256118c63948630a6bf0d7c115534b8086537296cc5b50c421a6c2f052c389d6580a925d2bd11694576819827b22a944fe6298bbb03a22ffa77dc9eb03a227e272cc44f0926129432396270c89230640888c10af9394e37785389b2304840ce4a3182e605924e3d24b1ca509468ae827b04d244fa0a5c6a32585051e0a3814b001e123412849b9872a3f023e0c5551bca50740c993be865b512c0b2423587aa0432118c23504620d2a151c179138e531a08ac115065a1f044dc8e59008a029c3f1888308b216f415180c92d9526e63e0832d022a4dcc4dc80c91ebd26e612a928527561f7c2de87eb2695225603795fa8f83032408a9061065a01147a6812f14064eac3f185bd0fb21ffc04389b903a241cc142969e865b045418c909f06320cb40648fc6865b0c646c890f0840728c410b834a839307241014115819204520a9c5470ad104560a9804527323bec08a815301ca011425882a3014e1f043ef87e50c2e131c93b86410e4657cc7df85a327ca4e3c7db42a38962076c02284412d8a2a4c02e87e70fbe1f8c725886f0fd6222c3ec8883065a225422c835d26960a14143935f27ca4b648ca8ef922b613b40a2812d05454f9626184d8a6bf16a42d193bb242a45848ec872d083a53ba9a5c4b100ba4d2c93584d90b464eec8ce934d24250a8e11081b726be0a8c9a852d9808a029c3f187d90fbe222c92187eb0fce1f1c72596c5065a46548eb912127f60df40a647c19f1e0a847e4432d808a22541ae805d097652d42379437248e1b9c08c820707ee0cb49dd966e85470a8c3e0501ba7220374a39414d890612140a6800f04a13bee08a84b102a6011422080a70fbe1f8c3f2888324ee11642de907f1df6426caf98a9f0e4651a48504efb822a3a162588aef898a4b62499c2870c861cf49c84925808a3a142d8c72d15a50456064811485431844577411582a60c64022844101320afc49281c51e2e3c6c84f8fc72d8a2a4c02e87df0fc6392c3ec8883234a225422c835d0d8a080c3df9351022a0a844994203840616c44624933854624ca492c15301ca0c64022844101323c5c78d909f22d23f1cb628a9300ba))))) (q (q (q (ReplayFast.packedGroup 6 0x467484d837d02f22e4a0a5c36706460c9408080f7261e1dc44d282bf09fa16a4bbd814b294e301c816908b1f4a475cbaf8f4923063a62a53d01324835b7c08a4c0784ca3cec7f9903b06fa11f4603414b97b22f5c4b78ba9178649040a594a6aef7474c8c590332eae09945e3546d8c8e39eca364f1d88023c72bbcc5910ae247624a9c95313395dce37584032d1d4f9e1ff86ed04325a3a78ec15b033126d64da8142973703f40b94941a056099c80647478ee63322196cc0b18221df460a415b865a057a0abcc57181a0e9c5e9414b842a052a092c36707fa0494bb983228297086cafb412587fa25041b394f327ce2e6c0ad887d147a0e4c0a58157004e1d1c0924a97a6be1adc54b47478b4a1ecc2958217898a16320abc21712820d9c1fe8393029610cc9f38b9b2492055c34d832502024c3c17f86a304621c743538a3d0e8e57dc10e849b0cf217ea54bca970de5085e1b383fd0726052c34d832505fe10cc35182310e3a1a9c43e874712820b8410b8f1d2bee112424997778c8e177abbac62d23b54f9ebb989a4988b09f439885dc97375dd41fe8b9b251e49225cdc49d09464f9a2b8c5710ae631142bb8c508ae715d42b98c468ae32e745cd8571174d5dd61b383fd064a5dce34d839290db0ec443680a8aee31954b27576f97a22f6c2b18bccaeb711e428f412587fa1d1c0d08125086601cc061803500a6050a3a3c1bd0e8d57de08095f6841f083cbad466d8e1a201c52683f505360fe22cbc4a70b2e26ec336840d0b4e1da2bb6ced12ed722f441181aeaed31ca45695767898a168ca9453e7892a4f9abb2c05d2aa1533604d87eb10b202c42a094ccaec71fd4afa5395808a4e549dd576189765384b5c8503094e4cdabafc11520594e5e01f93971525044603384bb022142168429284a85b20cca16829b00265092baec18527ed5c9e0f49726aeb7082c01a57598d721bd2a22c59d268606cc2759444a5131c5c3b3526f88822a7a154d28905513da605084d524dd3d2623e8f492e123da2a06c6bd2666503448441df807a02020ebc1df000a075a310c5df0d361882babd18b06fa445a94dc69b25354bc69788568aeab1ab4353855aaea3112cba85753830a05e48935751898612b2ba6c6532e995d3e32b974d8ea21a2cba5c8f312555d268ef913306fa46a2ba3c1d101115d162348fbaa7cf49241c980db0ab24f9aa1ec33f066208ea9e8c449287a4f42ba1c5552e833b147008a5eae7f19e4339973d843217faa14c4bf28515cee1ca97398fbe4a12b9bc9dd2d7d5cd60be8ab5956a4ff2b99c55514295cc626284d8a65f02642a184bf265d5cbe2789604ae5b0acc53d572b8db21404356929491ab23544785241ab8a4904345572983a258fab93c3652b615b6690f96d923ed5c96337922cae470bfc1b2834aae4310040d0535b881a4d6a6ebc7831bad352e1d783a71a955c7e26484d8893f127424f8720ae3b2fdc1648c5eae371af44ad9332a52f1dfc3c18ccc9a9b0e7c1d683a91a99400e839929720063672b8cc333068a13f40a1571780a201bc04a57159f4a5c4e1128088ae0f171c0445183808a01048e984fd219d33b66769182a0e71d248394e5988923962b54c6fd2d515a1e0299686a27709d489d49c189822702abac2572ae9503e06d940eadfb1b24b8343f587ea5bf2addc35f2b75071e02381c68c13171430453e781464f9a0ffc2f903fd20de04f8836a887014ca2153ed80364fb2b88c717095909de13b8dacae1f16a42ae570d89de593aac3c225007255cc41387e30016561aa3bcaad27f950a6a1495510fbe51da995c25726555c2e2aa819115715ae6033875b09a2044633c8673052617ac0885671897e026c3f58859001a4eea95ec4432ce146c62608179257a1f7c052800100064cc28c1d16f2306096c8d848b988b222e42b445e18d5a1782b5ac96305695a2e339896325a1599e29094f6a8e3181ca3856438b524a92b0fc5a927c94e3e23e938eabb716f42ee542784f619fc303969a80ab015497053f78982509a9d6c2692d714d06394873123bd4cf687186852189415613a968aa053414c814868120a945b683990b11af5458627894c32615456e8f991b70d0a47da8aad5290fbd4546b2181f8a28f10343b450fd8da629442f3502fa28e40ba858d003252e378e8018de2a0e742c494b900320e542c63bd87830eea367a6f1c78f1bc5400e3ca877f200541ce3bd87731b35400e3c58de09efb1dec3c18cf89db333dc68c87791a352106022934108b5092642080b28113400c7be915527fa1f7c3f5808920e64cf48b08249030a50dc76c915a9efb3df485884fd80aa13f49704f7d811241cc87e8f7d00ba4cf48b0914d94061f7c3f593baa1fb4cf48b0808920e63a7602892e109d64cfa74cc7ef111e1f643f6888108fa52d4a9592f9275926860c295db0af74fdc3f64089818e45342bd9155018a3df4264933d22c2022494287e5104249dc9a184eb25c20154858812f2d2e19248b6457b888203147be803901324cf48b082491d323a749fe87df0fc61f9444f888324ee587c858854310b226842cc85a90ace15a48b686c109da16c440a915108b211f48ad94f70a06149c2bd857921fa1dd43b9816918b5268626489a0ac3f4ff43f29277267a3b448b0533fa686500445e8001267d4fce2ac961ea6ab) (ReplayFast.packedGroup 6 0x241c526824326be2f8460a8c0f0cae1d52196c51f0d521d12192d4f92e610c8e0a5843883031ebc21c4157973605ac0a58c4d02ae1dc421c4157a9e210045cd816b2ee6318c0928c110e1a529c5f9808f07ce052c0ab974f18b5055e6088c6317e62e8cacd892710ca055c0c08bd904b209c4809418198c61c34b93958282af46bc1fa824718b62f6416497271779023e5cd816b29e21004bb9812527e20d9c047942f02ae0c8c0c08c0d173e316461d8c55189215d4aec892283030c8c0ab8b9b02d653c42009773024a4fc44368181065a0c94ab18e99189922b661c8789187d06069f88b9b02d60c8c0c0886d8d721b1461f4181a7e204940a5977329e20f9c2008b9b02d6023c0ab94a706ce50bc3368323115a2e9c9f88181176221b45f58ba290db4fc44a98c0910da31024a9c95317d71bcc491890718262934ad54bb19886158c6324181aa1e2ec41028beb0aea318c60a86e10de60d7c17c8907030217a25f5d3f10ac62e625d8cbc10aea2e32456c3671872302c62786c5115a2e9e0f4823c90db30fc4368bb2915b2e746268bb710da3142192cc652a1e313c4918c608647055c1b3808f285e2e6c0b594f10802529cbb9814b27e21b44ac9832306491a1eabf8986864704f429585950b2215c48f58fbf064611f40658ae723fd19b65f38b9117c22fdc5fa8bed17d61b142ba87772b56248c4948bf3115a57442958be882af0d9c047942f173605aca78840107ce529cbb9814b024a4fc421c87710f62055c3368be717222fdc5f98bed0d8a1a1c5d595c9120e2934ad585770a522fa2336c36727e20f9ca1781570cda316461d8c5318aa26bcaec92e88cdb0d9c1f3942f02ae1afc3368c5b181e2e8462f886d0d0e2eea436c2f90dc208141af95c9120e29342f481812b5519b61b383e7285e055c436866d182921b635f83e705f219b46318ba70dc21a1c5e0820506be572448385e9023614a4623468783d2024ca1e466d8c52195c4d7892b11e61a1a0abcc1318ca2fd462b8c5d18c21c3432b886d0ea1023e5cd816b294e5dcc0a5812502ae16f433696ad011e10e432187711762304c5ed8c5d048e18ac8bc4bb1976218bc676902497632f745eb8657135e18a4ba58688811f0494a538b9b02d6052cbb981570cda5ab404782c51761248e3be8922976331741d38c0e811f055c0928b9b02d6052cbb994a70cda5ab45ed8bdd011e30d43b98bd7135e21b6aee89288cdb46bc4368bb117b62f745e38bc317b21dcc33689192baa2f5a5d8cbb1235d301e8d792d323b521b68d785bd011e4b4c32191da811f564c1b386d1064a25b44b78bc32e3a2ea40f195f7011e090a0abcb9b02d6529cbb9814b024a055c8d7886d2b26301c0f78bb12ebe2f0a603cc0d17da2f4c123918090db46bc9f8836710da2fb45e982c12b862ee2436d62f03de21b45d8d02d04b64602436cbdb179a2f745e38bc317b22ea436087730cda241cae44157973605ac092815706ce58bc0f78b9b02d653c420097730296104c183843917621ec429585910ae2410c893919d238a09c41be886c9763052c21c81c527e204945cd816b1762529caec8c06986b304463083a717b1301eb568c0718c22efc61a8bda980f1dc460397012ebf2ea4b8ec2c917ad5c061d382c117595ab65f08bf5074e2f0aaecc6bb0d82318261ac2c11869560e6318bf318b62ef4164974ea6bf1bcc483890f149a0aecacf8bf717825c74102935e97272e4c60a8c110aea1d4c494890b0c96571460681ef1759558e3c4877718c5543e6278ba50aea3192a80d1db204a096480a4b9b97365402491c6f31246567aa80c12529e210041b395d9064a1b444059773029610e4a7fc5a90f6553e624884950b2553c61b3814b0865529e0a5836707fe10ca9d6c2652d59460e200819c9e931df46324e998ee63142617c9a50f0e1dcc62f49818f123172215c7870855254e2b18c60894306f40fc414b85d20bbc178814b2b06126425082bf024a4fc41b3898112d225c44a995b1038a13646178533132d254e4c8896d095612644a986472eea267261ac2052a0130be102935f06be1aeca7f4c2d8982181c9d64bb1979a30241d38c40855315dca87414b82961b6c9f882a92ac6040423180fd0dae049417882ef17620222615d4c120652ec63218bb11856314c5e981572eea315a615cc2b17b62f345eb862929e130ae0e78bbb176618aca784bb1976230bc0e78bca8553052c18f83670192050a0a5c367064a04f40a582a8980f30ac1d38c1117c2301c5d64c2b97522f0c5ec8c07840a2a5a4d2cc5d18c21dec6324431ae0210ac3c6877518a110ae6308793189d0d1e132827d23190c8e6158c350ac630b2154c367033e0bc4a7983ff08060f9c0928325134a53e4aec841302560c8c15f841305de0d1c2d081b3103a2aec40882a91ede42147f942a9a68a0aa462d8c630eea39fa154c6e108562eec5eb8bf1174208141af824702f205dc154442b8f0e39fa1a3cc0f18221dec60a4323a2663f2c82792850fca20840d68179018e428a0a5c36706464fc420982ff0856052c11b83470461052e2158367064a4fc4209814b027a0d1e37483470dde04ac6ac85350b324214717414b818e0d9c192813d024a10ac1b3832501ee26940ad8f1d05fe10c44d282ef05d2052c3d887a70a5616442b89779224e)) (q (ReplayFast.packedGroup 6 0x1e3462d44e7893e1632218c6eb08623c9a255c4e30aaa15640ac850125a217542b884311e2912a61a1840102c614042ac85d4865b0d9c047850b0636073407b80910db60f2c1dc83cd05fe022c29a86ef0ae610042018687065a049c273949502c61564a86943f2eb50cb60f981e70db60bfc75184ab09520cb22b9c0c9087515863c989808a1702441b3813d2575118e17f968f00da0872196c72115b5073604881cd03de22b2155c55529b90a0622484930c8e179a0e6c1cd06ce16a44a941cd8ae6023c1e581cd17562f9404783cd07962fd41dc8be10e1603dc5f986b70b520e6c1b3890b120e242440388cd05020afc21d83e708060e145fb825d0ee61cca140c52f011e0f2c5f380f717e60f345fa86b712162424466850b121e0aec48392a106be1b841dc8be10e160be42d480910db60e6c1b38281107a08ac03d81c5028614a40728be909b623e427a85ab08a211f42f389010c462e4439986f30ee62fda140c3cd07962fd410082072ee62fbc5fb86ed0ee6207cb4741cd8ae616a429780f7011e0f241e583b9079a0d9c0e6843b08060a0462d8bbb185e0b048e74281858a473c61789a504ff1dd463141cd87360afc2138689039a31846098c41177e5764102827f120e242a13fc24707e2201c41d832d07ea0aac381892718c907363168463187e26644ca8c11177a0fc412392ab040a21a441f8839055609fc14086590ca207342b08e9a88c71e1c2318bad25563bf4336446388c656ea344cc5b18ba2eec35d890b08c71adc483890f1212201c47988cd2556303c3c3862d08c61ccc3448703124f19343b445738b5203dc04783c907960ee41e6836717b22f6c5e38ba90dc20d7c4a98bc317ae15cc493890692a70ffc174843a924f293417c89af07e208145ee85e90a521bcc5e7811b171d242e1af86f68de7100c2c286f30ed6460c9f98142905f56ec1af882e90db024409e959c8d771aec35b8dc48cdb1c2c31687332bb21adc61f457397b256ec5ed4463978e303c6098c151812304431687052bb24b9c399432d848e0fc41c2410388061daa07bc08f01220cb408180f70a560f3418d86db0dd20f2417f84fd08c651b421e4463896210f2196c367011e024495d85310a66254c25083cb079a0f24196959d2ede242c23181f3059e4b848db44a188061e9c21d432d812256741b392bb03e6050c250808f0a6214cc29580c512a60f241e583cd02560c1c19684c709b2125c33c93e70ce5128626194a0865b16f4209832d0942012498484f12da512867ed976f12160b3c231cc3d1896158c62e432d8b7a01149fe87df0fc61f943f588831042116c0d981ad02ea15cc2c884f1218e417c86f89e121d9040638c926c812304040819153011e0f241e583b906ce02442138525028614bc06182af046e5dccb478e971e3a16442b88f08855f013c3364091811e0f2408081031412454c1b381430122128474b852f0a4a13ac19683cb077204ac15780c51e390abebb983cb060e1644157846312fe15c473290eb2d1e2acc21490ee88c75dcc2c883c907960f342b89011208a389c12e968f02d610a482442af8b220abc2b8897f20410abe2c88571218d05ae39485a11a1d052e30582ae820305ac047831b02960cb41e483cb079a0404231904b209e1ca462b4463885e408c825808904de2f4a080c16b0202023c18d846302960cb44368fff29a640d2436c32d0296023c0b5831b298121962298dc2903f109c8e7464ba54e09bc436416b86ce023c1e583c9065a052c4da8b9b02d640d45c98fe482d72e6c1b3814301222824196808f07920f2c1dc83cd0c9614cc4be852b124e100420183ff0b2205ac2b88865238d192e5cd8367136a052c196808f07960ee41e6841302560c1c81a8fe509e2012461d80f30c961ffc2cc881f03652e6e0a5808f17362e7c213960920452e7e1b38143012226d4504814b065a023c1e483cb1c5e3f8c819968f09e212846158c3a924f1ba436889272d1d2e6e0478367136a052c1e483cb1fc640cc5c9c4f11799052e04783c907960f34209812b02962f6c5e680a90fca20842b181b2915b024c178823e82970cb4047814b02020c6c5c9963d04f609a4456867c97270bc433e414b865a0d9c0958307136a2e4c87880412592052a5c9c367028602440478a0902560c1c13a827b04d222b485a917109e225fe020814a915b0f24213808909423ae4b47464b9882302461f88ad2b8e569c325497d811e254e21781a2924f1284193486585822192491c5c72395242e5df8bb70ac62eca436c25d1ff112ae2559560895312a4251803490cb2f045d68bbf17722eac5c68bb5048e18bc2bb919e8de71004b9080c3087519f682a92a68cdb08cc2504657824e038c2718534865b023c1e683c90c850c8e2ce976c8303095c809414b94064e8c079408f86ce052c047833f086505ae5c88be107e619b20abc97d12fe00d2092c49b0cf9023e5cd816b29e210041f394a72ee6052c09293f106ce023cad88181065a055c347886d06461dc432b8c5503de560a32bd3f10cae1a3c5c9886d0d762e646218c3b2b3607bc4948bb31216571232bcc390d763132196c7ad0871055e0a5808f0302202c36b8b9b02d653c420083e7294e5dcc092815706461dc432b856f0ae204f40658ae709924a94196465786ce56c40e2813d0de6) (q (ReplayFast.packedGroup 6 0x24648f8d3d0da2355c17b86cd1b6237043608b7901d20d4c4af884b0fa24a84048850f8a1e149c480c5631b5d143e5bc84eb15562abc6d385370dce136c08c88c90a1e16644ce84b70a864e2c2be4091a5421b446ab835305ee1a7460a81a71b6a36bc2938da70dce24040488467040217fa48fc1a307fe0dbc43486cd123e32f4172c2e50875247e6d883ff1aae087c0e8808903ee0b8421d46bb8c7e4bd21c8c391191505460a884070d75213e1eb97268a9b10bc3b8839b0f5a36ec6e086c3187a3414316854d1a7a30dc1dd8d650e161ccc48f884f061a07140e595b5197930f61e78c368a9b1b0c1cd862d186e0eec6b292ab0e1621ac2a64c3b87d6109246ac12f29f5228632a95cf11aa1a2a2f9c2c12b7108ae1ab85ad040e0744363830d1096214446888cf057623f42f985c9045626ac30384b9059a4bec450863498731b3c4344c35a7a603024c5c3532b6d25ae4b5897303a2262a60ac6e504120242608c1172a71256e4ad948a981f1bb410c834a981b19cc10c8678981712cc22f4c098b7217fc2278034980f55ec2be4bf59fe640b47698fe297df0fac102835727951a462d08ce48b9f09d414c93550c160014000824d247e54fa2e5c5cb0d22173a5f6c04b28ad2fae14c829f231d2fa66038ced04e633ba33ec05125c1192e33e864b20952f9e377967297c30114a934bdd836a597a5edc4eb06592f3e6e68dcf0f16361a5e6c5f52aa92ef637786ed08e92ed6a93924524d12ece136958697630cd419881a0975b04842079234974f0dc41b9853c974718e431e84ac973f0cc419a815103392e6e1ef8ceb235d08d611a810897270d8c1b581fa972327dc32342638c16098c3194b8f8892113c34d85de952f0a24b7f4a5786aa5c6a4fbc7370e7a2b6a45cc6470c8a1c8c2de88b8936b082432e88f493570814163822a933b1afc38385af0d2d266655d885d28de15a24cbc543116126562aa8160932309d492b88db11c61fac3f492690002549a4c3c57d05261d2433c4981a53e3d4c984497d898a1544256497189ca54f240ac6bf102925b625f829f0e96199a4b4c4b124d517e603c85f908f124b63058267259d249e28c81989217096cb7b953091e71cc4a9048b181365b52456c2f707da494c2bb486d8f5e4ce2434c36f033d20fe20192d0907b0c6c02996548aef1b0c1d5830c855315dc1fd82a92b5622c449648398da256521c8c15107210c9e3688369064d173636296fd0b9a207e46788508de7046409946e18232136c074850f14ae04ca35dc3c7255d1a26084810d063605ba343c7232a4119b6254865981ee3b9a32bd6f50c81175623e81148ae711f42374571813e184425c88a28ac304bc06893ce81ef38ac182830101ee1274262833d067213240d081670986158401f8e451dee4edc74340f78ae2168c07b92a51e3115c62b08e2b1d92031c08a847d1e0a3914b9d8ef68a6b0e543ef40f781ee188c25584a91d921abc350830105fe177c7158045063237f423e8ef7250a1f8c3f2888324ee14d478295f32a5a5da43918ed72d923c8a29ac2ff283a2bbc2b894911d1e568207bc25509523b2429a80f70ac238ac18c847d1dee130c19684eb0ae23c14b9d80c71c8915c6350832f2646145c57785a329fa1a9424a9337033d158625593268a6b12ac764833b06720cbc19e8d59050609542208e2b063211f476b8eb51dee2a4c30584c30fce1f7c3f289bd24ee1cc4a9686371e0a114ca89941d0a2e168c2b58e4500b6120ca66450b8c0e130445144e784c20a82271c2a5008609844c244ab81923b22254cec901923b24231833b06720cbc19e8d590072031c2578aef1c8a017478293b32775118e25780c9018e379c707805d08c6130c26c84fd1c2204bc2d194091c49118e7098e0f1bce12bc71094370fe2208423184fd1c21118e02e812f249a50242cc97311c49116e83990b11b4510c601c8a1a81ef03dc04442f58b3a0bd2187c039061e029a1fbca93247a495a124c29f098209221b3c77328190c3e96f969883e70f6c64b41e78846324a0e6d255135654fa07bc5c71dcd038e92f808881230fdc08b85e8811f175c9e8408b811e0244045836702860c6c0e683c9079a13f421e80c39bd64a92045c1cd0122023c1e483cb079a030c217850b03de022c07b80e30f9a25a44b682cf132103de18d86db006212a418789830ac6267a071c08f0a160c6c0e680f702560c1c07181e709d638bc4bf8e6c83cf1bbc29a40e38a1602440f381f3011600d404780c308520d9c1e683b90796024407b81cd085e142c18d81f303ce07bc36d82ff0cae038422d86a701c6031415c970f0f6612543ad843088b7195c07084290d6615640b180c508b6068424f95190b1a177c29292e088b7038435985590eb210c60d08162884f109c8b882692039109e12e827520190cb602289f708b5038e36d82ff287e118a061c367011e142c18d832d0a4a024443681cd01ee1b6c1e483cb12a6022c06184a91d4625a44b8896d01c60b043e640e387960f344ce8969132e071415f842708625a3c10080e3152d12a622684490a010c3e4c489871d45038e187856113123a8a061c3b90792254c0f981e706361b6c1e583cd05fe138c07184a90876030c25581630342507c21884630b661acc273875f048910ae2b08c4d0856312a2b0c56118c2) (ReplayFast.packedGroup 6 0x47da2ecc44b2db9165e36985de8a3b003c00592430fd63392047c4b3011d144e95495bd13150dfe19a8a3684a75b0c1ce83ab182508de01881610786059a017c02f2086176c81985bd012e3f8c984888524ee3b42017c5971fe608dc71785bd0bb617642e98097005e31947158adb2a7a1d8c12990131fc640cc984887f0fd60dfc81980a303221472129d01301460de41448fe3206605d44ca83c709e24c2444292770a26120c24682531fa6147625880c512fa4ebc79d851d209a40ec23e87dc84a740cc984887f0fd6221c3e38253054a0a6482690230c2e0552129d36d04a5144e2b385990a2626ecb8147638ec63fcc2cbce2f1c5616f42ed85d90ba6025c11b802f2a7a15447f1903310be05d40bc8fd309a6144c2c785992d0a4c2228ec4d30a3a165c573485f8b7a176c04b8fe3265a40ca3b1d0131c5e38ac2de85db0bb2174c04b8237005e2b6c7f1903318ca5adc0ba8191261221fc3f5837f86fe413425893ae86ff3f4c152837e805f0a248198fe3009238bc715861b0e6e404c42f84f1261221fc44287eb100249dc76890430aa61c843ac875f0ec6413c4448ff30b42159c24188b92d6e41a400d802f019a03b4078812f060e3cecb1881f4917341340ba819127623f4a444c5a12d01217e7f1903306f20e3c4c08ff28f37185c348c4c70cf108de81680971fc6176c81985bd09e24c2444292771da21a448219519209d02c625b8067030a02c40b8d3c116210556258958e812f05c482785a9096216f42ec85d30bb640cc11b8f3b1a0e025c81d81552e3e3f4a0b8c0972076341c11b8f3b0bb640cc2e985d90b7a05c47e98155807e38bc715845913b221fc0ba8179030a3fcc82180db2d6e26540aa976682e3168411b8f3b012e12c468385db206600fc2de84c902e21e6c82690130fbb40ec25c809f0c2240ec8198f3b007e110422c8c4310fe140caf28859208615242d194551fe51e6e31c863f1c5e176c8198e2b0bb2314c3878adb1ed2150445c41718b42025c68382371e7603942ed9033007e16f422c88890fba221493b8887117e21bc44184c90ee240ec03184b10882031c0428083204608a4095842302e2413425c868315860e6c1448bf50c8e02742a4860510bd05c62ed9033038a185c629947f0e920954144902d0e5a1a441db879b09de235204bc4b11a0e08dc79d8e2f1c56174c26193e515de590c2cc9043209e025c0b88617260a33bca7b85150a4e25c4a9e86470e320a24a74916c9a0f08dc79d8e2f0bb640cc71585d308fa12c4577903b2086130c9f296430b32413c04b861702e24c1467794f70a2a148429489712a7a191c2ac828903e234160b7810a99df150c0658fd3050a51fc1ca8723116a15a20b8c0a102e256440654097a08633bcb0b80971a0933be23a96f919dd3416821805326ae526c19f821b261e599423b8ae719df140cbb28fd2958710e46ba438da742527211bce85208604f467781ef046e408c0628fd31586019c81d84c3112a4a94290838c958716742a1805301ca06149dd87ed0fe22aec408882116222fd456193d899df1674956802500b601a40648fd32776408c0c287f110422c4481682892a890e3609e8053071a40ec2d485a3018a410c7e980672aa2140c29d93a103464c7c956438d8b3204f40298e2f1c56507ca19904303de07b411c8233021a5504085834b019a036c06e8ff32a7a05bc1c6817d27b21cdc92183df10365572672c1792b3132f6768904298cb0c14070953c986f150c61b4c53981a1a4c33944b598a6168c25a4c53896a014c01b85db0e4616f42cc8c53197a31948f54cbd8b324e948748c658a865482629cfe32066410c2a184f12a464c2225ac053009e00dc2ed81c50c7a1c8c2de9731197a12d47f19033208613c42a18c64896b5c7c26c84b50986314c8f590d71342423a629c1db274a39ac629906108b252c49cb4cbd9e763eb49d28f5e98cb52cc9844c63802e006c28a84e9093a11da62bc5532a7931062638c0c987f30fc6208d110ef6343262acfbf00ce4532629cf5f08fa4382628d1bb189f2fac8484c47a3be09c48e74c43a0763cec99d903298831e043c98d1e987f345c68d877d1a1530de2ce9520982b1e7c517833125052de619f85ff12c525c6377871312e12aae08682352b2522961ed933890db179414285de8f5b0cfc3ae85fc84931a0413a8249053e000493f46f38e1e0f4c43645f3839e18bc35f95cb121e242446788cd0b921a54ae6454d87fe0ba456b40df8e2a1d12035c0a300d6037a27ac55509a6341a061c4db0de6229427a40918122030c43442e587fe0b921c8c6c303960c34a3185f281872aac5bc8c3701860f2c6ab83530a99030e3d88daf15562de40d38c8b080236ec3d68dc107220dbc21982ef1a0a18b406191da87232aac5bc839b187e0bbc6828c150f5a1ec46e08daf074e069c61b83911ac930fe1cd8aab16f20dbc21c84330f6210046d781a7191530f6104977095170f2c5454c15812221a2555c53101222aac557c7ad10d12aae6e085331b5e158c6d2491f861a207c915490181ca0c42287c78f05a61092048c6d11aae1b3c6d286cb1b821bec37e89010a1e35ec048839b074a35941fe84368a1f1b446ab890116f21b3c6d282f70d9a36c43658dc1034a521442587d12542143a480c6cf1b4a1b2c6e085331201)))) (q (q (ReplayFast.packedGroup 6 0x47d48c582a5211d0b7e50b8a190f0e287209dcc4301a6129424d844b0dfa04ec16f8c5319ca274c10042df8276112437e8ee70896478c62191d3093612945fe80d30946124c2278027006219149bb864104aa56c4044872320660bac9a587e70fbe1f9443787eb24ee27ac569830923d6435c16f85ff067e21f450883b32eae37b40b388af211d0b7e12a80d3094a126c4b186770ce621f4170885f14221e4c540413b88921bf47738c4323a6126c2528bfd01a6124c227844b066617fc33b93010ce60a4c847918b0cae343c67286d70c8a4ddc12a82e105be0224819837705d606dc4dd934b06124d4486b813b1f59343e25284930c8e0b841004657894a124c227844915b61c3c32b86468dfb126c2528bfd0926113c224844b034633bc683833306e61bf42ff8adb1a1e19cc38786569a1f124c2278449089a58cc2f293909a0f12942498a2f033e1b343204cef865e1a840cf4ce58e1e2b7a621c4491dd6310a632cb05188f2b6423491e29887112477387dc98271d8c5898b0b0efe29f242fc4a3003e00c43878a3d26722844087885f14e52fd606989e52b262fbe38787629377034c4dd8a2485d709540698af505d629f45f78b0b0efe2c4c3878a3d13ca284451f4befab261b2c51f8adb0e2a2842175c2eb2956276c0e88a3e972305d49da420184022c3c585878b14f92ba65438ae915da1e1c5724a95933e264c3c3899a950f2a1c5878793162d2a1e3c687891615295654a8aa90f1a2a82508c0d3073a27b452d87830f2a298c95f8a5c93d71c8c06989eb076e28fc4ddc7830f2a292c95f8a4292e31c3c3b18b130efe2c2a44dca0713fa1dec50047638ec61e0c3ca8b1a910f221c3c1878f163d221e5898779161d217e91c8e908ec72a243bd8a808bb301fc4b0420184022a143c38a8084031e543c78b1681c71e5457440d3889247dc8278bef01c6034c25284931e463c9c90f8b910401038e2ec844b01c6413c3b196dd063120f60c293b481c7413c3b185d908965b748e782750c4617643e285bd1376217c2ec80d300663f2c07195352dfe43d22ecc85f0192473c2ec91a9239e413c19680c521450cb612d8045065917668278449232203145fa432d85324e7a172c4bb0b9d0a562528493172108de1be81468403311c8e780d323be10e4b7041ff86d60b92069d04f04020a544438c1301a625c412a876329ae1f9493b8fc52686221c60980d312e20a547e2823702ea09543b194d70fca208400f803109d613c42ce8f6503fe06ba14ac887107a09543b194d70fc61f64022801f006211f4a9a950b1c9604ac275823521e9034e069913283ff04ac11a40d381a6304c062876304aa535c3f1888309d61764a9540d38ec6034c0ff4201818a304a0ffc16d130613c487a40d3907a304c12a876329ae1f9441087e30fb21fa40228887073610fc00f803101ca08d4095950b03fe0cb44c183db07aa0f3c1e1813d158a28b45358a551c1a382c70386bf069e257c1f4889b0a922a1c09b813f109624ec0d48c65100e568c50892a901a60a520ffc01f0062221c11a8763008a0954a6b87e30fb220f4095950b18261f9441087e909da13bc5438563027a1d8c12a94d70fd21f944108c13107a01143f187d90256542c54385990936128c2ce8c4314fe15243ef9243268a03943f387c7105226f4443839b087e009c7058e09026e04fc63280c1018e05d40ca91cf261a568c0d68201083e003c06984150ff224ec7ca895f03fe184c12682c7059607549518f8305123f3a632ce0918c92a1e2a4812b094610fc013849b035e5cd40ba80c118862a1c09e8e09026e04fc632c2b11f2a15c47e84c43827a3f1241ec44b0ec6304c41e80c52db925c60c88236907b112c4b891cf0ec6011412a94d70fc6220c22c85bd1c9613ac60987d9110e00cc00f803126ce439c11a80c502563ef404395f9043e457c8a8883c9827304c42f497184aa1d8ca6b87df0fd625c2609d0a304aa1d8ca6b87df0fd6011444393b7286e05d48998237894608da5fad3652125221e8278887089247dc5f7c44b018e045406496dc9587019c9ca4a37886e276619985fe910f413c21c91cf10be477c12a8493093610644bd89bb018a221c26c89d929ae1f9c42382d50526428c8ef849b092613642cc94d70fca208458881750fbe1fac25284a300ce4e544f08aef1d224b3490d49d98b32473c8ef8449212602c42d191f0910f221c8e7825510be26ec0628449059227648499363248d27661648045273e428a4ddc439239e477c20c897b0946124c224801f093600c40658a6709b216644ec87e70fca26ec437882124ee2c440d9817500fe2bbc0b98e911f8a0de4b51944493b32a4ca6b8fb293771064013849b0fce1f94423882105aa4f84588498ba5be4962443c85f04aa221c8e780c729d20bb417180c914fa276c50b898b13763d0423e8aa09377217c12a94d70fbe1fac8e785d51c16381c7a884bb2abe2fba4c5c4492072424c7d98a930fbe1faca1b95f5035247c42d18ae492e3031c4b8498188ca2732301c2110c0525c622590990192112c2498fbd15de57d490240e38896473c7e5920b01c6487a45fd3ef14d522e645c89f10746289245cc39f073a27aa444c3a3074a2812443c2bf23be10e420c8a7c910b0b3c4f8485f8896482a3eec4a509260a1c5c847638892) (ReplayFast.packedGroup 6 0x33bc2bb430986122c3c3cc8aec86131e3c3c88ae482cb0d1c2804161894600c40b2862f02c10b8622784492c4504ee09d87990f062bc20fec033003e1bf40fe40e385c2038c57242e18f321e5c585413b96261e14572412587ea04ec09280d30066007c17089f9150a1d0c1ec83db061207d40fe86d327421cfc5f78a7c861304ec4fc8a85024a1d0c1ed89a313e10b864fc83f5027604940698033003e0c241c6874307b20f6c17081fd0da625c439f42e1824a1d0c1ed80d308920b84500879513f90e3618480d302760802184c3f512f60e342e6830907aa564a184c5cd148e0c243808449003e00c43678ac51312258455589ee9313113c224844b0a5611946328aa88613291c09285e715f61b1c4f181d10612034c29985a115d90c26224844d12c20c2429186cf0a022b6407281190bb2284a184c9610892007c0188ac515560c222f3c44f0892179a2e6c125089e11242e686cd0bbd17360e28033003e068c0fd844f0892112c38084650d9e2c142e6852b188e2aa22e6cafb0b5a2b1452385cd12c10e36019801f13120e340d181fc8bcf1b342f3498992f6281409289a292f70fd409280d30e8625ec3c183d907b600cc00f86cb131207f44fe89a388920b824bdc3f5024a1d0c1ec83db0066007c365898903fa1cfc3878449140e292c4bd8afd0c56271a4c4c44f0892177a4bdc6cb024a1cfc3878b1287eb04ec09280d312f6277c4cd83f50f221e144cf89a311c31b2c387873e87eb277c4cd83f5034625ca1fac98913be266c09d897b024a034c25284930892007c226849b00620c1c1a789eb126a041c4fc899f0e861b2c1cd85010e7e52344c18af30e2a268c36480e9109a0f744bb878321b2429442582550a92201c2b483f51176182c47049f9824a034c224872923e527ae4ef85331335277e09d897b01a61e544c949d996162c4c3b98b0e93af1e344c44427884e552c8dc49d3879a49ea4e8c3ff24e9271e0e99156937718a44fc498f82d210dcacb83fd1d212606502894194021e1c4fe462f8b0a250a1a3c01f0062041c297810e85c345748f9413b827653a409d8125089218bc17480c7068e27a417084a5089e126c225898f146e19da1a3d1d5128209a41a3917c8c5f04ec21c429593c62becba38a4684b32bd43178b0e8277112409291f302760964177915b13250966224903312de09a48c5413b879e0f4c224918b024a47cc069903304d21ca45024125827609644c083ff24b6271c092843908923b9c775821f003e009c14a82892e2602547d6498184b22604252844f0936112c4c7867713b226ea4c0c981138e034c22491f50d06462c14d8a169303096409d88cb87fe0adc199843a886b1b54280425984b2034c2248eeb1dce27dc4c0820084b310d44e388cb13e2112412c91d2919704ec14588cb13a6129424981f10c81232e4e989c7086a049431180d3089e112c31f8a7714fa0b2434189d1141a07142e588cb11a223f4b9e8a7893a7049410f813b0066007c547843501a61124542872d23a52746069959317ea08024e3c13b089246da0e5cefb0396073c51c49c5950a034c225820114fa25343c68a7914e611a42938a6e8bb317645544981894a124c22784490c8e190414482ea9273103c941485f98a2217c5f582a522e1217e83d829b21051bb620e84232359049606981250dda217c209836f06d621b63b1898113c5217e069820110be276c4e6878f13c51bb609286ed027611248db8ee71dd6034c252801f093600c44fb91d308361d8c34191f50ce61c3c4f29339127227345128a6b06e221b44a349398892007c018836b06da27244e8893910db04344f7476393b60dac53e4435827611248db842301a5049637684350249096612c918a886b034c09d8449236e3b9c77589f723a6106c517843514fa2a0434187630f2647d43878a73131e195a21ac44923a604ec8db80d3094a128c24d80312cea10d433b840107fa47d40b386832eae296a092c6ed027611248db80d3094a124c68386470c8208044dd833f10da04924ddc13b087504964eb8449004e126c1ff8403080227144f381250182197462746ed889e112c23285ff06661bb44f180d313b6341c4c0c78713bd1bb62f5813b089246dc7738eeb01a627dc37691d308362602376c44f08961bb42ff89f706664a324c0c44f0896260453c498f894a113c24d844b16f121b60f6823c90bf0dcc68346578b461daa2bbc6eb0e1e2b6a21fc34f0aed0c2607490ae85d71b342f2413b988604ec32b84a509260c243228641050a10fc12a885f0cae11248e991f52316022481982eb0caa271c9a5443f894a124c621813b0cae0c24322828504aa113c22585fb089210fc01391d323ea462c044903300864d749a5898f23d61f9c3e3816f262a37b4847465788923b9a184c4a50926034c18486471cb2217c621844d2a7a339432b485f88923baa32bc0d30612396432b838d8066007c1c646fda74207d232bc4a50926034c09d83090c8e1c54225844f0bf6310c25184490062226c32b876310be1bf453191d323ea0e8cbab86551346292c0b38a1f0816521a42fcb030ef62c1a37ec4490ca647d232bc0d302760c2444d84a50926191c38a844b089e17ec2248b0b15fe2c4c52d877f14fa195c1748a168caf091c32e918e8613113c224886d0c7e1b34177820085c3)) (q (ReplayFast.packedGroup 6 0x1e843d48aa914ce1adc1ad86f5120e244c403887b05da119419a833106ca0dc4514894b075606944d881570b0a264c0ce8a53028a1c2c1f4838685db0afc17682e713ea283c1d68c3a88cb2a841df802d154a17cc3d48a67094a113c24d844b0f4a024c2329291153a083433b8a0f059619548e647a5805a2a9455083bf0be61ea4533835b0f421dc43d28a8d15521adc55084a50926113c22486f5120e243c46888cf0f6e2a6436c92950bca07b432347b78896113c2328a9d0c52573c9158a0f038a525a3d2c94b14ce13ac0d2853b0f6e26c22f9c0d30f2a299c1fac2f113f500b60168ab10f4a02441fa8aa8805b0efc1b9802d15520bae3d58a2e805b12941df87491542124c39182eb15321904314802c877f2a844e783bf154a17cc55480910ee21ec43d28a6715620b4c38283ef138a5d3454e45f3877e2a9455087ab01a60fd455887830bf2299a1dfc9cf154200cc00f8a0715320efc55485f301a61e543bd8a671562100c4e989eb145117ce55087710f42572c55889c5120e26ac54e43bf95322a8425284930e4602443c395bb0c521904489887b005a1ea453397290be625dc51489f514a60efc51e402d95422ac44e2802d153a194c90e4a078b522a8406980910f2a1dec5548a6715621b4c2018577065e27e607b82bf087527c65608aa508a62bda1a3ca3b068d21e61ad839d10f1277e17f86d70d6527661d489ec93af1ba472949d58e1e1b2c9a745cd87de0fa453140e381c629cc540879314f904ee2e6813b14e5272636a8576938b113c225802d0bf526eeb2b8fc69357234432988fc93131af44c4402d894a007c0168027093600c42258c0d181219ca4c9c585173d180e227844b0c0526261aa94eb26651ede4c0844d089604a428f85a50f6d2606117809115091b3e04886cf163d0bae2528493089e112417586cd03da5dda12cc259140a26ec4fe425984b218b43158afa92fb1a6c3b4497786ae0fa41d0850e85d7113c22482ea8b9b16642e6496f807e542a4aec37117592506226897c910f0d5c4d5484d850e562a1a9c353109915c6221857082031bac080486d89624f92409c3ad1a951f763c18de28ec713345e6472b898611e2250c36f0941182626392a48bf31b2c557454b899a17e2251c4032ced0246391809087fb5b04ab343bb8076204a1dcc4bb2d710e9e303860887231a0c76d424780825a6a100c0730e5507f6220945e83a700ecb0541cf897a152a0b0c091045e2a1417480d301222bb41178a85150e1294019801f0936112c33b894d15f605844f182ef140a07e40e7808882c3113c22584648123034c0488ae901220804367822f01a6124c227801f089a009c22581d3080607f4552816106fe10ec1b5836d10da257404a807f048e28649178b031f6e11a457783fc848f024410080d30d9e074c201843b06c6290c117836b10da0d3421c839b07222604abc899a82c302440fe8b0b01a61b3c0e98201094a124c17482df05de2504323862d074e058452e824723490586201871b07320eec0b043a7947a476c1d38a5c83fb080406986cf0122074c201822f0d6e1e1c55081fd057e128c21b839b0ec6276c1af86f7120e201c1dc895305bd0ee606982ef12820e449558a3f0772296a3b1c20105e207f2251c44f08960db43b189592932081410382df245e2bfa0fec0d30f0e0804367809103a6100c117843908760e6c1b18763147e214c4c083cf1529074e58d87871625072e0e589d51392074c4e1409183fa14b410086cf024a112c3ee84a30122271c5648a4b27422534293853313ce2c1c56e896506a2221a3eec20103fa21a434d8a4483fb080461c80d314aa08041b786cf12de12843748403086e049415f80f70fba00cc4bb85e705064e84aa281fd0d9a2a2c4eb899292ef049406986fd0f1a25c64b88ab68dc30d441c84201845e034c1008a730f1a29f2100c201045e25dc5128a67045e149c537852d14d604942298a77274227144e6853306a2251c03f86e092ef068c100c20101a525be589878d15e120e64b783a712ed1c860f6843c87fb147c56a43b986c60ff41dc84368d9f1b3c069874913b21dec3ba8b168d9f1d2406986cf0e4214b441c84a31312291c4b0c1250896149c2998ad915522584229835315f64e844a689e3110e2c12251c52d05fe128a4c4c0d30eea1c842968839024a112c51f85270a662b4455089590dfa0d4c9d0894d13b62bfc443c07f08d21b8241ccac50eea2af2390c7210eea1ddc5724721961e1e0457644a38dd21294251801f006214cc3688adb0e420ff41dc9487021220e2367c22f01a62a143ba8a7c845f034c1178749110d0c26562845315f508be4c489df163e034c227844d08961b3c9d086cd129a278c95a8b0506122c3c1ab82d3040e298437285270a660be41f48ad912c204642f4882b0bb208ba4f7c8d111f91b3e4ef86cf155127ae0fd97468d9f068c57d81250066007c2298ac50d9e1c040fd829493bf034c18489890a5a277c069878f024a1bf455049df81a61e3c227844d08964e84366894d0a66221c55e89db12b22bfc29392b50d820d5c372820715a2296c08c82f907d20e842f4884b109a068c51f49c795622bf42298ac893470f0c51e498981a6104c100497b881e578a4b8c45315c11bf657a84531579173609d8a890f0229f21fac6cb071b) (q (ReplayFast.packedGroup 6 0x97c6358c7b0592321212fc25f18d20b2c638425f858e0b4c63e4259965606a40d28b2c842b1b6426f4205912a555ca41867d2c2e1494b8b41f98a922472079c2a522e903be079800301dd07d603384bb2662000c9db41cb8a0622520b0c453063104ee1ab850e824b007c10a821b0069048e19f854b0edd048600f92d12e221daa08cc19d1869040e257970e81c74d8cb8440d38b124b4204bc4c3095e11dc739847481235c4c8e2408b81420ae2019c2e52315009e1738b1c803f124c24d84d9003e16a4092401f804e007c0e5898080631064399402d80ce554200fc121003e14b4045401f820602440188119004e00cc00f802d057e0bc417482ef147a038c12c81f91e2e3c6c8ed91a50112025c12f8363140a27f44e18a0113d227b4190883906be56ec10283f101fa241c41785e9025a24fa018c40306de1e9c21b402d81220464081840312ce10e456b84330ee200c41b1836b02e6034c0e28983133624d4016897281a7112421e896b0111025e2249633087a048a048c1030806009c04b87a901222b140698a47290e267a069c7a90122009c4b0808a812f040c06987a7012d034e201802701a62ba4250886902c225f208cc0270232129424982ef0c8d046608184a10115040e01386cf02421ec40454031803e00c40868b09003e00c45344027804e022a016c0e91311009e2fc82a905da040c252801f004e126c22582df01a604ec299852d0a4e00b40fa894d2742179c3398095038a0bac08c89cd128e29f45378a7900fe194cba241198dc61e0c2e68a5b12b22b4457f89db05f20462175ca8914c62b744b289e7160e173417c86e7023301fc1ac8119040e26a4a4f42df8f56048215ec68123b9040e252849b0896048404586e90d961eac17680d30a5a0d1c2bb89f705d60ccc198836906de0dcc0fa894d0c7e19cc08182df235e0bcc06382bc85d70484175808a8207040c53e89db059a27f2081c10313ce1e0c4e643478242022c3d58cee85db0c0438a82ec86130cbc07b82bf08650bb637486cb15b50b861e894e885bf22e452789d914410aa6365879f071907d601688bf0dfa1e0c4e3410385a62212045c1cb0115038e17084490066007c0fa40978116038ca7f808b0206113c22486d30e76177a045c10301c6113c22480d30d9e1b4c609829501160bc41b5843b08720d0c4fb85de8117038c0698c1302061b3c369802d089e112400f8027089617942ef863f113658cc40583cd13a60d0404580952dae5b7c1328096852b0cbc19c89f8845f0a7c0b2c045273d040e08180e30926126c26c81650397126c249864882cb112400f844d0062034c3678c130daa0aa4280852f07a6229a091c1cb0111040e07189c713e200b437e877b01a6040c2d487ba8207040c07189c713e200b437e877b01a6124c24d87af09b1040e07189c713e200b437e877b29fe034a071c02d0206038c0918121061202443d488bf0b5208ba091c12101c6040c2d480d30122260458b8afb08061ae4091843b12a60afc17882df13c614bc2ec87ca824726040488033003e0dac1b18b930529038e08186eb094a124c224844d0e1e0d8409087a101c61b54a6d8741068e1402071c1210f42034c0718103005a1bf43ca89f081c71bac3878361020600b409180e3147228942298a2d02ca1e8c17680d282cb1b54375870f06c2112422686f302c90d86227844d13bd0bb651f87931469048e08189f115020bb44e440e38e1e040c01680e313921bf445f84030f46034c3c989712462048a154c4a5092653a4322874282470c1c29d94f324b60e6c1e882f103962022071c3550d7a124c24d82a901ee0afc3508339065e00b4069843b01c5040e08181230e1e0ce4249849b09b21e8432b40e386721c3c224844d0ee2038c3b592390b0215bc4d68a6f02361bdc4e58907122229ac95092b90a221404297847d01ca04cc4a342ed81ee0afc19c832f0f4610ea154c7a109b1024e049956485030b2c61d410385da048408185a9130107d60fa843c8207100c3d48091162e0d541c28a61020653a45668a0511120aa2081c7a901221294249839b06c2191c5c7810312f626fc1aa84a5089e15bc2c08ad9023620244e581c5158a1b6414043858f520244227844d0e364ad44a1862f24621b642b789bf15b21f4c56243618f5202441779579133d0bb6249849b05da02441b087a909b10d8617680910f7a16a404842ed948e1b6c227844905da07c42f242ed8db61294249844f08925dda154c85313c5055e1ea828e82471b4c2bb402d805a0486249849b09b100b655083bf005a2a941768ab10ef6034c0ab835b06c20d54533894b14521ebc297808b15522a34091812115220aa44d84157954a2a84558877b01a600cc00f802700620e1453382f10f5e0dac55486b70e0a1bd44838909149a23344d78a0f07fe10cc1cd87330c5a27d41e78156870b2a945508ab10ef6034c227844d08261ed437c89071212244c4688807149a24ec43d838507360e1c52983010e2a0e7c51486d70d660d0c43e439f870e294c38a839b1562129424d83a913ea24bc35d8679141e2a6430189b515390e1e1ce839f1452213c4fa438587de1dec21282cb05a2283c4fa884f125e28a452986bd2b66257c386959f070a0e1c3a8957525de504a176caa1077e00b45528033003e009c01885f30ee2) (ReplayFast.packedGroup 6 0x211c47587eb00c928a613a930a938b58c44e248dba81e3a5476948318b8e592ca1d4135a51e503c09a81a0839b073446d800b10612896000926894430c3c16481649073110441c975c943f1fb405a4a1d8f7a100c3d94a199072278250bc4bf117122c63ef87e5116249dc31395de917300e445c4935899a24d2509c72307f92846a7b968315cd0bb63de82ed0f751ed6b9287b4941f1ce41fe42fb897a50b417d4a0dad12093a2f0c69f0bc1281e67082c719ed28160978b469403061475849c18c0e5ac24c8c5430b3a544211dc20f0475209e01c9520900b04bc5d9442d801e209a214c4bf0b9d0fee2168429135d019613a86810c0e0a7c2608991049249a44e089e127ee55dc33182072a6e01941fd880493fb087c8a848398fea142a2e6c839280a17324fdcd190ee6345a1d0c3a11bae362a4fcc29b04b61aec55f49f789824fea401d67f1006511a4fad4772d4d27c693796be93db0114a9049eba5121d9c38c83608bcf179c80347b1a8ee1ec2175c09f0d0612f417549e98e5a54824f3d34b24f216c24f1cb7300fe32da3eeccb1252e33423bfcd170efe33da3becdd50fba1df43cb87851bbd1df63ee8dd51b3a1df46cc49df886a14fa4edc51508e9276636589a893a736a46b787831b5d273e6ba8db70efe36ea3e5cc5b0f96308a4e6cdb71b761dcc6dc49cb9aea1e446dc45a58b4a596a4bec7951b5525ceb35897c92971274b4547258a8e1c92227c09f089d1bbe363946482631af409846e18f1a25ca1d0c78f07411b26375894a842b1bbc10a43af875e1b820fec09903f90d4e36483528c0716a443645d38ba6180a48fc62317d11a26029868891571b9c45548d58d8e247a098c13111a922b61a788ac874f1b941d34513874a144a4b6c68312d9142e04d850a93931bc461749c789f24e12433c69d0d4e1d0230ac7931aed0b0694382c1195914ee30a886689c31bac38c86b309ca138429d42b593a20ad236fc73d0dbd2716266806f12c2152cafe49c380de25844cd49999b9a26646e749bf9b0e342c1668cc2936b154462b431586d60c524c9c78d132526c601f8049008a3caa4d7c4cd0a9626b65de899a93574b2c3bb878919a91eae4d587ab18b61e5c61147ab8f321eaa4d5cc4d18961e5460e49a983461c040fb499f9ba2373c3bc8d8693374efca1a834a93331dcc6e849478a96251a2bac5752429049e093803493271e4c3cc8d9e931336f43c98db89307133420595fe930326046118bbb058e2fc24c0c98105960b245d7498197560b4c5f1497d947a50649244977979e25dc6e987951b1525de3c7878d0f0e36224b9c7990f02368a1d0c7750f1a3632129c25317f230041d08bfa8e8f4b2c3a38cc492e3103c090496baac63d24630496789fe042a4b2c18f2e5925863778e54856b303415a867892bf408c8db8871210d102e207840b0cf1252e36a92c0902730c460b879518651f766ea92991b9a1dfc6c343a3929633ac4098d530746358222dd07308b6400c3ee87871b4125666d687871b55252e2098d4d19d5251eb1593bf244d24fe097805d281124d651e94190725244e4898cac924b103ca3e4913998e1de466449118f2232c2487c5f526f91ec60c287b0921714d405248cda976574a45fc21f010122e602e883c914f2c643d4489b903a206c40887eb299108de11b919c9113013438a4885a85247aa3dbc4f10f6e4e9243ec271124921c688897372389214e14586429073014427b8c0a905f58b4379876b18a51f4e107823c862b0a2418a47cb8efe317a3dbd6250ad91ec62cf8ea88f5f13e429f47ab8f263092184c3390611066e2c7819b0b191c962d087250ad111269a995308867112421947a9884616840d847a788461e962d08d868f430a243d047a388460b649f081b08f430c6c97646a98d521a6c2804751ac5a5d542ad869f0bc91c6e16f86408e2b028c06d80348e1717fcb5a86768e0b028ca0383608dfb5c548d746f98daa0e1c3a046f788462eba37acf3b2e26408a379c33f0d26258a36cc2690d9f09d47c241bf850606fa35dc7e11066242a35cc4f708bd1ade9b2918c8ce309c412d91848caf472c19691a48c93096c8c741118ebe0442317c4eb0a6d18b62a492f68c2b006ca72449f8c36127a301c6192cc117e60928c08889f151c22745f3a80a11722f3c257202d1766aba90108b9b12cc58045838e92493a2bbc25513311446207972c8a1f580433b44dfa4ee137a286c0db0219137eafd8640895b2c541b0423782f208da252c54106c111262688448893f154c1b0449b89a6598a160c2c11a5d124e144961c891f1554b7444498aa6187c1b0441d8892473c20e91ae88d71b94373846a891313446b38a7e88cb0a6ca12444f8c2a2172226c01b2899112e2a2850c8893106496a44378592336a219c4d117fa49b41b0442590e257ca1f8d41722e10fbe04e9452871f0e3c24f43e9870e156a035c679017a53e200fc01f00d50efe00f8ba28407007c101420f803e083a1d6c01f1ed10ea600f93ae873f007c2c1438d803e19c21c3c01f29250e1600f944286d3007c9324361803e12b21afc01f246d07ae00f81ea806b007c01a4357804a3bca1a3c71f072d0c86244848e85f7239c76142f3832a30d2176c66f26b50bae308829b2cfa4c0a173c2fb05fa1efa16fc3d72b610aa6108869284bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173ca1490b88b9f173c25f90e8856b2f843f29277112a146ca0f95570bea13340378961009e02b42788c2d1566467478292150b9e27142d4970f0f5a120c24b82b5142615aa61dc895283e140c2668c33187350a48634c3389e22bf402284410c1656043ef8997238929564d88f3b14aa507c80e9031201a2c7481a4a55899a2954a0f8fe5185a411252ac4cd283e408c6178a55185a3f62617cb1d208530b61ca92fe936303247d68c13019226c47af80c909e23f1c7c79581267e1f7c3f28fbf1bea1fac93b85a300b6506c4488fca9827032479d4a8b8e46116a39ac7351515302e172918e9813131c258861716f3314c379812090cf1dec6bb482f898e185c0aa882f12d20a1c4334963898e185c33989632c51219e433973f16f251f21a3d66b068e0d82600c69f2d9d2fe6305826914352246448973097eb473c1729190885310a48f54befaa52129c9c74beb8da625225f4cf8f08523efa5f1d0bb05ca43221dcc4c70eb6169c1dc4bcf81462ba41df4b1b82f229cc58d4b2d8962185c4b483db0c812c86ba98b948bcb1b4c2d985e484b309645908b2d17290fa61f48360979b314c379947c82ab131c258861702aa20bc3204bad98a61dac4a5833f0d252eae25f88b91f752da699f920292672da48e440b5897e1fac44f80b50afa0a4c3a4879a909b185c2638bfd09622134143893312962b5c369943e9747185c2638bfd0e0a520a5cfc7ff27792e4e275867c971f130c1ca4b69a6ca46825a3d13523f25cdc90b4b2d83562e7254dc179030a44aa4bcc0a302de25e248bc2bf122e2a6a3b2c765092e131c26b840b29f12caeb8391ea962306141ca881b16212c7e8088a0120152c7614c8185097e150c05a93210fd92b8e57194491e6d2c6e40e87a8916f4e6445b87a89633210c16b4b1786165bbc3aa47d380da1f4c04a4b13a3fe2c3e82182e523392c2e0a5900e915f2a8c448c497102f169c3ad89032d560c9230fc4230e52205a1dcc3b92ec2129c44888af0b25044630f8110961300f401d8fd6914349e40544473914211ca583c4c300de5862533d0c12de63f9a473d0b92de63f8241cc175286e45ca333c5431071072e0e5901e81d7010414f84c10d0209d45148bb511ce1f8c00486670ffe03ac17b8a66960b5a5c7e74b0381124dac8ca4b01a6d6465a57fd0cb000a42d257ed009267e45d2473d36111cd2a762628a9c95f7452c271917495ef00148b84af5a7fa280c7ac4005854a30b413480052b7e02a2579c08909c63e3a578c18514712bb68d284e723e52ba62ab85592a7a518252fc55514be3b12572c17924964f7a570c3ef0fda517256ed0c3144a42da079c29f01e52b6e8dc8a2523192b663038e60941f5b0450747c38b3a1f0a46dc8db023d01ae26a806a94df05a453742fb8d020bea465c043284d138e26084e285d30ba446548038a92200a48bc2bf122d252e253894a95af12c4a3f4ad589624dda569c4b1274d2b462ab951a875b12c41d643a989620ea2382c4b30e09134e303967a85e7134c1794acd870e1cfa45fc8bf03f52b2624a84d887134f741c44ac59f2e37bc6f88a531f5d2b069b58f8e88f3130c23c95e7002e4b8243bc3450bfa21da55fc0f71c3d2af669b8ca305a634aa55bc18502f23fc24abc95713d62e1a4b6d75d27fe25b2431c863282d290e14f8a428b9b173480847c3888202649fe87c30fbd2a6623d8e2285830b0454c4a3b947646d2558c5bd2d3906fe0b481be8b9b1d2c80c4279a94a09e21c7d41f21d505062e681410e6e0e3a557d6ff2c2e5512554c27b04d245020e6c299039a4952552d2fd0a7d2a8630593248b4b15442d24a999532337a54ec55506c12a669f48cf285d7150c1754a5d94ba293e14f8299234d292e9fe8179149d106e20d8a4a93374c440d646e382163f72333c6e30dca199a3e1c89f0f85132ea0e8079002e008c2658bbd055605a41c594ad13351f0e2a196952785099e30594390f8505361be826702992a560ba9732915b014c38a41d3915a074a548d1cd054a45da547cb6716de0e745b449fb93f61dd43bd8d1c951b0d14b1b4a8b8eb21ee2544c07f1985294634e8a508be712cc30d93490be529ce3f088112c760292271c61109c507e60bc81f88e3b1c745394a87a9aa18ec1294a7d8966175c53e46b9a68e318c35c4a85854a404a540c3ef111929f69c98704891f3fcc827848f208529e62a196708643099c1904a778a5253da247c517091d0a5e9ef8297298d29ce38f836094df236c7004a6b8d02344c14f88e310923af20b8c59d02e129a62aa916a82e306140b8975c8bb3411c2ec9000915f1fd44574a6780ca28a2531c54929864ff2530c27104b645f2522ca452119297683f829b2141296e13892da94ab507c8084a45948a479a529c27500ca029a527d24527ed245e48b8ced2a0101963f380650fbd292e13880412af915de2bb87ec930b0a7c14c9198891b096c14c8483091a2612404c8091ab9291e68b85990f2e1e2461f8cf709463462123c7292616091c3f2848d2da12916512918694870a948044a3fa83e4702093c4772ab6049a418c04b106128662218a1892cf0c744b34a3ba312289614f84c10c22096c35d89850fda289250eca1d2dcd02de3fa80b694733b8c0544a379632493251ac87f287528b60379226885b09ec21695a280cb) (ReplayFast.packedGroup 6 0x6c42d495f30826195c391806707fa40ea016c139027a11047f690090b3a12fc04d860b11623b3c57285a90a0618ba00ac4c7027200b481290450b3a00548ed8b11016240f200ac4bf204a150c2ce8e351c6238cc71b80db028a04f4026844101ca026c769816927e64014083939b0212012c18384eb09f2192c80a86b3053206dc3b19451106e005481e402da08604e4016844102b62c7c0c284bf235e54b445a87eb113e0bd42818a2d286e407a0adc543097e2c74a1c931b235d00b606d813d009a02b4769816927e607949cd810909d613e40169021200220c4808402d830a00b470d8ff90d6650ec3b1887f289e403a016c543097e110458e9439146a3fea00ac7ed00ce00b455d8825002a1424282856503ba1fdc4ce413982723a140ad90d709be056c86b882f02b6123a417c13909622bbc0ad8139098e24d47ac90d52c86032486e8609105e430a49ac93509bf04e4304815b14061f7c26f91ea905f137c41749458b3a301a49ac139098e590c09c860902b63cd481890390192137c80e882f90360ad240ac8152be50a161428ae88ebf1c8c1438ad682b7056c742813882b7056c417875e915f05e43d4482f827218249fe87df09be43a23afc15b1fc5146627894c50b3218220adc13909622bbc0ad44df8fd6166425884c70c2e0614a2880b5052615043cd836101462b3c4a2415b82b604e425886170c12166427893a5140616f426f87e482ab131c30b882f02aa2f3456a415b8272131c30b815b0fd6227c4c3904282b722d465e413982b647cc0ad90d70ebe04e401d815b0a3202943f292770fbe1fac02e83b323c64b1c45784951bca05d41898483256247da3afc15b206514660ad90d702b614648f589a10271123e49f903082b7056c878848f02b604e43af805d26f20a0c28b92c7140612543f28de52dd220840ba956d243d1d7e0ad904a891f056c878815b0272412c4d09210850711f4903424b84d2576a0adc15b050604e403d80ad0496032c056811508fa4ff457790e10fca125428b92771bca5ba40ba90f52de20c4a125cfe302b704e4247828300ba01ec05684f114064e949b987df0fca16f4b83847d0fd649dc45787fd0196507403b80230a2e168c26882bf01ee2bbc24a84970eca37944d7858d14ca092c3af8173126a056a3fed41b2415123e141813909e22c3c2d1856f27ca125409787fd1bca123c0ba85a12ed6506a587d41115eb11f481d4a31831a575a172c4d108fa25bc5f787d485070a0c8748283027200fc02e84bf107a11042a184bf2bea589c3f64283827201ec05682e50a32032c9d28a030fca49dc3f187ff0fb21f7c92187eb2e0e16f4278803f00ba46740978a23283602044bf80ed224e485410f8307019a003cb8781f7278e125414183791461187e2d0861e8a33410c172c93f0271091e05680ca827304e47d68139048e3edc28c82e502723d7c5018a1387661f7a40bc441102e3efa28cc2e50272091c28c8f5b14263ed228cc0670976011462a883d1eb90b9679d81398a3247cc1238519019240cc26382e51dbe3b848d990d314062acc3ef91e90fd6227c2d4970f092a125c4c3813923c10b9603382e5236e09d405487df0fd622bc5598bf485cb019c57a827505ca28e40c2918895eb430c8a691b49163182c58e8543132e473c45a92b08caf5544a0492f9280116968a691ea8a33091c28c8657019222c487041398eca1d6c2d28ab92dd23034b1581390dfe277c3d94987897e06142ce8543130e5142458cbe321960cb485e481789e24e942a188b08caf091c28c80c90cae481c2638a150b46205cb87875b0b4a122424a84970eca0c9460686792e7e19cc2c681290d5e1a7460781390a02258240bca030fca49dc40b8a559566482a40bc817239d285650187e524ee3b448ff4a1389e24cfa32bc519048e032432b8a030fbe1fac03387e524ee284c2d1889109e2506c8e7832d23510ece2d184c707662bba509c067229a2c4c8e243b3892a125c1d949c5961e471240bc4f1283514661238fe3209640ec06484c7102e2bbc24b84950eca168c24484f1076621fc45a9309283630ac715904f009e5ba43ad8519181a5cfc339834b027254744b0c6ff0a7d205e8118c2f207613c403394012021143e0b9843918450ece03384bb0fd6222ca1b924702ea0a4c287414ba04240440a5904884e709cc20c87310765091e1238a5512c227147d78f591ef209ec98587df0fca49dc3f584cd072a3eac2d1941d15de016c24a8497102e28547d981752b1a4ac24e2c9611f8e091c52a8961099a27147aa8af528f21f7c27583951eba145c2d1941d29fa14dc03b814386ea050a4e2ca55048e1eb24b0ca5512c22254281941f099a22124b0c8950a0629542668961283e26c6a14921092c3091c52a88950a06507c3d684cd285243a23d6d707011209ec4544429a2965cdc87d42b5830a4e1a123c9b114aa0ad47d68fc71f3a2f843ef87eb0852168ca0e805b11223d7c13a84f11f961a14123442997d23e7215aca5513620ad48f98895283e140c26687ad085250a48c44429a83e10a23d6c4cd285246d215aca5513620114a0f82b50b9e1eb485e90eb053254c492294508f5b173ca0f84cd0f5a30b48cf47ad808a0a64a9887df0fd6514490845cfa83e225428184cd2852471a15ac895283e140c2668c3b056a)) (q (ReplayFast.packedGroup 6 0x9464da896882ab4a147d64007800e12c45778251015a032c00384c72c860552128c007098e185c05680c904a20cec357870a84a3001c2588aef098e0324b2180150272094418491b323d24784211854301690c2600a84b115de0c24304859926ca462403384bb0886026c0c28543277615dc51c4309898e0324b218015027202b48e791b50816150c02586ed016909462588aef098e0324220804504a20c249fe87df0fca2084304859909622bbc26396430c2e02b428492050f5205e488f80a300960d848ec83578a8227a2184c4c72c8603242588aef04a20cb41849181233a1ec48d44251888209448de83498a125afa128c0450067019c25d883d2389001e0038ee70066001c07b82bf048d00ce00a8007095600cc7768edf04ea3a0451c403389564ff43ef87eb071609d477b83b315863c12003c25123c6001c00a8251069200cc7d7803908924632019c015000e09440194007800e09448db434984a2001c00a834923ca1adc8dc4349815a005400384c704a20d248d9835704ea02a42d4855d0fbe125c3f5889f130e47842b2c7650ac90d261a48251002a09d400a80a914721f7c0c283b323d50d2600a800704a2160c1d983488b070054056840b02720b948da916f15e109460038251048d123e7cc8a172379094609c8015000e09449038251015a123c57784970eca159452a91be8acb131c3ad89511205123e056832105ca123a284c89f0fd6265c26fc605130d123e8ff91d7140246fa190d1ff2e6e4482128c0450976019c12893fd0fbe0ecc41e921084a309448b783211426535a190c04500ce12ec41e89c484a30944184c0670976011405682e52ea64ed2172c4c7027a013405180db022205a408394af05222ff43e94007802a001c17280c906121f7c1d991e286130c249428fae86134a14b3780a885cb001c00a80ad022a03242d1825109be5b7c02295810fca49dc3ef87eb04d23edc02e88910ffa482c22987290b421772128c3b32d7d001e00a81390192001c18484bb0642005418491eb00ce00549dd8af10fda09a43f092851f11001e26380ad022a094417284df091e001a26fc2831f71001e00391fe891f09a4b6f4007897e137c9ca8605000d0b9623e8fc71f7e3e9413e8ac284a302b408a804508825b7c247825105ca182cac087df132e47fa128c4c7015a041c088825109bf535c3ef87eb113e261c8ff448f80ce11f47e38fbf04d24e52244c4eb2705102e0fa910a877309d413d914886931f7c1a4438b815a3aec3a741e582d207921abd1b3156647a21a4c42701510c868f688b91f5d0c268f08a171f510b969fe87df0fd60b9475b8fc085cb57d423e920085230e2c205815e850b13ac420427990fe06fea1c9012802b005481941119da65914537852f1591005600a84d112420444056928b2096005408882791e76507c2d184d1015a136424a8765037e5ba44938ab8837f06fc8208b0b203d06fe1d981be84f3412c09c801502220a14a60843d05ca09e414885a31a12134405680cb283e04f426c8b51092e069c0d58c7719ea10e4760836f0eb61ecc575973e85cb05a4146864b17a50a1600a8111027213442aa85a314fe0aac79d84d10aaa168c53f8a3101b604f426c96870eca0a3c17282ff06020a12172c13d00a658c495683570c490aae029855501b60aac0b48e012d5e52b4180837902ea3cc479987c115c50a163558e1d06121d141d1414d829a0c82088c015182604440568199050a40ea0ccc5a327ca50743b2849500ee06646f2428588fa0ecc1dc81bf916a0d22088c0151826412c09c82bf01ee168c244815b022240ea0adc5550b4651ac268815a822304e415f80f70b461224142855501b600fc02e84d102220ecc17283b90faa21fc095808524e6116422b821f209e02242de84eb29ce168402981bf159604240d189e5131e25da142c5550b4651ac268847d2076056e28b87c126461634b5485f5158d005600a807b015a032c82180152bea1fc446184bf050a2adc0ad84df091e16742c144df805e2b52142c01500f602b4065815b0c2e12c426380a306c2150400a8bfd057e03dc142848f0e92410c25f8185128a57d2247c4c70c2e1e6c33982e312d2179456b43499fe6412c9cc904e83131104989415ba086005425f95f50fda150c82584412cf1041e0b481e5094e3804a0781a11d2a0d240948967138e2c5200ac0151e76131c06481392c8602b48118107087210740ad811f156e05bc5ca415b898e590c30b84b10192107421c897906c2252c2a086090b3204f40268bfd01b6156405a8e25209247643968569117621bc0c48255076e0c1c08684ff2672056c9be418992d22b7c56b40b58c1216640c280b525e5056e2d98640820f18242cc84c72c8602b402581071fe24124211954705324042083c0ad00962adc3048599098e04f402696430a8602d440d88b501622b5c15a93431fee40642758299046a03340c440b18e4657ca025c13d009a131cb21861717fa12c405180db02d23b4c1b094ad2736041c0f2894b26fa16cc38d8968805b1ca43428d9a802b304c00a8f3d1e723ccc58e8f30802b005455b802d204a3fd48228e330b3a150c25f89dd113622d43d481b12be6414c20987230b520ff432b8067207900b68218015156e00b458e85430b3a12fc7f58e19116e277444d9019116a) (q (ReplayFast.packedGroup 6 0x532a11ac68105b256b497d422790b6060e14d8681137a211c3e3925705ae23a42de8bdc80070a6caa480032759004e12d8039097a150c9c6953100264da20a5c2d50ca20b72018c423006104e6112826d2ade194416a40b5a5c24c5c29f8537002e1784366819f25fa0cd4395851e806f001c01b80af895e2bba025c4d10aaa29fc1b44037800e012c09c810309fa00dc057814b0b4208d450182270fca13ac410867d030602d211ad0c71636429a113c041298a1524887848d220902be01b804b027202b405780ca827704bc2119084815f028c003810309fa12bc26394830cfa02bc27584f709f604ec87592191e1a3c2c2d08b15094a531209dc00709fa04ec50180a904ea431a09dc0070cfa13ac08187e524ee506c90a4037809604e40038103098e12fc50b933f09d619f49708037107a029403387df0fca0e5441088ff056a3ef209cc007095e131c26c85990192012c08184fd015a04ec08f816d0272052c0bf92850fca208493b82270306429a113c1791cfe5b2c5d04183aea649320bfcf5d03f23db20a5d12d03f243ba09dc007098e0afc25480a3027204ec0a5921102b7185c5fe8704829712bc26384d90b320afc2548461262e00dc27584f709f602943f292770ace15041b086171e1a2c5209dc0070272028c25784c709b2166415f84a9020613f40a592850fce1f944de882124ee056c970931700ae16f46228aa90bba1ca48778f131e1e459c8d1812f249a25d41319085030605fc113822110ea04ea0adc4eb09ee13ec2b3941b0a823c54256414b895e131c26c859901923d747e28a030e521f9493b941b09d63e3412593168273001c263933f029613ac3ef92e1006e029205acf5d1f8a3e6c7b685a1084605e440793348097001c27e8103027202d455b824700963fc48108fe12092229c99a404b800e040c263867d09d6012a05ac0ad023e001c25784c70192136455b816d0b322e8405a8ff11fc2158479c40b5897e150c0ad8235016a08dcafa893f0fe23f547f388c30f0659a211bcf411e563cb43c188c08273001c09c84fd0206410c05680cb0146001c25784c708c6056c11a861727122ff42ab855914fa2134af09316846b3cf449f8fe482b716740c2814b103622d40d797691fce04bc7a0414b8fd6227c26f8a788273001c0819483019202bc09c814b208904e600381030cfa13ac06484c7009502be02880a31812253c5d1404b8b3a150c0c294010ace019c45a88bd072a208c80f87a92081005604d84bf2ec60622003c007002a02bc2668139015a2ef40cc8ee702b5005605791eb002a001c11a8015009602bc00384cd027203947d581850b3a4cfca148395103622d40d881af018757cc1ac86c1018502be02580ad015e032a083cfc10a6a4ff2057c0ad0272005400382e5015e01140838291014a1f7c3f595f5242218242cc8045014a1f7c3f595f50fca49dc92187e70f8e0c2412a828723b208dc893430995ae1c8c73f91268523041c09c8007015a005417280af008a012c73c82911f823db4301860902f229cc7e28599103a3aaca90875f23b10a4600a8007099a11041a441078272001c056801505ca02bc1848107046b1334b9d4107814602b417282bf01ee48443048ad30b3215043018045015a041c8ec89e92429041e06d80a30a9613345de8169020e0a4411a93c902420d844b3890f0ce50c2609c8007015a005417280af0096028c15f80f7008a13349fe87df072a3f04301860915a63f142cc85410ab2155c4f4884d23b10b962668bbd0abe0afc07b815b033102be02580ad01960054025800702720c2415f80f70a9613345de82e500ba5d4c9fe973b0fbe1f9489387eb24ee4e640579215052616a4b8784970cf219dc3ae87570bea26bc9e496a90dfe1ebc35942e5899a11041724309857e03dc00384cd015a005418c81390c9a0c2402e93fd2e761f9c3f281fd1e0e26f493b8357242a5c3c11a91d904fa4674398860b125a18dc34585bf0b8a114c478856b0a8a151c4394357a7fa1f9493b85a128364ac422984830a82311418993eb23b10c2600a8007099a110402582e5a7fa1f7c2848fbe846b125c24a80db099a2ef40b48e0105222ec44a3404b8096001c5168503283e13344428014809704e40039433027a507c26680c9009608d40b780ad023e0b942d4970f04b2125c4e892ea85cb02b408f8439083a2c8211ac015008a001c09c804b05ca02943f288210fbe490c5168515027a0134a0f8235145a14542818763283e1334a1483091e160d5c2d4838b87f6283a11ac4b10c1214841c580290f9e08d456b438b8c2e13341f48ad315ae19042ad82892c590d5e89488af24310c262668a2d0a0650a40648515027a0134a0f85cf0f9a443c30b84b10c120fa4b5d852115ae033411a404b800e04e400a82e5014601145168503283e133405689b10c06012c2669429242a48448ec85a106ae2b4a172c007099a04e400a82e507162f843ef87e70f8e09d4a0f8395224e1474a118308871709d45f087e70f8e01bc44481b528461f7c266830988ce0e5474942e5819204e400a8007015a507c4af8ec9015a507c26682e522de535c3ef839523890a768899737238d059603384bb008a110404d82752a4e392c3e281650fbe1b142df829d11160b9c23594e1297a136c47a83a711a6286c42c870911c9) (ReplayFast.packedGroup 6 0x2a7489840f18b46130c6f29733092a1504a8b92b1227103be08a84c1062605d457784951bc903ae0bf80371342484a04ac04109e212049d2408b806e0454a0f88950a06130ca1492130116022408a941f040a025426188950a0650a423384e71d25025608a84c3112a140c442408b806e0454a0f80ef0116025425780eb01e1022e07581150192028c3e6808b283e08149498a9b168e269c51482990fbe44244ee91a0812b0454aab84c32ab603bc02780c900de02b401a80f30b6e22644d9809502560d643108041055e08dc9f640f3822a130c027806f01ca049c07780eb153a0814078d21d23ea4cbc90940ef822a225407280eb01de130c29492a481df03240569381000e0ae4a0f80ef01461f349498a9b14ba269a077d55700de013c04a89b30d4e507c30187670d4a130c11c8211138616dcb0b955b0962032409380352ea205740ac84112c4210e2075c1150c9a03bca0f80f101d503be32681150192225428184c3016a507c079942901de28ea079c1150192507c32680b5098600148f98a032de60d9c3ef40f1822a280c3ef80c90c0613043f292770fce23acaab85eb09860e5407780f30c225bcc15086630cd2473c12a87810f6d03be08a8a030fbe1fac3f3884701de0a7c9348009020e180c8d1842306921a0c8ec82db0512087c07841079406045426087e711d603bcaab85eb053e2b648cf40ef819245d2075c115019203acaab85b30d3a1abc35680b50986010408380a701de1f7a083c0c909862ef412a842709624e42077c395147503ae08a84c32ab6086c50187e30ffe220c18c806f2aae26cc075804f012a04ac278930914e203ba075c11509860bbc10d83192aae526c07580c90bfa0cfc1998a030fc61ffc3ef87eb0a06041c1d2860308760e542788afb053e49a49fb8d2d001206940aa43fb98da32e40d48ca8874b045426189b086cf0e548e340eb822a0c64aab89b30436032408a806f0f5a013c04a812b01d630ca18cc21b05e305fc08a84c3185a3efa177d40b08ed086e08a821b00b6130c23b8503016a221210dc0b50b4905fe02e8a03229a123a083c115098602d4083805d05de0bc42fe821b08ee14840bf914d242200148ce42f1822a130c05a955b020e0bbc275805d01ca1cac4ed95e7002e05fc94a85010dba1694097805d0082280c420914d0fc648443ec88bf2e0d0bbe07286ad0d3a1402083c11509860394083847708ea005c03c951d0bf9041e08a84c30a424a94083417f90da0452083c1150a46149429085150a0613ac05a84c300820394b9584350a021a6c34e86dd02fe0bbc5628107102e280a177c17f016a0454aab89b3279a0224576800507f62bf20bfca1d01921d9c0bf877d05e20bbc0fb831882ff04542619429242902d608a84af012e02d429093e4816b045404b8517040a145428184af09862ef407292e1262e005c00c80570e561a949ab83332e324aec23189eb02fe04bc05a86230be6175c53e94052712067c0b683e90e061c7c59a8b29164e2ccc59883a506cd02d69708057016a166402e812f26f60104052848f8fbe1fac75f44638c0616a4552417f822a4b8402b931709862ef4072848f08c629f40bf448f822a130ca1444639f823dec4658fc486b30814065435792ae07e603f8cd082ab01049b7411582aa0454260835700820d6405287df0fd6102c0fc805d0999102e44f87eb0982102a20dc60704fa498a1acc041014a1f7c3f58115282e019c260883d233904560aa8115006e010403384bb107a484a08ac155022a00dc2564155815e045608a835906ae03240aa43f1800a3e220aac3f1022a05543ef87eb282e462a1f8c00706ae04548f380c91f52461c152846286af0454056803708360d5c20d84a5022a019c02080a50fbe1fac93483f0883702bc2478067094a130402080a5107a1f7c3f592690835123e2528041015e029425f87df091e1fac98c975d1f6912fe33e84eb094a02bc99f91bd144a464a252c037022a12948f384af15de12b69018b6917262eaa252c041014a1f7c3f59247006e0454056885f008212ec033883d015e24ca20dd41722e90a9e0028f8c83f302cc1529192822b02b4153811503f2280c3ef87eb2a6a114400380c91f92505cb6f42a794061f7c3f581f9094a114400384ac83f312948df8451000e482425f80ad022a13c49d280c914061f8c3ff961503f2285425288830fb21f7c3f587e90082039426084d100ba04bc912934d0626020407682a702ea106c066839b02e6265488144d188823ee46f9850b090312042df85c50a8a151c44b44bfae5e12fc26884b115de280c3ef87eb282e4672268d72f097e129450187df0fd63a148de9193269a13360648fb4897f280c3f292771da211440038e85242512b65489246894b12942288007149d12062408456894b129450187df0fd6491c22880072411129650187df0fd65d744f096f3008212947578ead14a6465a252c4b1091b2bbc8c94463898215ec912441b88a61bbc077440b8b3a150c0c288fb14f10fee50187df0fd61f9c423829f0d024fdc13a80eb034a0b621d9c4f72c050da601b921286b300dc8fa4357948a46ca1a4c68308350c665798fc8861300dc7e440f1a7fa1f8c3ff804109e24e9455880f0856b512c4f042918d023e72131cd1314824bda125c5410d0e39ea11bc80104aa)))) (q (q (ReplayFast.packedGroup 6 0x56426185fd023e1a942f18a97135a1a9c21c83970ece1042071c02111ce25b4533402b8056030e04a8451000e008487990c92de642ea015c033096200ac04a80c301c65bcc077827129ae08bc3ef87eb2eba1232077d6f3056a45fa071c451000e19c407794d70fbe1fac228800723322b0c0719437234245a488440ef88a2001c196821b15de480a061c02b012a01142288007235e030c8e1917b0976019c13293b704364ed488a91692391030e8d78095008a13040619173276e019c87f93b502ea06148a1917481875b1404a402b806612c4577802b012a04f47698321008a114400382b502fd00ae019804f051202542288007048a174c09e8ed30956030c54b87a1005613e427f8871096213142d1849f0221030e09e8ed3095600cc25880950b7a21c4a3584c50b462f9ca9e8841093e13ac0148688806702542288007018600cc12a824901de09a48b7815d04720a6487f81f522e50a66aab84c32ab62aba11cc0c3006603bc0ae827b0492025402290fb276e10a4a0f83b882bb45bc09e8ed3227503be124803302ba030c04a8045053a03bc9fe91c70fbe507c2aa87eb2382505ca1b829902ea08e4817429d849202540229113053a4edc51f424980660574061813d012a5bcc13a8a5b1496441c769864a80670574061813d012a114400380ad00660a7c11794d70fce1f7c42387eb24d24fdc02d92ad043e092416a82d70d060a8490781a5035216a415c8b5a85434ab410f824908a2001ca0f8b07030a292c8944033806602540ae82a122f100ce019941f018602542288007160e21c2019c15d012a535c3f389bd0fbe222c3f586070982011422082a3235e59648e785a9237e019c92380332a76106c262847329990a8e061815d012a0a84a6b87df0fd61304303809b088221642a08299008a0a8c9db911085473a7c88642999072380211cc13d0b4613147698a5e8437535c3ef87eb08a2001c5619451130a470a0aec15d012a01142288007241247340bfc449234d057604a8451000e030ca0f8b0708a2001c90997372261030e04a8451000e008487980950186555c2f588950a06507c2618021187213040228021053e0574077838e82bb2f844768ad88187025422880070042030c022802102fe0574b7980450042019c5da90bc82ff1144003808a82bb438c72e8e5f14a5030e57f90cc812b0084061809502ba13f4a41867d09ee05fc25590c71cb613143e6808f15fd05fe0ae8037040a13f401090e109fa00849b290ba82bb02540108add236e0574956805b012a030c03d92690fda1fcc3f088dd108e23ac10d84c50b4608d4952817e846f108c8fb4235853e130412482750d0251eca388ad9040e55dc11695890469086e04a80c3147505760ae817f096202540618aef147505fe56d809482bb087c04a824915ed025601b802102860254258803701862bbc8f74095806e030c04a91ef237647e4a0f8c0b23cd050e27e90f2818700dc03d802102ba06140a184fd23764cfc2ce80ef0816000440d88b52aa2502406181b082bb15bc0ae817f04b63a7401090b682ff02d40ae803700424cfc05484eb0fbe19f420590da82bb057427e80370c9206140548a390fbe2e3c8f3415daeba1fb43f096fb2eba1fb43f080a90fc255cc27e8a6109fa04f40c2913d1da629cc8804159a866585caab414380423a74861411582d23804a078bb103420d144d640eb800a045205ac0eb142e467407580b5269a049e9f187ec822b008485d411197ce1aca078c5430f9103ae08a8f8d022a02d426080eb1f6a130c07893fd0fbe1fac92182a31eda049c05684e32d8a3dec08891d8824f03c402280b5004203bc7ae4115816a3bd4078c0b5022a03c427e83f0822b03c407580b509fa3ebc7d58fa90c063ecc3a584c1030a167c2a180ef0afa0004a1840eb81d603c427e8fac81d703ac05a82a7008a019c05a84c1107903ae02280eb00ce02d4260883d1f81041e7e38dfb1f3a37fc52940eb820e512c0758fac820f02d4a2d94171f1903c60108f5e81d7019c05a84c1004213f47ae802109fa4e047aa8043107902d61848a1706d1025601b84fd011743cc010c021022a00dc045809501d6145c05a80971f6102d601b80eb14061f7c3f58115283a016c9218a230b460254010808b0082130405a93b5152a3daa075c095004200dc045804101d602d47d580ef814a102c3ef40eb8042045401b808b01d502560778021022a00dc04584c314061f7c07889b9012a0e547e1409581e2280c3f484410a16280c3f188830ffe1f7c01081150116130c23383952c1e37e404a40f1806e280c3f292770fbe490c3f5844101de008408a808b0986010428b85a3283a016c51180f109824ed4a6681750c0e5ccc7b840f18b46145c26180e51f9a03c47b98555032603cc2c640ef81163a1407782f1006e03bc05a808b022a3a1401084c30082242c7d540ef811604547428021006e03ae261804112163f0a010c02109622bbc0754021934200dc50187df0fd600840779217269a467a077c115006e022c26180e50a2e168ca0e8077012e0bbc356869d0a0253f40a18536804300dc02e8a030fbe1fac9218a230fca49dc08a84c301ca03ac28b85a301de03c401084950b1a103c079d41d002e4c8c28b84c3177a1a9417796bd2a3a26dca7e4021a83a01e401093231132) (ReplayFast.packedGroup 6 0x47ca02ecaf5206500de2618bbc80673e748db94152191005609780ec8023154c38b8360800f1d2c6684001802a00048258011000e520c2de803701920004826902309821a040e69012800f001c02e8033002201ec00a80370002412c811904d1c5a38a471790430c0e0a7c3408a6b0982507c075902d20763fcc03389e1143219943f687f30a8a151c46e888111d64fe433180890bda0aac7f193090b8a1a5c809886b2912499a02ec0c9002100ce00880c9002a00dc000803320a2409c58e901680670054000904b0002199c81140118002026c01980b500ca017405b84c10c0e0044819904303121fd454280b2802300dc0008033048e0afc55f8011004240cc078903a804315542d184c50a2e5ccc177858d03260082078c0b5016e181c260809b0882019426285a3002203c443f80f910ba151c0008e29007e1f542b7847d12de03bc22b812d0b7e22aca5a8863202503e62aa80010fda223492e81752e66163c81d85032969004605b80b5000200447f940f1816a02dc30384c1013603e40a2854901e2110442c40f980ca02dc26087eb24ba05d42d184c50066000407c90331fe640ec2aa847d2a5103e62d197331fe503c605a8033000200447f740e381c60a3402992b281c70f7c1f1810501f200d2019c033016b0054000904a8067000401b904d015e00040199042815b12bcb0f403389fa00047f1840b116a206c0c2859d0c0e130427e8001013624fcbb49343035e3d04275812b01d216a4970853f0a6e015c193850314663b3a00ac03700020054742904280531a0c76a40158b3a02d4000902301c602b405a82b9005200542a1856f09820004bae8171030a1fb43f8881110662084461857d0e9203c401995750b9a402c2d4873b2aba1ee2019c4fd030a000470b8ffd1fae3854019893f02823cba078d00d2aea3ffa014c015016a00042609381203a5d740b881850fe240ac461828901e240e439d8deb2c85005605a81070882150c2608001013640243088185002a00a476781cb1e65041e22080b50002290c2a1856f0982000404d975d030a1fb43f8885d118618442be85cd0c9e16a46a040b5800202d408882a5098212c400081070ade168c06480af27ca534405987ed0fde1f64447903b0982000479d8e29024e40ca083c1070002410a093c881088600fc23e80ef0ae652d44b7844f08ae16b409688aa820f04443088107127e0054000800709fa3f8a083c185020e150c0888001019200a479b41078222184415284c10002180c06481271e82061408341278c06130404d805d01661fc43fa88c3031213040008185127e03c47f384fd207104460009012820f03c408388c68023044400684c1002204462a4860709822b84285800910325aea075c0eb001a00460089330820f1fd4a2840f3831a08c2077c47d08b103ae0bc83ef143d038e000904c816f000405ac037209901960008f3a80673fa499a8fd680431a9c03c80f2800f40cc000c001000e3a1405a4005815248f4a3840018066000400281272631001605b91cb006600148bb4001800e00847af8033000e02d42b784fd01c603ac000804524d237c46f78faf0fda1fcc03288dd108e23ac11a40eb816e00cc003810681c7001c7ce80b7816e00cc0718607000e03ac00291b11ecd03ae00380e30066008407580050222119c00380ad24823e22075c0eb0066038c0028007004203bc088c4fd1ead03be022803301c600140038f8881d7038c0758007016a168c01984c1283a5ccc02d8b9081d700cc00280071f15038e0038fc6816f03ac05b80390066038c05287df0fd627dc89740eb816e008487840b7806600143038039000e02d426285a3016e13f407180a50fbe03ac8d8910081d700cc002860700ba130400380b5015a110474f85d5299a145c88140e3800e02d42d184c500661304ba18175062502de0758033806e00ca04ad28501172ab43d44033815a001c0658021000e02d40198095098a0afc04580b701c6145c17786a700f212545774079a83a01e42628bbd0a2e168c6f2858d081e1da4b5e93c914b1038e0199208816f03dc777409589fa439428b8096806700840a18007016a168c04a8039276e12ec02e84c5004202b401985d521b6446c2aa93b502ea5d02019c09501c602dc01991f4816f001c05a85a3012a00e49db84c5222a46ec2aa847d016d038e00380b50042038c27e8e8521ed038e00380b501c63a148fc40e3800e02d42d1809500724edc23e8007016a13149fe87df2a52155489840b7a2aa4ff204ac0071f9100ce23e816504ea2882015c27d2b82106a003c0c9000d00a615280b70ae1001e04a804508a2001c010802b005200cc0718449217e01142248021045e09b485540e388a2001c01080ef219900ce014802b012a0084071803301df42b427390b481c700a404a8451000e0084872941f098622548768503285100ce014802121c202540148033283e180caab85eb01c500a6014802b012a114400393fd0fbe1fac0779247237e2c0c90440ef815a297454840c3850a0432037c06f27261acc39b864080df0c7436f402980de00acaab81c311122254a1982110986025422880070066507c258813d009a08f49ce89b311320d94baa8361005204342908936805700cc04a8451000e02b4015806f283e030ca198a75057208cc58386032aae)) (q (ReplayFast.packedGroup 6 0xec67c683911f89011eaf480471ebd0e962b681610c6d0e8e2758990871f096c14d838e872f0da4b984395a6d60a9a1c7c6bb16310e2602280391f590cf622087e311061f7c01c809909725acc98e41cf807e11f46f4847124b2115c22c82072e19061e1b597230745052e365873e826717fc33a40318a8613c427784ed088202644f693fd0fce1f7c3f289f1108e21bcaf281cf1042183434b88f90fa2203448c80310e6606cc0d8961b04e2045c0c3838902960ec41ae96fd044a04ca0f2c1e50f221e1466b406b892e01aa0adc47b0ba248b443b85fd0d4a2b9c19f8705033902ae26480a10966185c1d6815b067a53dc27283e915ae095427e8f3b1f7e3dbc0558f5e867b056c19dc6170992028425981031812190498b84f707d1056e30b84c90966056c00b807500e602ec33b869308c10c764c88fbe82b71324184811102b50c2625984610966185c320896912ca031c00d8057051625a459683c52c52057c05e879a84fb09f417f430589625c7c06543038992028426b89ea860331746cd95791a310bfe05492792be50b6e050834b186a48d410786750eb659920e1c1110b465cc408880af0cb2050419d832f03860afc12184b1022202bc19c833d2a2638ac6ac8ee71dee4dd4a9a80891cd2014cb1c406b8eb601aa088c111038703140a041119bfa19b471582db022212c419d832f057e090c35086af0bbe00e47828ee71d6a3c6412d95310b3a150c3f391612c9202241818e68824f528c1d6411185b638ac33682bf0222131c35786ab0d420ce419786b106020c1426c970f087616643b58cef024e02840628f2308b61cfc3a086170f365cfc05e83e92ad2057c0b48059096a2cb2093c6ab06721dac18e8309024e01140e142db9c5619b408884c7095e13f408184d90b320bfc062867d063a4b0c16d42ff865e0afc19c843b19de1aac3b5833b067a3c146ac8f230072070e2a18a8b2a4104463368f1f06760afc19c82b70d4a050415f811106721aac3b7833b065e031412182ff071e070c1648d450ca634fa1c7ccc31982194c66442ff8b3a3c120e1cdcb1ba219746a0411186721aac3b7832f0b520bfc18e8111024e1d2c0e1830909520afc211843b00510bfe1c783390d561dbc78282ff0b523c8a17fc6590b52166419d8339065e0cf417f82bf084610ec0148eef0a860e5c1ca84f11cea3dd4702803f1c7227d484289e91d1a04ac08a8edc872b3bbc2118d831afa1dd41ca43979dde1664296845b0e460e564f68e38871f16a42cc83390d561dbc19784af018a13f425480c708760e3c7318f111bee04ec712438f89520e3c71d8e091cee581409784eb08be117402b85bd17663a921c7c423005238e47028e75052b04bc84241c381ee0a5421181c282f3174435c940482cb05e495e816485d7103409042b99f4e3e8c09a8f86854310141cc8407018103b60768b86853f33446668773199d0996057817e8407080ca0a4231ae2626fc64b82d11959080e23e81cd055e130c40196430b4203aa0d3cb6b1ade069c64141e5996e1ddc65a41c38d0636720d0c047044a04bca208014831b185c56b81ed0c8104d622082ea823f1a7cb20411582d2042a079c7290b421a143d38c4b07a6373a00fc36927fa007c0798298803f019c04d8275019601341b493fd0fca49dc41087df2486135c2ce89912a5a13ac124801f055e047c0be964d18ea0f545ce40f38fca49dc768809a80db007c03683690466182c9fe87e7137a03cc075932500cd03ce065804f01b60ae4033819314ba1a041908bf081b7125c2b2406d895e0da411993fd0fce0114258838f00024e9200fc36927fa1f9c3e384d70962125c24a8499092205a40f28e0101b65374a07837901e6032cb57804d295e0a345eb801f15060634036820306961c545e18125036a49c45ea94a90caa099200fc04d281e04d40d084eb003e51e40da94a9054103ce0f2849506d2135c24880c901e6070c2ea8115046103ce24a94dd06f2079424893c7036a06dc079829f0baa059408ac4cb022903ce0b48495281e38040f288db2d4a2a0c079423584ea09a411a438f856a592414e4369895e05fa1b3cb2f186201fc5dd435988721be41d14349aa3e4d0a196c0432b010126024854927fa2474a6287e3034e2e7a193c59d282605f451b432184ea02a43f387c7284206d44de92552a9e16f44fe40018002536218ec0011c810c660008f4e855b000415643138002425a184c0011c7d0bc6000906685df000483142db800238f215ac00120b50abe000906a8557000472442a7800241ea152c00120b90a8e000906e85430004836429f80023d1214ec00120ad0a660009060850b0004832426580024202124c0012115091e0009088848b0004849423d8002424211cc001210508d600090788467000483f4231800241f2117c00120b1086e0008f4a83eb000484e41cd800242520e5c0012131070e0008f4683270004850418580023d320bfc001211d05e6000907482e3000483b4165800241c20aec0011c8d05660008e5082870004721414180023912093c0011c9d04460008e4c820f1cc4b5040f99b2a35ec2298d8281e30644ba1401580760052076cb850ee62e0a075c001214502de0008607257a2164220908c800b09d400240b580023f4a059c001213d026e000909a80cf000484340658506) (q (ReplayFast.packedGroup 6 0x16f40b0817f0b2a022203cc193012e19fc3948607000610c405a402b8326025c05a88cb01d6215400180b5012e02ac074827b0b8e22a407b81930136019c14c85a70baa0734b98802b092a092403c842f0e6903a605580e8828f0da426c410591164af4225950481d303a42d185a903e903a61cb809a81ab15142228039013202043df81ab09ba544205bc12d2ad502b691d87e7105209d450580b726fd02ae0018193016a025c94280b5015602b205bc8f9023902b605a80ad0fbe12f42a18099016e035412285a906d24f9206ac7e524ee5da2056c7e524ee02d404c85430fbe4af427e80d5054a02b495882f081ab02d404c86070fbe4f0c222800d088e1f9493b8543257a1f9c41489bd2ed2035427584f3262e4b842de805701d209ecb0986370e4e04140ac88f926f20476449847e820b02b40e640e9816a02640b280ad02e10356b0280b48157181c25e809901d2062204bc0b301aa000c0c980b50156150c04b81cd046615c4074c7e92509025e11980e92702022404b84bd0a8600e404c861100260984033828710da029c3ef83b110b20a64294812f127903a60bf844104662a7cb9c40d58156000c05a803903260924074817f08820352074c0b5049202ac05980e9270202244f3860301d503a605a8249032602ac0018039039a110c06ad35d046502ae0598e85013501561c882328083196c3279280800706140dc811d082202ac79d81670082000c05487e524ee03547cd8f9f00aa1674bb4964502d2473c14685a917a1035606a8f3b02ce02a43f2927703e1035679d84110082000c0b380a90372591411682ff080a02ac146816917ae18a43f3808900865a4202ac41100823cec0dc811d01563e6c7cf91af0a86167447980550711000e7c78f3b02ce132420880ab01aa0a3c0748f9f1ee2476c1be80031f9a25cc0b78bc681d3010427e80d51e76059c1c480a70fce1f7c3e392431f4a05347b740d5845a3dbc1cd811d1cf23cec020816701421044055859d02fa03a414682912df626441f787e70fbe1f94ad187230d821f1c9218821019a003c17e80d5028e5a9c0d883790706104c1ef83e3062e041411d831d2842093470187330c2657c218ec2cb058e326a148c41101560a342ce8f3b0082059c0dc8f9f1eee0cb43f292772ed201548e78fad087a5c1c2d48d0881d33dbc79d8041037210440558053063603a47cf82910fbe560427e8388852316747b78f3b008206e492193d9019a01543448fad02565cd2074c59d2df6011e3ef87e524862084b2640419ebe03a4023831d1e760e047d684af02ce06e4020930b0fce26f422f931700ae16f448d829124ae0e3c7c9429181d210441488fa0871f26f492b932b1f01011e0748f3b02ce047420880471ebe4c2c3f387e5137a49dcbb48f9b15423e32023c3811f5a011c0818f64808f0e047d6804702063e52023c3811f5a040c0748f3b02ce4c2c3f383811f5a12bc0dc8411239e117c98b80570b7a011c7c140e987023eb42578f3b02ce06e408e841101563e7c7e08f911ec24c2c02087e70fca20a4410927708be4c5c9a180570b7a3dfc9b581b703ba3f34074810316090e067af8f3b02ce047498587e524ee3b447df431d8c0e2be20f8c11d015626ec0f8422d823a3efa113c4bd2df228442f5829315b106ee12e8226837313ac79d8167023a0c720bbc6851d65059e20880ab02ce1b3c7c84167882202ac134825b1f3d047679d8411080a1b6408e414982ce008ca5b411d88223e7408e8185080a2acc0358fca823b10447ce8fc9080a047447187e9297104766ff8dfb080a1a04303856f0c6a18cc35f840b1ede02a43f387df0fca23ac3e392431f1e27e41c7936b291e23a41c183810846107c005800f037606e411681491056234447c85e92a6e153c28381772a120472205c4050d02181c31a818508160e6c0a295431ebe28a43f387c71f1e27e41c7936b291e23a420f84152b5e06e4416822c881710147d2841901521f9c4238fc9253a3e3a0a4c9f9082a107c14d861104b63b0c3308483090e1f9c3ef87c7248656a4474959f001e24a40a481770ff501ae2d3806b154510160558fc687630e8c02a43a5885e0ff21ccc71d07310c6630582692b021f9c3f289bd24ee0e92182c61b07710ae63968271080902ae0558f8e826b064427a8a3d14d102ae055840b011102ae79d84111f3a04d405583912a323f2a09ac411083502ae20880ab1f3a04d49c08fad1e7e0c647e1825b2df613242ce85432a221f942758f63104249dcb2180531fa216c44fa969705723dbc0959382826b10449c08fad1f3a0c1409a8f390b520ec209ac13513e216a47a044278b46330a20dc0ab1f91104606381848817061479d80c70156102c7ce40a381462a72205cac11f91101e21c816f183900c62ce8030880b16841f7c8a10ad102ae0558f3a86ef02840e18bfd16f2252c2fa963529ed02ae05586088437168460e41f1abe63efa055c185075a150405081c3098e185c5fe84b10b4616a40558fad07de152ca9994f71306149c2948515135a086c1f8864725ba0ddcb16828903e2538a1bbd2dd098e185c5fe86b32a7a1b6c14583772af2259c28c8f5e87e30e1c41a421b8b46166430b84b104350fbe2cc84c70c2e12c45bc821b8c821c8c9fe87e524ee57cc4f6821b0a820ee605084c906c1) (ReplayFast.packedGroup 6 0x472a0a1c08d04d503de1ff840301ee274208cc08d0666289a075c14d20a502a6000861d01d501b64b4861707a21902025c01f00020234a4184af0992070c27e92d708c24c5c00b84fb09ee01b408180a9159a050c2d1804b032e05b4146801f011a08fc001864b0732014409981190dfa454c1ac4143811a12bc98b84fb00da040c0548461002e4b5c27e94830c960a34000801f09922b34275800309b214b4297814312ca04840a089fb027a346c68a86291a41050e046800302da08fc09940a9800201b498b84af08c2005c3048aef01920c2419d406d811a4b5ca41823f0002007c26481432c8612bc57784d906064c5c29684f709f613ac96b84fd0386520c00181410112051c1c393390292055c9c888a507ae44fc054878300d9055e717814d1e11052604682e107a6202c9c8913f1d9a1a0c7904147811a190c4298107079e116a0a1c001003e023498b84fb09d64b5c25794830006132426c8aef0a5a16a42978303159a050c0a0810708b6030cabc864b027a27ec5aa807f1941050e04692d7290608fa0a0d04f029a485209ed04b13224842099cba9179601fc5924119811a0f8c74183e4818b023414640ad811a40a2054cc17183e4c5c27592d709fa520c0468003011208fc5d7971300fe074437a897f2191003600084bd0a86026413a8607000a02a43978727018a1f7c3f480032ca64af40c48019088e003422280ad2bd504462ce9210821347ac8f9976923ed041e4e489a504fe316a07bc61d026503aebaa83b881d3046400040db94ee000206cc33527b5032e2a188268193599c00040c7800215540c8840902924a0a061c9cd018637043bd8dbc81871dd43c38dbe816b25dc4c980b50f221e246cc40b59326366c3cb8ddc81670e844cf40ab8d1623bc47b883b10f60ab419482808143262c942409b862e045204bc08918562cac13d82fe811b031c000406d978231640e88c0280cf000425885590609015682793ab23ed0146146864b1751013e5c08b7f0ef22db2026cc7319e206945a640498d0a18ca01dcb4f167206a45a5403180020314001402baa260002010c0c50001007e0508000803309d41fb4001816a0064075800109fa05fc0228021016612c401581930c2e00c400f85990b46026c2a1952113d21c8cac282488063032c00084fd02fe019c00c80eb004202cc742809b10fa0924022804d027a27d41a48489055d00ae00c80eb00560154033402b8c9a00ea010c01901d61ca400084fd02fe011455985a100ce0c641194019800213f40bf80190166008426396428043006405980b5008a180c0e6815d02861dc4010819301925464033809b00620d2200fc609016500662d4800109fa070c00c80c9016a000c010801f00564a1417287e5013649dca9695f304921c8c1d2401f800213f40bf4019816a032c000804d0b5213f400c823904ea02a43f389bd01d2025c11e8d13048e0c6c0c182a68033011405287e700ce006404496490465006602280cb014a1f9c43789bd00ce09d4000813d0b522f9c02681c30092006402792570186064c06c970f2c621d9400f404f8196019c13a8045014a1f9c4378049009e114c4c8809b00ce000402682330306064c06d970e803301342268019279901260248000809f011406580a50fbe490c0338275000204f42d4804d0c4624349d59611011216f4275804f089a4ab4a73810902ae4942027c001009a02340279503021a042c9768715019a0abc0b794c7079e05d40d381a9034a2dd2027c1e903c62f2c4f9838480930c1c18d8107049100662de80c2800301440018019098a050414c82ab0b4602bc064817f016a2bbc952806709e24e949fe84950166012413a85bd00021f9c157804f137a21bc518806d0492106439883b71a260c1c0c992e30eca58c2028c0190532014405a80af02fe13c42d1812f0556050403d80212a6a4e944bf81cd0b7a00041838199283a145c3e08ba729d9014614c801900f600841d4820304c9006605a8019015605fa01dc0c90041006604d80510032008410280b5054a008433e84eb2c09006600c8003028e19f200cc111007612bc22880b501d211e42fa8103098e2ef494582bf02b213ac98b92e118c6005c00c847707e2149c29480f715a6175c56b84e105c61e6a07bc039014a1f9493b80b32ed203aa01dc051054a040c05a81cb0b3a00ec2a184af2c0a5484275872908ba4b8418980191811014602880f7028f13ac0a380b502b30564064960505690566001814d80720d220a3c10309d602d40a3960505e1051e2a1859b156653141778991270209b414e405181ee02d427580510886150c2ce8147298a0a120a3d343116a16742a180992ca653141774051895e014423084eb0bb6051cb02829c828f13ac021834880a3014401040f78cfa008407b84b70886119c257854302060bc422e92e10b7a02d400c805718120a74177827b0e52099c11740f78cfa12bc081845d25c2006422880e90b3202d400184671812150c01d952101d61ca405940e9898e051a055c09b2e5e0a6204bc23905460e5411e407988b625540904077858e32ea015c1cd0baa05fa010c02b10aa019c00180b5015601e404d80eb0b4e0e5c0a084c50baa0734b988021283a145c24a8077033501e60c98097000602d401c8079014a1f9c3f289bd24ee18c4a0d823509d6))))) (q (q (q (ReplayFast.packedGroup 6 0x582033c061011249cc11f40618036072a021d03b0062006c8f1822504da4a1402187e510425a5cafc81570b8e114c0a680612402483c0358b01241901860ac96432db5015e1f183e106360312025c17302de014c286403d832a1642010c1e51225006e010801b02c1008602584af02b2070c01e8061004200dc14e802b02f2186c0ad4021803640ec01080030036015c27e8fe3025e05640309643209e2c24b89806301021f6c410969680c30084001801b00ae13f401e80611fc604bcb89804b0b7a022481d904d2096018c13781df28061f5a030c05700964a6c01e84fd0386008400197130306006c14e8291005616cc97e85fd245a08549fa83332e32048c14584630702116c7f380ad140900f600d806706d2040c27e81c30042000c02b9713009616f40ac80891fc6413c81d812f052200ac0308515208600f41dd81771fe629f48254067820613f4010800300ae5c4c00d804b0b7a119c033904b01123f8c827826f0119019e081804b015e0e0a030c01b00ae0604044405f817208b202bc4fd0096176c00d904b0042000c7f1812f00ae12bc22f84eb0c3e413c2d482aa803713f400d84af00c22bbc02f40618096006c2ed820521e22acc1cf405f895e015c22f84eb0096176c0108003025e0084001804b0b7a12bc0a6823b2422187c00c81412e1e484a00dc05f0042000c01c804b02b25c4c33680610466081405b87e30ffe006c27595ef046a053453e83b30475006e0ac8021000600e402f971300c2012c05b87df040a08cc33684af08be006c033823b2772023a033c2330cda00840018099009612bc0ac8327046a019c38281790c0a57940c840618042000c02f9713028e05243f2927710421f8c3ff87e7105226f43ef8039009612bc102806109d64ca4af785b5046a028c0a6809080c3017c01080032e26051c257845f002e018403e94590322017c01080032e260264257802b01225da4b2982b12e1e08e203ec4af00be00840019713009616f4044812f028e09ec01c809900fa071c00780d103ba08d4073814d283608ec15882a525b2028a030c0210006017c0a3808904f604bcb89804b0b7a12bc0ac848b088618dc48d81910e460a7426c92fd0b3206bc0d9817508261e3c06087b50561017e01080030072012c2de84af00c213f402f8205047e04bc50187e30fb21ffc0408009002a13ac22f8057011209ec0ab405f80c2008400180390096176c02f80b78112029c130819680bf008427e8061000611440ac9643056216843f288210fc61f6401c824d04920814097924d052a021c04083ed0842018c02f811c80c313f402580610bb6008400185bd011220144ba90ba80c300840018039074213f487880a5025e1f8c03087d9240e018c040406180560e8427e8021000600e402585bd17660e9485991631d4202942a1859d0fc61f94a9082950fb21ffc41080b701024934004806103a50e96257805725c2032415543a189fa0084001923b0fc61ffc3ec82750606012c2de8039095e0e7c09788050102002400a84eb08be015c044439f8042000c02585bd003212bc87a970f21e50c0e91d927d02ed0236097803d02ed01460468050803f007c4b84001860600021ccc01f0e39089e113800085b70b6c0004397ac8e0002175c01f05d50c060468300872b0234203438f877200021c6c08d16190a86150800087130234962437786ee0002035c06b000104d609a8000824f049c0004387803e0fc20adc15b000103c607880008023007c00840e3811a007c0714033811a00ca1c2c01f15990e0e00f8c08870302344ff4347803e0d1a1bfc08d0a1d0df600f83e886d32a640004361893600021afc08d123d0d664cd80008677007c4f54335811a214a196d5ff00010ca62888000863b260c00043198f46000218bc08d08390c4e00f84328243007c0904125803e0492179c2f3000102460468090861302344914093811a024a182c08d06fd0bf600f83be85e3007c2fc42ef811a2e6a172cc3500010b8e046925a857f007c4a042b7811a1282107c01f041d023e00f808e856b0eb400042b3811a46ba158c08d239d0abe046933c855b02348ad42abae3e0002153d45500010a96b8580008547007c1cf429dadf2000214cd4ef000108061008000832b06540004291a9ee0002147c2b10001062e0c58000851b39f4000428b95ce0002143d4b700010a1600f838c85030234abc427faa660002135c01f070d099e4828000831f063c0004265811a4742126c08d1d9509260468ec6848f29ec00040c18182000205dc0bb000101ce039800080e301c4000424589aa0002121c08d204908fe04691ca847b02348e3423b811a471211cc08d239908d6046911084670234766422f803e0d82116c01f06bd081604690c88407023415b41f5811a444a0f8c2b3000107ae0468438839b023421d41cb811a46da0dcc01f03d5066e046828e833302341454197811a45da0c9c08d2189064604691be830b0234121406980d200020c1c08d047d05fe046914e806b007c01a41718322000205cc0b9000102f605e8000817f02fc0004167811a40820b2c08d1fb50586046902282bb133c00041598992000203ac075000100f601e8843108a20949d441578fce4f543f14149811a51ec50190ac809f013c0a48b8b0f222dca0a4c7770f0a2dc20a3c08d2e26) (ReplayFast.packedGroup 6 0x743728209058634040628db91aea07140f481e11aaa0bdc1a7843f109617a4089812d03522ddc6448c3100be2822070cdb91a6e35d437881fb0586340403481c503d258fc6aa40df83da01a2055c4d7096200c400d80ab1ade34ac06f8d770f2603840fd87bd1af20b1467881b90c5235c40f680c4837347ec82985631c95038626b80ab1ade006c01884b101be35dc3c98d2b01c235cc5f58d71037233c4162862b0d1a577447841b9815612c40cd83db182d03862f5865504120a7400e82c519e2213c6a79333120e2344ae785f11ae216ac0f6969281bf34ac027829d1ae6007432a82c519e2037c6bc81491af61e0407095cf0e4235c2070c8d712560fe4386819b078a357a06fc04f053a00741628cf11ae603140e281e903da353c6b886c70c5230f2055c4d7096200c40558d3101c20a7469a801d05a233740dc80c505a233743cc81c503d207b46918d33069e1b1c06f88d5061a18a4340884b1a762344526814911ea34f4195859d0ea9037e1cd839d075634a469d86cb01bd06e614e801d05a2337469887991a7206e40e281e91a46106422a41b9818a3372070c4d7015634c43cc84b1006208440278d3901c206e404981ab16b106e615882d119ba07140f48d232c7e115469d839b0e8503860558031009e34e41ad84d71a621e6425887bd0f7608d41688cdd109e348c35e80e1055234ccbac890912762f941ed922902e60714480412987b6066a070c031009e084426b801b00ea0a4414581290b16103c0ce8069030607840dc8371115a03844ef42358cda00740d5828b12ba2d62055c4d7096200c416583eb003a0a4414e828b009e07ec391821d05621eec387858b28ea19340558161047609f411f421d8f3225f20fdc0b50f7a0ac203bcabd03f601dc6ba41fb85920b2c654402189ae12c424b8031017a02e400d81fb016a08740278235004208de4e587990f1a35e211ac3750a56067c148869b0d3a17fc2fd833f0ed63102027c21106e6060a010c01b017200c425884d7017a125c0fd821d016a0084207876b0d361a9c4a4819f066617fc02787990f1a08ce5b8807f1969013e26b80b500620084207876b0d3602e4081819f01b2250c02781e599621e44667404f89ae02d40d184b1092a00c405e801b009e01fca6e8a8f03ca476a10ec0b50166103c3b5869b0d4e2524380819f06660dd42ff810304ee0874110ca8916f508761568215840e1e3c4328dc8840f2db403f8cac809f013c3cc82ad0f1a36046c984531af1013e4e5806700fe2d741638b6e804302cc02780210dc201fc4e541fb924a1a443be814b145e1a9cb8241e58c46066c1af874303d64d0418b8cfa837b22b476981bd279107760f5817303ba0c5c6108c19183640cc23484f11fbd07760f58173062e305a0ddcb5316960b4c5a1409f8c16027c25c81ba830b0ccc198820280f71a0414d825d05b1016603d8058830701ec0c2406980f6060a001c0690005073e9ba81ce83a709141bb41cb893a2eb20e4c4bd0f85071e13f838a80f31dc403c41878662061a0d7c01b23e9065631f8bce832717640b340f7867e03da0c0c23700c105fe12286f282f300dc4a3415d898a0f020adc15d10ed055e15e82b282931e7c47040c7818e215a091c24513a104760ac964282070574a5f40e782b24a9206bc15d2ab50346039821c819b091433940b7898a164a008c4c5002102be0b89494814300dc780406f814212c400e803700c200fc0ac84510cda08e40b082b50c2e4a142a0831d0fca146493b820500560a4414e85152c864f944d7823b0bea0ac42cc80c901b6149c2d8824b05660a2404d875100dd028600e815902c24a143ef889f00560a44b21823b0a06533c158408fac8a1494769407d80c25c1c184817e80cf0184102823b2e5e0582019c1fb0636066a00ec07d02c20074019819100c6018423e8099007e110494287df0fc61f940fe96112756222c44f87d924ee13b4277969912de0d740968067096e1674af295f308d615cc2d786270e0e2674103946703922274430874d0f7e59a406b406780c24a143f187d912de5a6423e93ab2c2213ac11d812b043e16f494287e524ee1f8c44187e710de018423e8067047e539c183831b05665b1c39883b5076e0de40d582990c5a08d2019c07d00f601842288032803b018403e807b08a20074019c19308fa00ca01ed2850fca49dc3ef8099102a579200ec191003a018423e80a102c10076030847d02c24eac031806108fa023c0b093fd0fbe222c00e8de908da11c425b85eb047650ac11c401d811e05842de84b10cda018423e961109d616a49fe87e30fb225bc09589d70a0614e437d80910c821cec4ea8723071e406c12a86ff06ba1f7c44584ef00c6188c04c803f02b211040e487bf019a0bfc00e823b0472303401e401d8b7a018423e86230cda55642f785eb0b5a23140e28aab003a16ec9be82df1a09023e047821f00c202bc0b0408f80c2058404780af8322028e23e80a08123129c9c29392811f0644158816100fa018423e961109da4ff43f187d912de0d743f2927710424eac36285bd0fbe018c0ed8623013200fc2208725025a168404682b3092609340e480890f7e08842e188e50d2e1fe43fb841702f606c2046d2850fca49dc39287df1116018c23e85b1256e15cc23685ad115501f60c880612a6a)) (q (ReplayFast.packedGroup 6 0x72045c091021e1dc40459469056a185c046894d019a252c2bf8608811b4f94293829081171a140878031003605643b8808d23e6412c04584230b4205d4842828b005604ac1758232811b024400d86e90ee205ac1568685240e1a14326904b006250542d0842300c602dc34281c329ae4dd418793970116392c84287e70fbe1f8c1148223059207f42de86c5022e13b43e3888b0fb2220cb27808d27ae11bc0e791db116612143738c1110c2093c1f3817b228a42f410081bd220d05ae01886850506006c3b882ac821f12c426b805f016e0434342810f049200c4211847d207a1684132410f80620a4429585a10846081a086c031003a08fc0b0802b0e520bfc11d40918062006c04884b109ae02dc0b5825d021a1684087805f0542018400e8291053a14ac10a86cd12910a86018801b0d0a1a0c8fc90510846099604590852ae232b2087c4b1016e043426b8031003605643b882e906de0adc1c08281054253e414580c1003a008c00b86850d06043c19b425d8122135c12e8cc3065e333c15b891084bb024425884d7016e05ac018877104ba36a403f8b7b0a560a4400e82650502312a132c4231b0d097604884b109ae02dc0b5803104ba1e44189852b05220c9a12ec4b1016e1dc418080310ee21ddc12e805f00fe2dbc29885631af9097615b828118bd05ae0b58d191a161e443bb8cf7056e346a0b5c25d02d619fc11f416b82d60992099c03100360074342868323f2483423e85a119fd0436018801b09d6148c148801d0d0a1a0c8fc920d1e864142048c0310ee20aac048810d0b4614cc29381330eda0a4400e97130612328464d8775193d0c26018877105020d9c5e08775177d043618e82ab01220434099c03102b21dc42d185330a4e0cec184410d8062006c0ac877105d210040f5828b0182007401180170b4614cc09990a9021a0a041b386850d060a2419bd0f7242e47e4b979050826707ac15083cb02650cbe6688ccf0eee330a195c031003a006c341808923ea41349ba9208864f108c00e431d82b21dc417b8011063a02ce13086e101650c763b8815900220bdc01885a30a66149c184c291003a08cc18483130ef20d5c6dd4313970a36e403f8cce86131e3c169878319ad08ce01882f90612278c3ba8232861335e43ba8d7a85f335d45b7807f1961004609080110ed10bde1b781cc84fb09f476c8cfd0f1e3482048c255016e190c3238e7b0d9a1dc429980b703861ba49c9803102b2168c293852d15a2024414884e902da0074011836704120b7e16782d1175d0b16b6681f68117022c9fe42bd8c2e0c4c06685b312d10aa69c9837c854b26ac3a342a1879207aa086c5330a5a043214dc05301890a5665987dd0ef632da13fc6990d461cfa13ec7491db21dd43c18cfa84ef3df43bf413b8b4204ea137c33706860732130c26101661e443c28de084d31e146584261816636743bb8d9a84bb1a14341921c84a30f4c0f5424dae26079a125d1d90056475a124c01b23e508deb7296a6846b018454987e5104247dc8f596a7222d087600d903284332db45bd82d3168908463c38b7c84130c1417491830181080e0ac807908b6103c20680010ec20a2c30b82b5039651a20fdc20d0305000e0398003292249441b2818280530acc01494df21a106e687a904f28b2482a0d3d12f13ea412a0cbc2510569051610f812b2cb904a634086852441046e23e805d232a482400991fe81ef03dc200832c82270cbc19c81cc816f02dc089968d016e08fc089c27504d2065a07fc36b030502de825901304ba0582056c399054102ae16881a9058631f202fc05f09ae00c40558da91aea06a40d58c8916ee30c405e80771a6e00741f582910a5636dc0fd879702a252046b188791aa902ae02f84d709621254018801b01fe02b40a28077016e02f405583fb034e08a41698223044a0b3c6b78c8319e235e40dc8c170f7a268c74883d50a56357c1cd8d4f1ada0be41f986c3061a1b9c08d9252815b03fc02f84d70962125405687b9047e02de03b80bd07f60b4c1678cf103c2305a056c4b109ae03fc05b805f0062006c15891fb20a602b403b803f250a483c05e87e300c604a49b840b78b42274a056c03701fe017c26b84b1092a00c400d82b123f63ca403b9415017a43e40d380b7026e04fc14780ac81ff017c26b8495006203fc00e8291028a080c0d3852b0f76044c15842038062125426b805f01fe051424b80bd0d2200c400e82910a06018411c8161039200ac11d41458062007414884d7028a162c10182090b16140c030823902c2072411d420981560ac433683fc840700c4030803f0e46058461b823a828b00c400e829d05160864206866f040503fe3428077017a0fec0d3822905a608941678d6f190633c460b81e11af208244d18e911abe0e6c1ea83f31a9e1b0c186884b100e56bc2b1814501fe35aa104cc831ade02dc6bd87b90ae9078649783db1d21017e02f84d7017a00c40d3820d06e2060a0d3c129034e2cf40d48b74825304ac0d381ab034a321a089c21d0c2a35ba056d215015a488c00991aa81c308340c18030815708dc13b405f89ae12c401880ab1b5235d469b805f01c2044c161866d003a0ac40d5829d05162ddc027895d0f75044e6808129186103863cb87851b6e05246dd405f9aea34dc1f58da901c236dc027829d1b66) (q (ReplayFast.packedGroup 6 0xa1c00840b3809e0a7204dc0790021022e0188001004a1dc404d93a10116190a04dcd751af21e1c6bb408b851201a2024c275060500a6018802509ae02d4027829d003a1dc49d084b100be125c24a801b0002087c211802902ce05940ba8039014a1f9c42380490d06168409d8d85011647e49308091852602dc16a408b88fa114c1578a631c02448a024c0310f4e0072014c031004a135c05a804f053a007407980018ee20124000816f09ae00a2000c0490ee205bc0008029862e3074613878d184500062d18001016e000404d804902de05643b8802905d603b40cd891717860b2c5eb40298ee201240b7802508b609f4296853303d2042c18b804902de1dc41bf8c270eea30a2000c09b0ee201240b78159004a0634000834708b64e8429685330c8607a4129810b23b20c5c01440498092135c0488049004a1dc400d80310136022c0ba80b9017e063c22d80db0a4e14b402785330d361b4414880b3003a4f140ee810914b6066c13e4109803a009422d87712742190c12a83931526094c3f291d910424e1a045c0910ee200c40e18159004a022c22d86e906e607ec083c18301ef0cfc17240db80921dc4048803108b614b42938ad1004a013c9d086e90136070c0ac80db045e4e4c0cd80b704f9036e253966126f902ce0b9804b03c622b2045c1590115026e0188159004a1dc404d812101530cfc1988240813700943b8845b2742066419a814304f902462d18049826a02cc01287710062012405a408b824201e619f8331030501261b9870103061a6c19f876a804b00c4048808b004a012403c8cd30f2a333a03cc78b0f1e3332024c08b196632d43c38cb0804b024404580b50b46024426b808b08b61dc40ac82eb00f202fc000832d003a01dc03f8329004a005c011876106620cfc1a089430386006c37582032e2602dc024819b071a06ec854811f02fe263418f8b1480931dc402484a71296072c2ff915102be02a2024c01b00ba00743b8838f0c0a260454991510fce1f942de89bd24ee042402482828123036c04d80910b460c9206dc09b0062022c3b8840305c62bbc26b80db01a603dc083807f12b1041e0458cc70f0e331207bc21116fd036e04580f701b61e4c3c68cd300fe2e2206dc08b01ee0c4c3c48ccd00fe2e0a069c2211b51030e2c082908137024406180d30ee21db4018808b05d20a2c04d832b2e260a7a04dc09102b21dc406181eb01360ba4060876d01160a2485483cb020d034e018877101b5030e3b8809b056a20fc04580d315ad026e076809b20862acc908409b816e03b42a1809b2096022c34287290186100c14f80310ee207ac1cd82251a3237741e4880881871ca434280310ee207ac1cd8305023209bcb4780c3108624c40bb879d044a2022061cabb2561026e04880c3082600c494287e510421f9c423859b210a04ac0a684eb01da04ec01c82371566006c3b881eb016e026c08b817b2c8a05a40a3805082f739c473790d9007a438a08bd1231d163a2488c803da50a1f8c441814d007213b49ba803d01dd026e00d81590ee207ac03a832d0632073415681a7013643c2076c23f02c208ec05b872905fd030e04880310ee2030c06dc01d05d20a2a061c7710eda006c0f5808b01861a14341921723f241444fa8337226a05a408340c38062022c3b8876d053e07ac06d80c3079625ac4cc40db812200c404587710eda0a7c0ac971301b60ba406040db81161dc485480d38502041a061d7130ee21db400d830503d6030c03f80ed06da036c297898d00ba046cb2280b704690246018808b012202fc069829f0ee20e041b68363080202f40ba830503d6045c0ce817b0f3605ac341819f812a41320bdc16b0d0a0254825416b803a019c064811482cf02540b2d03508fa40f208bc4d715dd034e04880bf0116034c03f80c281a702fc3b8838106da02f407680d3059200742d180610b321dc41c0836d080205d418281eb033a032404d8ab502ca0c8c0b340d396be2d843b98b62817f02fc3b8858509ae007a048c08b0122168406940f793121e343c48db681a71dc41c0836d01ee034c03f8dac81a71dc41c0836d01ee01fc6d587870ee20e041b180bd1ab635041d780d31a1503de07b8b7f16fa1e1c5bd40f781ee2e243c98b8481ef1e343c48b828123022c04882a481a70a0421540918ee21004069838106da0c140f5801b012205c44a1876b29ba1aa429f4091833a162c29e408d86de0e02045c77101ee024404584d70d9a05640cf85a306620482045c0910d9a0234045803100361e9c00e806f12920a72048c08b011a024407b811702d60ad405b87a5056a108c086416b8062135c1c7866b053a05aa08bc091011a03dc045803102b21dc424a84a70e32045c151897b02420cb40b5c533003a108c17c411781221254a3480b7011a03dc045864d02b21dc408b81a302d6366c67b8d511b1e03140cd86c303a20d44a76839b021e0c34337884b13de365a0b5c49528d202dc32681590ee205ac3c88d0b1b8e356c06281d1087e53b4425810f11a219bc47e8dca82d71254a3480b71a320e24062839b1bb21d246ae94ed0456043c3378dda822f0794661410f8652034c06040f7811a022c1308533006208cc18987791b7607e45c3408d81221dc417b815901ed022e04881590ee2022c07b82f6811700c4087808b011a) (ReplayFast.packedGroup 6 0x4400b80230da60e1c24a84d7016e058ca7c8c3f00924e848548208804752440fb81ff0181005e00083d1079a000c00387710e1e0fd416240118386056400083d1079a000c04d877104fe30040038381011a0dac05b81f70da60e1c39f870f0041000e0008003079a001c1448011062a5244045401180061dc408c811304de001c00083cd05121cf439b863d0c7254f4008815900620afc0ca820901fe42a2008c2b5032e074a001c017000e0a24000877102b2070c001802300221ba49d081a3145e06544da90a9030a036406040118002150400880310e461df42cc8827005d008e00184a7000e0a2425886448007001c1448017002200c403784b100360564000873d0ee20bf41c78003135218640118025004e26cc060829d02ea067c34189cf012a0172012c0070512019400081f707b20b7c3e54023800212c41c780070512005c008873d0ee2056417e89a90efa1664032803100de0cfc03c889903ee0a741ec87cb0d060b3c0144011896200c40e1815900021dc437588572506004403c9251136a0bf200bc0070512000439e87370ee20ad430b8969038612c46b389b503a5001e0008031002e008c012800707b601a402c8bc117761e0c5d74007802e001c05a8022804b001c00b80230c2e033425880010036179403640238002008c01880692e26024c01283db0ded0096000803100d2008cb898093016e079a00bc023006200043b88017018a01a4b89805104a200b200bc0070046005c3b880012b4a0ad42bf80e6804700c4037807c802f005c0e1801b000e00c412280010ee2030c15a810f004601c403980572c520cc405f83db0049015e30b926109621cf415a801b0dd6070c2a881010b0e10d42d9947300da01a402b40d3878e0a340b640cb97922f643ca8bd6818700c400080692e26030c049c3d300a1005e00b809300fb000439185a100fa022411f816104f61772049c0010ee2005c60081c301361b24387873f0dae032c35a814901ca001c01882450736030c06983db02d202dc04980db04820d342118ce712b633e206dc0010ee230040e1809b0d9205240398345067e091c72b819c812703ec04980f5041d034e00087ab021648e404980730181032e000877107a6100c171810a818726041ed80ab816e025e04b80ab140d005e0e1801b000e00c412280010ee20ad430b9261021e01d4011801700e201cc00e80c30bca2cb2061d4ad017f1bac1a582410806260205ac01b0962000439e81c3057a0092055c2d3086d025e64d8c910596324a032c27719fa347c3ca8d1a80931dc413781c3048a0004600873f070a2c54387802102460bda012c9690bca258a010c4d7187d001e018802100de019404b80ab08460b7442187e1250a00940248065012e02d4055842305ba210c3f080bf000e20cc0c940bfa50a4132055c09700ca009402480b5015602fc0618257000e4042061c007200102fe136825b000e4502055c0b500021c8c2f3826d0156167c8b2409780ca00840008025009202d4391868301ce166404b85e7015709b40659164812f039c341801b00021c8c2118097015640dc17f91ee8157000439e87710156324c650877b10d23272055c0010ee20b8431f8295195e14b42298caa812f32a41e88c9480cb008402cd71300dd00863b8809b0036000401280490156070c0ac80b5017e019414e829102b617f4a4d8333067e046407482e50efa00842908529070a1b5c08a8059024a053c4c0816a80cb1dc400d800121fa1c8c00e832b2e26332c65d809700c902fe3b8809b02b200043658a2f10d20e14199837509ae17f414e801d06565c4c668826901a5022e0ac808a816b0094015801d06565c4c2d0842681571dc4374803704de0074b89832b0fb9022e3b8808a813700043b88a508123108c0998cf681170e044a980c080930094000877110ae1c3c941893909460a1c8a38075003a012434e873f096218641518057058230541959713148e02ac658405787b62602024c6eb00021dc442b928306721c3c02480c50e7a12c431d82bf0d6501263b880012506215c1438075003a1c3c8a384a3004a0cacb898ca719360b0c658402d816e0932014c03100021c8c014903f104e02542a0854302ea05749014029803600c40149037084611f46ba88671af500a600d803100021c8c0518827012a15042a1817502ba47ba012c06900610006012800106d61dc40e6807900610006000802d209601240188029017e0092024c02d000200c405a801d0846006c024805d011500b601880b5003a108c0164049800200c405a801d0846006c0b290510d0635d2000c031016a0074012821f00924a143f187d900ae5a640488001241a0e448cb4001812200a40188159004a1dc4000809b08b5024602b8031016a00a4012821f017e00c494287e30fb21f9c423801d012a05d402484230122016c1418a6c8123024412340578062009402b80b5003a087c024801b23e600063b8802527420dcc3748031250a1f9c42380b5003a02540ba821f0846070c0ac80010c86095414482d504820a4c07b40578062009401481590ee2116c04d8031016a007422d813b012a009410f80490052006c0008771017e4364577894323da015c0be8169022d02fea3480df15ad02d6014803102b200943b880750166116c00883290242030c05a40118676)))) (q (q (ReplayFast.packedGroup 6 0x1ef4002804f0b7202e4016966500420bc41a280530d261804b898127001e009c04b402d800e00c400e84130b521ef402785b90df61ee4b608005038651ac3ad87590b121accaa985b7071e12c40558027800a031402980328043104c2d496c1038605641728007006200743de804f017216e400280e9115a5c4c0078097023a0312007c2c305a2329a003c5a9000a070c00d841300ea180c14e829100564f9428d85150062125c00386fb0dfe013c4a4800d01ae003c3dc935900420a2c207819d016e038c45695930336025c1774021881a303a007c413038600142d48603053a00ac1488515000e4f9424b86ff001a035c00d86fb129200c4027852b092a146cb60872300420cfc2fe8aeb004e02f412c80b703c20f6400781f7007606ac1184027853a17f457587230056001420980b7001e025c1eb83db0a760312010c72300ea00140e1815908260d2c60785f701d21ce4456819b0286025c007c23b05fe0582006c267135d001e3dd87bd05da1c3c145840f28ea05e40e396a90e89001600780610832001c00d91d320663b94774811d23e600148f1802b004a47ac00691f4800b006c0078007006240cc86b811d23e6280c3f187d90fce23ac3ef812f007202647748ee500c2018c0408225058e00148fa806b23d659b48c5400580c202640028019257a12e439787270a8a57b456c400f800e0474018802127fa1f8c44187d90fbe222c04c803f000e003c1028e6b1cce43c420f8419082a433c013801521c225bc03180a3025a088c43088d9116611f4077931d119204142df85f108e100a63938152804f399c735820500560094874800d21e5003e01080312a6a003c0134025852214542d481c3038d003e20c9535025e4ff43f292770fc61ffc3ec87e70f8e00fc0aa84f1274a3b44007800912fe06842de824b01020c1c3639747004a5baa013c1910056019a012c255069e0e6c18688510576221c012802b0cbe481a012d19d28424842011cf0700563be2010c031000e070c7f18161260e13c420c903b205a0a4401585a9023a1454821904b0b3a4d0c45d88b511d6227c11381c720990056b978e6b1cce00f48704007800e0046000904e800f000400382b1082a106420f8045002248549fe87e30fb21ffc0188015002f000487a401589e204bc00b8015059a510200bc00105624ff43f187ff0fb20114b0684f1115204bca9a81a1002a25fc00480cf0d8e02041868223109617a40158efe8023001c000972f21e9001e00d8180800747dc000c77100060c5c00380010ee2000c3a18159006212c40f5826b13ca004403780170fce21bc01091d904e255341bc8095057205d42a0838f1d222a1a010c0170fca49dc058800080230004001877102b21d0c258826b0e821b2c0f58031000e1c8c03780110d0616844138541056a0e3c338863b01960194063816e802f001c94280308023000c0ac801102e605bc2d180f08023000c3b881eb1845001e00385a10021001e003800100061dc40ac8743096209ac56f819912d100460018771062e00040088857018e168c1ca401180061dc418b81eb002e00446b740178ee2000c0f5800102b21d0c258826b006201bc00b933915be0c5c6c78d7d08a6087200bc00100061dc40ac8743096209ac3a086cb26722b7c18b81eb00361a0c81b80f90ef635fa008c0030b46001c000877102b21d0c258826b0e821b2c018831703d635d46bb877b1af601bca3e95a5015201da003c0030ee20c5c2d080070b4604d41ca4007806216840018771000205643a184b104d64ce44f283170e46001c8ec854325ca04ac097804b0dc5001e01880010ee2000c3a1806f000e1a0c826803100021dc400187430b4207140ac84b104d61d04365933913ca2b7c18b81eb0e460ad44b4854104aa15a497288bb025621bc02583b702623092003c0010ee2000c3a181c502b212c413587410d961ad499c89e515be0c5c0f586231b1e35f46a88d9906fe35d41aa80e508a60c4440f85ca8007005c0038255000600c40108039014e1f9493b882100020f141ed83d700220e6c39185a105fe1c9473f856d0046108c04a969717f630141f98d0306a5008e0fa80af0479005e0038255000600c40108039014e1f9493b80010ee2005c0a583db00221c8c2d08ab30bba506c030845310250086000800707b60044010816108461a14611402180021dc400180170e7e1b4c36a800700360f6c0088243206a108ca7a4017802e108c003801102b2000413584d707b6086a00bc003000e095408640078006001c000877100421b5c39f870f0e221c4c00b89d900220e3c26b877c8043001c00b949100021dc401280210046215a010c003016e00c4003801703ee0044013849709ae0084059804f003a03340484027800602dc0ac801100021dc40144025800602dc0ac8007002e00443b88001004a009c014c26b02960192013c0010ee227640104025800602dc01881c302b2001c00b94910022026c3b8800118021c3c0a486c9050e1da401284d7021a108c67c950719e50096a4881f7004a060c1b88027247215fc14280c0804f4bb401383dd04b205c4919402781a605b42aa8284804b07dca48820b041a5bfc1b080d3015a0f72011c32928f9005e00180010136006c2cb40118006026c3b8800104fe300400383d3079a0f441de81590386) (q (ReplayFast.packedGroup 6 0xac40028031006a48ec3f292770fc61f643ef92430fce1f1c01c801b062e104c031847d003e4564029831b004e020416982c700164642013c001000a0c5c18d8053003604ac0d581a51da60a5c88e401f800200d4003801b000a00c4004847d1de2110c01c82b124761f7c04c806305ce1f9493b87e30fb21f9c41482750832107c072822503be06ac014801f036e464200fc03901aa07640ea86c70b822332005c2750c162fe41908a0c8013000400382b1000a00c401a923b0fc61f643f387c704ea00e418b841902b2104c016802f010a002c02d80090076030402f8aef242a007ca8a8027059650840224027806203946808c3107aa05a4013829d224101160008d3719ba2f9469e8681078619ec694403b800200c400382b1005e00d491d87e30fb2021c0d2812b0072021400587e70f8e211c13a829305ae50843408001000e0ac420c831702b2104c02f80bd15de01345cb82eb0786322c33d8c80805f001c18b8005006200cc18d802e80670004b8982b0805b000400382b1006200d491d87e30fb21f7c01c80990036110c031925905ce020c9bf821f0356069401685a3006648548ac8ea7007900ce0008005006200d401c8007056248ec3f187d900c6020c0d2812b24b20b1c3ef92430fce1f1c13a83171da644cc8d4969f298d00b6019802c805f000400382b105a6087c209802f00ed00d60008007209d00be00080070562106400280e50826355405e805f14ae32241558db7034a14cc5bb402780ee3554027804b1b6d00862a18607097a026401c80a50fbe1fa495e818923c5003e030801d0472110401f8161047e00ac04c80a5138208ea003c5a9000a00c40728413000e007420c8021027e1bfc3de8027059600bc0078365006a06ac6a1804b1a4900d65af804b16ad00be0028031000e007401382d305a216a420980210dfe1ef409f84192d82039401a802f0352011401d8b2300a206ea01dc365009600ea022c0bd168100ee05e8b3a805f00d4002813f06621064072802f16fa0d940258b64806b0cc420c800501ca06ac0d2802f06ca02f4647804b18fd009e0028021027e16a4013803b0356069401a403b96f606a405e8b3e804f16a420980210dfe1ef4002813f0062001c00e841901ca003c032836503562d9c0258b82804300140188007003a104c2d496c103860564010803b01c201143dd804f00f2060c0348073068a082c45680e90ade012401382c300b2015c0d58d0b1456312a02bc057165d01662958217092a0aaa02bc22d02de0f6c5a940279a8206ac0134049838a105420c841f01ca0b4416580490356015c0338059045a2d22033c2cb038a105420c841f01ca213c0f6806706162f7c1168b5680cf00044258851149a233c3aa87530d02194c34a868f0b92351a02bcbf7045a2d8a024c0011a8a337c69f884f0ca62c5c6924045800a00ec07080210062001c00e84190b5203943cf804500ae019c16882cb0092350c66f804b109e3492024c00501ca06ac0248ce31692012c07e8cd880cf00140728057083201940d5804900ce0b0c6a48b5d009603f4693406781ca345c5a9804b01fa33a2024c1510091019620c8dcd1a82012c1618d5b109e342a02bc057109e01645f882c317ad016616882cb1785015e20c805705962f7c0258bf280af316c5ff804b8002295a022c4130076038401885a92d82070c0ac8106807700840188007003a104c2d496c1008a1eec007840d005e02f40d4804b000a070c01d80bb045a084c9e44051925e0122025c0bd17420b4c5c6400f800a00c4003801d083216a4209800e80930f6c0244045804200140188007003a10642d48413008a003e01681a91302097c0a8804907b6025c166800e809305bc14c859d23b10116010879f0062001c00e84190b52104cb60801b017a0114019802f034a07c410c852b0b22047415580b7092a017c08d804905a6474c0f98bb68093342c0f08c4a808b02f4010879f000a00c4003801d082616a4b6081c3003606a401d81370a560a3c2c8811d055602dc24a805f0236011463c81e11741011620c82d323a62e341ed8c66807706ac0d48044804300c4003801d004207ec20985a90f7210343de96c1000a070c01781a9035602ec05e803b008b2cfc1698b3680774f242988213045a2e642b18ba4805f00bc019c03305a600d605e8c8c806702f4637402f800a070c20981a504324f240398213045a2edc1698c4a804316a420987b9000e00c400e8021081e01e412f81a9005b00b416982cb194900b66a082c7198500860038031003a16a420996c1000a070c0ac82e500420b0c16682d1001e350405c81830356082c013cbf1045a2d72010c02102b2070c20985a92d820b940038031003a10643de86fb0f720014013818300d201cc1a2820b00a622b401a82db151a03743ac86b30ba60aac24b966103de07b491983df23b605bc0ab8bd6804f00842d484130f7a1bec3dc96c1000a070c013946b0eb20bcc35981c101a1009e08e8413000e00c400e8097004205640e185a92d820b94013818b0189009e0ac81c3082616a4b6082e5000a59940038031003a02e404b802100362a346c8962b004e06d415580770a6e125c2759261027a017401c80a70fce1f1c00e811b231611948fa4027800a0a6c01a402182b2070c20985a92d820b940038031003a) (ReplayFast.packedGroup 6 0x5f48908ed302d20134b838c48800f00140058001001e001c8ff801b2411001e005801d000248ec3f18883007e003407780072425003e002844100160074000800f08fa413446f808920864c1c2a1859d1fc6098c029902d0636027c809400f801640ea002c005001e01ac005801d00025c4cb8380a300324822007c06b000a003c005801d000248ec3f188830fb21f9c43782750026003400f830706364774010c73100b1004e005801d00260002007c00b003a0004002800f0027482434080732329003ea9a800d21e50016005805d0b5250547f1807d00020014281806b09a61104005903b209a3fcc25c8a811bd10016002860f017a2452002c00b003a1104000903b209a3fcc30384b9013a15244518849000a404a003c00b003a000491d87df04ea0264003400d80160074000923b0fce26f4303833d28e1002e005802b0476002c030800d27fa1f9493b80690002188ca96800f004a0aca006c1610017002c0158001103a1f8491d8abb001a00440128001208654b4816400d8002002c40e87e12476004a005c00b0002188c05b400b801a002c009c02b2086150c14e85eb0002413417d901280170034005800124761f9c01589bd108e00d4020807700fe0a4c145817500b6167402592131c96158ca38400d80160004006923b0fce00ac4238035008201dc03f8293051605d402d859d0096020472584eb00410036005802b000200b482196071491002e00086810056002c00181af043a012c1d18012801700040158681001a002c909904d0252008c2ce88a90b521cc402d90f327ca47740ba817d092a3804898400b801a00ac005808120862f6c009400b80021674023805b02ea0a2c14980290e6200b491d93970fce01fc005402d8022009481640298b3a150c00092f105fe581a006c03f000200ac34085bd2e0e171c2e285bf0c520034011801300220bfc040401380560a7403a85a9004a004c2ae4023a4260bfc826400d8056000434084eb001a484c0a6904c801b03249f28497092a000401584eb010601d40818025001a008c816904300ca3ac4036859d026205d46268dd31a1a07841454023869a152c27582910a2a146c015803708ce000431183492476092c0118f030fce1f94437927704e601642b58379060e15142a3869703361f440fb81870622039403840218b52157424b805f001a0db44b04013892e003437f80290a7d0006009811d00060004008400b908e00ea000c069002612c40ed800b08ce11f49ba805700aa02240518001007a16f410f80810926168c03e81eb00f201bc0b780508017009c015808127fa1f94410972f029a1674275805b02ea05f4145802d002e011400582910a3601d4b7188ad00ce035a00dc01b004100360e1800c800300040dc4005800a01ea041c0010281017600d805c80ab000400d80548103000490a407d82b203c203cc159068d01de002835880e700144fc4071803610d2037c0012e9101b6002842480d30004158406783860a3a032c005154d016e00281b080b300141db405780023c92028c0051809013e0028cfa809b006c21e404b803647aa024c01b23c5011e00281b2808b000489940038036000a021c01b2315010600282d88077001416a4035800a0b72019c00122bd00be000919a805b0004050401380020014825801308ce0074124847d00c64dfc01c8089243e3c6c78b95350b52028c9fe803d21e2584411182290fbe1f8c908888b0fb2220c05b896f039e007c096850311920c1c18d82a71166476c897886106f62f12009d207000200140e1904b0026487c01585a92e1e48440888497029a421400684eb02562582014c00502b204ac0d68175018215341764013800a412c1248441013200a490e8013097a08fc78d8f1727fa150c0a687e70fbe21649d584ef09da211c09c952e805300ac9084013800a0a44281802b2096092425e823f02224ff484281c90fce1f7c03f8847113e0e5c17a4009a9ae1f8c44187d9007211f44b7830f263a05149cb400785fe189caf24005800200142098031000e0c5c004801300a60c6c0148075006e0a440158515011e485401a8039005a03ac05291370b3a13ac023402d83860564258802d0e7a0aa2016c31b015a5bb2014c007002200040028007062e004c18d8031003600e405287e30fb2220c013801f23ed009e000920a803f00e405180ef12de051498e40138002001c00d91f70112000401a80310012001c00582b126ea482a005c011000200ac90a82b10062006c2ce8543104e1c8c005915923f60894258801323fa51a42de89752321004e00082b100264642005c001006200ac90a859d0a86209c3918039014a1f7c0448001088200ac90a82910a060ac401882250016007c90f84b128d216f44ba91a8803f0004910400b913e150c04c93c3097a01042bc40098002001c00f802b242a0a440028031006a002418b800b00660ac491d87e7105209d400d8623082a10640728181011210f403496d90b3a0bfc5f68bb9193232fc5d981d70a260f0c2938a571ad1007e00080050062001c01a8009062e002c01982b124761f9c4148275003647a48af80430b8e51e409581a503ae10b42758307022a4492005c001056200c491d87e510421f7c921920b00020c6c0298031052200ac0479215226605042ce84eb2c9900260008009000e))) (q (ReplayFast.packedGroup 3 0x10a002c5a9000a001c005800d20760004006803f088211f48218543096e003c13c8458801f12dc23e806308820004009888d08da1414237803f0fae02142ce85431c5219342e2800f28ce1c9ca9240138a8659e4000400f89d616f400084b70a86110410f81bf0002002c00e93071fc6497c04487d5116a25bca96812b2ca240b2006c03f001600740008099247609d43f387df0fc621bc3ec8883001a4dd4a9a80a301de4c74044822309da003c874801f060e0c6c01091d8801f110401f806305ce11f44458001096e57941d3846e801b002c00e800124761f9493b88210c4647fc00a859d2a5a011c02d91d70256) (q (ReplayFast.packedGroup 2 0x14a9a8016801b0014001400980120034005801d0002001c13a8623000a4d043a1819b009d003600281eb00130c6c005801d0002001c13a8005004e002400140078022001600380050439001e005801d0002001400381af0d0201cc021400780d6002c00e800124761f7c00280490096110c2a184b72872) (ReplayFast.packedGroup 1 0x31000a000c005801d0002001c91d87e700720024002800d00665924017400d800e002c00e800926ea0222004c00b000e00340048005004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35801 : (runProg 6 (evenMask 217) (s35801,get4 s35801 0) p35801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h46 h52 h70 h72 h80 h85 h100 h104 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R Z6954 u70 70),(R u1 Z3 1)⟩,⟨Z936,Z4360,Z7788,Z936⟩,⟨(R u91 Z1585 91),(R Z5125 u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2645 u116 116),(R (R Z6016 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z162 u8 8),Z3633,(R Z7105 u85 85),(R Z162 u8 8)⟩,⟨Z1119,Z4544,Z1119,Z1119⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z5248 u100 100),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2863,Z6254,Z2863,Z2863⟩⟩,⟨⟨Z499,Z3840,(R Z7322 u85 85),Z499⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4698,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2168 u110 110),(R (R Z5469 u100 100) u120 120),(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R Z3100 u116 116),Z6600,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4154 u14 14),(R (R (R Z7584 u52 52) u85 85) u116 116),(R u16 Z731 16)⟩,⟨Z1461,Z5041,Z1461,Z1461⟩,⟨Z2414,Z5723,Z2414,Z2414⟩,⟨Z3272,Z6804,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3472,(R Z6977 u70 70),(R u65 Z24 65)⟩,⟨Z992,Z4424,(R (R Z7851 u52 52) u116 116),Z992⟩,⟨(R u16 Z1625 16),(R Z5143 u14 14),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2748 u85 85),(R Z6066 u70 70),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3668,(R (R Z7168 u52 52) u116 116),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1160,(R (R Z4576 u100 100) u120 120),Z1160,Z1160⟩,⟨(R u101 Z1897 101),Z5326,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2934 121),Z6391,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R (R Z7366 u52 52) u116 116),(R u91 Z544 91)⟩,⟨Z1354,(R Z4904 u14 14),Z1354,Z1354⟩,⟨(R u108 Z2250 108),Z5508,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3155,(R (R Z6696 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z775 u80 80),(R Z4186 u14 14),(R Z7625 u85 85),(R Z775 u80 80)⟩,⟨Z1504,(R (R Z5069 u14 14) u120 120),Z1504,Z1504⟩,⟨(R u46 (R u16 Z2451 16) 46),Z5751,(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,⟨Z3293,Z6827,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R Z7008 u70 70),(R u1 Z40 1)⟩,⟨(R Z1039 u116 116),Z4458,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5163 u14 14),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2800 u120 120),Z6150,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z352,Z3752,(R Z7226 u85 85),Z352⟩,⟨Z1202,Z4612,Z1202,Z1202⟩,⟨(R u37 Z1974 37),Z5398,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2952 57),Z6449,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4070,(R Z7496 u85 85),(R u108 Z611 108)⟩,⟨(R u91 Z1388 91),Z4934,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R Z5568 u120 120),Z2276,Z2276⟩,⟨(R Z3207 u110 110),(R Z6730 u70 70),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z872 65),Z4250,Z7657,(R u65 Z872 65)⟩,⟨Z1533,(R Z5087 u14 14),Z1533,Z1533⟩,⟨Z2548,(R Z5788 u100 100),Z2548,Z2548⟩,⟨Z3319,Z6875,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R (R Z7049 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z1101,Z4508,Z1101,Z1101⟩,⟨(R Z1761 u100 100),(R Z5190 u14 14),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2828,Z6213,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R (R Z7261 u52 52) u116 116),(R u65 Z450 65)⟩,⟨Z1229,Z4652,Z1229,Z1229⟩,⟨(R u121 Z2096 121),(R Z5427 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6536,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z666,Z4116,(R (R Z7557 u52 52) u116 116),Z666⟩,⟨(R u27 Z1404 27),Z4977,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2335 46),Z5661,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3252,Z6761,Z3252,Z3252⟩⟩,⟨⟨Z910,Z4306,Z7736,Z910⟩,⟨Z1549,(R Z5103 u14 14),Z1549,Z1549⟩,⟨(R Z2589 u116 116),(R Z5871 u120 120),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3373,(R Z6912 u70 70),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,(R (R Z6959 u70 70) u85 85),(R u1 Z9 1)⟩,⟨(R u27 Z954 27),Z4370,(R (R Z7792 u52 52) u116 116),(R u27 Z954 27)⟩,⟨(R u91 Z1592 91),(R Z5129 u14 14),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2708 37),Z6026,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z167 u8 8),Z3641,Z7118,(R Z167 u8 8)⟩,⟨Z1139,Z4552,Z1139,Z1139⟩,⟨(R u37 Z1882 37),(R (R Z5273 u100 100) u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2881 u52 52),Z6281,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z507,Z3859,(R Z7330 u85 85),Z507⟩,⟨Z1324,(R Z4710 u120 120),Z1324,Z1324⟩,⟨Z2188,Z5488,Z2188,Z2188⟩,⟨(R u57 Z3111 57),(R (R Z6676 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z739,(R Z4164 u14 14),(R Z7592 u85 85),Z739⟩,⟨Z1473,Z5054,Z1473,Z1473⟩,⟨Z2424,Z5735,Z2424,Z2424⟩,⟨Z3276,(R Z6808 u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z6981 u70 70),(R u65 Z28 65)⟩,⟨Z1006,(R Z4432 u100 100),Z1006,Z1006⟩,⟨Z1636,(R Z5147 u14 14),Z1636,Z1636⟩,⟨Z2764,(R (R (R Z6085 u52 52) u70 70) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3716,(R (R Z7184 u52 52) u116 116),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1169,(R Z4584 u100 100),Z1169,Z1169⟩,⟨(R u101 Z1902 101),(R Z5363 u100 100),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2940 121),(R Z6401 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3883,Z7389,(R u91 Z557 91)⟩,⟨(R u27 Z1364 27),(R Z4909 u14 14),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2256 108),(R Z5522 u100 100),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u46 Z3172 46),Z6706,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨(R u16 Z787 16),Z4202,(R (R (R Z7629 u52 52) u85 85) u116 116),(R u16 Z787 16)⟩,⟨Z1511,(R Z5073 u14 14),Z1511,Z1511⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z5770 u100 100) u120 120),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3300,Z6839,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,(R Z7030 u70 70),(R u1 Z44 1)⟩,⟨Z1046,Z4466,Z1046,Z1046⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5172 u14 14),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2804,(R (R Z6156 u52 52) u116 116),Z2804,Z2804⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z3763,(R (R Z7234 u52 52) u116 116),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1208,Z4620,Z1208,Z1208⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5402,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2956 57),(R (R Z6478 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z640 u14 14),(R Z4082 u100 100),Z7503,(R Z640 u14 14)⟩,⟨(R u91 Z1392 91),Z4952,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z5581 u120 120),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3211,Z6737,Z3211,Z3211⟩⟩,⟨⟨Z887,Z4264,Z7680,Z887⟩,⟨Z1537,(R Z5091 u14 14),Z1537,Z1537⟩,⟨(R Z2563 u52 52),Z5841,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3327,(R (R Z6879 u52 52) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3594,Z7056,(R u65 Z115 65)⟩,⟨Z1105,Z4518,Z1105,Z1105⟩,⟨Z1773,Z5194,Z1773,Z1773⟩,⟨Z2832,(R (R Z6218 u52 52) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z475,Z3823,(R (R Z7283 u52 52) u116 116),Z475⟩,⟨(R u72 Z1235 72),Z4664,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2112,(R Z5439 u120 120),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6555 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z703,(R Z4126 u14 14),(R (R Z7561 u52 52) u116 116),Z703⟩,⟨(R u91 Z1424 91),(R Z4998 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R (R Z2353 u14 14) u38 38) 46),Z5695,(R u46 (R (R Z2353 u14 14) u38 38) 46),(R u46 (R (R Z2353 u14 14) u38 38) 46)⟩,⟨Z3259,Z6768,Z3259,Z3259⟩⟩,⟨⟨Z920,Z4316,Z7740,Z920⟩,⟨(R u27 Z1554 27),(R Z5107 u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2593 u116 116),Z5965,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3380,(R Z6918 u70 70),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R (R Z6966 u70 70) u85 85),(R u1 Z16 1)⟩,⟨(R u91 Z971 91),Z4388,(R (R Z7843 u52 52) u116 116),(R u91 Z971 91)⟩,⟨Z1603,(R Z5135 u14 14),Z1603,Z1603⟩,⟨(R u37 Z2716 37),(R Z6034 u70 70),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u72 Z178 72),Z3651,Z7135,(R u72 Z178 72)⟩,⟨(R Z1147 u70 70),(R Z4560 u100 100),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1889 101),Z5313,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2916 57),(R Z6349 u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z511,Z3863,(R (R Z7339 u52 52) u116 116),Z511⟩,⟨Z1331,(R Z4718 u120 120),Z1331,Z1331⟩,⟨(R Z2195 u44 44),Z5493,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3136 121),Z6686,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z765,(R (R Z4174 u14 14) u120 120),(R Z7596 u85 85),Z765⟩,⟨(R Z1494 u85 85),(R Z5059 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2431,Z5740,Z2431,Z2431⟩,⟨Z3280,(R Z6815 u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R Z6996 u70 70),(R u65 Z32 65)⟩,⟨Z1016,Z4442,Z1016,Z1016⟩,⟨Z1650,(R (R (R Z5153 u14 14) u100 100) u120 120),Z1650,Z1650⟩,⟨(R Z2774 u38 38),(R Z6089 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3722,(R (R Z7211 u52 52) u116 116),(R Z322 u8 8)⟩,⟨Z1193,(R Z4588 u100 100),Z1193,Z1193⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z5369 u120 120),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 Z2944 121),(R Z6429 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z582 16),Z3888,(R (R Z7393 u52 52) u116 116),(R u16 Z582 16)⟩,⟨(R u91 Z1379 91),(R Z4918 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),(R Z5544 u100 100),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u46 Z3178 46),(R (R Z6718 u70 70) u85 85),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4216 u100 100),Z7640,(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1521 u14 14),(R (R Z5078 u14 14) u100 100),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u57 Z2497 57),(R Z5778 u100 100),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3309,Z6846,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,(R Z7034 u70 70),(R u65 Z65 65)⟩,⟨Z1067,(R Z4474 u100 100),Z1067,Z1067⟩,⟨Z1712,(R Z5177 u14 14),Z1712,Z1712⟩,⟨Z2810,Z6167,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z411 1),Z3784,Z7246,(R u1 Z411 1)⟩,⟨Z1216,(R Z4636 u120 120),Z1216,Z1216⟩,⟨(R u101 Z1998 101),(R Z5414 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2976 121),Z6489,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z647,Z4094,(R (R Z7518 u52 52) u116 116),Z647⟩,⟨(R u27 Z1396 27),Z4960,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2313 101),(R Z5604 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3233,Z6747,Z3233,Z3233⟩⟩,⟨⟨Z898,Z4280,Z7685,Z898⟩,⟨Z1541,(R Z5095 u14 14),Z1541,Z1541⟩,⟨Z2573,(R Z5849 u120 120),Z2573,Z2573⟩,⟨Z3339,Z6883,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3604,Z7086,(R u65 Z125 65)⟩,⟨Z1109,Z4526,Z1109,Z1109⟩,⟨Z1789,(R Z5204 u120 120),Z1789,Z1789⟩,⟨Z2852,Z6223,Z2852,Z2852⟩⟩,⟨⟨(R Z484 u14 14),Z3828,(R (R Z7287 u52 52) u116 116),(R Z484 u14 14)⟩,⟨(R u72 Z1244 72),Z4672,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u46 Z2135 46),(R Z5454 u100 100),(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨Z3052,Z6567,Z3052,Z3052⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4134 u14 14),(R Z7568 u85 85),(R (R Z722 u70 70) u110 110)⟩,⟨(R u91 Z1428 91),Z5010,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,(R Z5711 u100 100),Z2388,Z2388⟩,⟨Z3264,Z6776,Z3264,Z3264⟩⟩,⟨⟨Z927,Z4328,Z7762,Z927⟩,⟨(R u27 Z1564 27),(R (R Z5111 u14 14) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2616 u52 52),Z5991,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3386,(R Z6927 u70 70),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3449,(R (R Z6970 u70 70) u85 85),(R u65 Z20 65)⟩,⟨(R u91 Z980 91),Z4412,Z7847,(R u91 Z980 91)⟩,⟨(R u16 Z1620 16),(R Z5139 u14 14),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u101 Z2732 101),(R (R Z6050 u70 70) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3661,Z7144,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1151,(R Z4568 u100 100),Z1151,Z1151⟩,⟨(R u101 Z1893 101),Z5321,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2930 121),(R (R Z6385 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z522 27),Z3873,Z7359,(R u27 Z522 27)⟩,⟨Z1347,Z4726,Z1347,Z1347⟩,⟨(R u108 Z2203 108),(R Z5504 u120 120),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3143 121),(R (R Z6690 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4179 u14 14),(R Z7603 u85 85),(R Z771 u80 80)⟩,⟨(R Z1499 u85 85),(R Z5064 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,(R Z5747 u120 120),Z2435,Z2435⟩,⟨Z3284,Z6820,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R Z7000 u70 70),(R u1 Z36 1)⟩,⟨Z1029,Z4448,Z1029,Z1029⟩,⟨(R Z1656 u80 80),(R Z5158 u14 14),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2784,(R Z6094 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z331 72),Z3746,(R Z7222 u85 85),(R u72 Z331 72)⟩,⟨(R Z1197 u85 85),Z4598,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5375 u100 100),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2948 57),(R (R (R Z6436 u52 52) u85 85) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4060,Z7397,(R u108 Z600 108)⟩,⟨(R u91 Z1383 91),Z4922,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2272 108),(R Z5548 u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3197,(R Z6726 u70 70),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z842 1),(R Z4238 u120 120),Z7649,(R u1 Z842 1)⟩,⟨Z1527,(R Z5082 u14 14),Z1527,Z1527⟩,⟨(R u121 Z2529 121),(R (R Z5784 u100 100) u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3314 u120 120),Z6853,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3574,(R Z7040 u85 85),(R Z87 u70 70)⟩,⟨Z1097,(R Z4498 u120 120),Z1097,Z1097⟩,⟨(R Z1735 u38 38),(R Z5182 u14 14),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2816,Z6185,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z434 65),Z3792,Z7254,(R u65 Z434 65)⟩,⟨(R Z1225 u8 8),Z4644,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),Z5418,(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,⟨(R u121 Z2980 121),(R (R Z6519 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z657,(R Z4108 u120 120),Z7530,Z657⟩,⟨(R u27 Z1400 27),(R Z4969 u100 100),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2322 101),Z5632,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3240,Z6754,Z3240,Z3240⟩⟩,⟨⟨Z906,(R Z4298 u120 120),(R (R Z7723 u52 52) u116 116),Z906⟩,⟨Z1545,(R Z5099 u14 14),Z1545,Z1545⟩,⟨Z2585,(R Z5858 u120 120),Z2585,Z2585⟩,⟨Z3353,(R (R Z6904 u70 70) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R Z7095 u85 85),(R u65 Z130 65)⟩,⟨Z1113,Z4536,Z1113,Z1113⟩,⟨(R Z1814 u100 100),(R Z5218 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2856 u120 120),Z6237,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z491,Z3833,Z7291,Z491⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4686,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),Z5461,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6587 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4146 u14 14),(R Z7575 u85 85),(R u16 Z726 16)⟩,⟨Z1447,(R Z5020 u100 100),Z1447,Z1447⟩,⟨Z2403,(R Z5715 u100 100),Z2403,Z2403⟩,⟨Z3268,Z6796,Z3268,Z3268⟩⟩,⟨⟨Z932,Z4348,Z7766,Z932⟩,⟨(R u27 Z1571 27),(R Z5115 u14 14),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,Z6011,Z2639,Z2639⟩,⟨Z3408,(R (R Z6946 u70 70) u85 85),Z3408,Z3408⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R (R (R Z6955 u52 52) u70 70) u116 116),(R u1 Z5 1)⟩,⟨(R u27 Z938 27),Z4362,Z7789,(R u27 Z938 27)⟩,⟨(R u91 Z1586 91),(R Z5126 u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2646,Z6019,Z2646,Z2646⟩⟩,⟨⟨(R Z163 u8 8),Z3635,Z7108,(R Z163 u8 8)⟩,⟨Z1132,Z4546,Z1132,Z1132⟩,⟨(R u37 Z1879 37),(R Z5258 u100 100),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2868,Z6273,Z2868,Z2868⟩⟩,⟨⟨Z501,Z3841,(R Z7323 u85 85),Z501⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4700,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2170,(R Z5471 u100 100),Z2170,Z2170⟩,⟨Z3105,(R (R Z6673 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z732 16),(R Z4156 u14 14),(R Z7585 u85 85),(R u16 Z732 16)⟩,⟨Z1467,(R Z5051 u120 120),Z1467,Z1467⟩,⟨Z2416,Z5724,Z2416,Z2416⟩,⟨Z3273,Z6805,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3475,(R (R (R Z6978 u52 52) u70 70) u116 116),(R u65 Z25 65)⟩,⟨Z995,Z4426,Z7852,Z995⟩,⟨(R u16 Z1626 16),(R (R Z5144 u14 14) u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2753,(R Z6068 u70 70),Z2753,Z2753⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3670,(R (R Z7169 u52 52) u116 116),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1162,(R Z4578 u100 100),Z1162,Z1162⟩,⟨(R u101 Z1898 101),(R Z5330 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2935 121),Z6393,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),Z3880,Z7367,(R u91 Z548 91)⟩,⟨Z1355,(R Z4905 u14 14),Z1355,Z1355⟩,⟨(R u108 Z2252 108),(R Z5511 u100 100),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3158,(R (R Z6698 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z776,(R Z4188 u14 14),(R Z7626 u85 85),Z776⟩,⟨Z1505,(R Z5070 u14 14),Z1505,Z1505⟩,⟨(R u108 (R u104 Z2466 104) 108),Z5752,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3294,Z6829,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R (R (R Z7027 u52 52) u70 70) u116 116),(R u1 Z41 1)⟩,⟨(R Z1040 u116 116),Z4460,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5164 u14 14),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2801 u120 120),(R (R Z6153 u52 52) u116 116),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u72 Z385 72),Z3754,Z7228,(R u72 Z385 72)⟩,⟨Z1203,Z4614,Z1203,Z1203⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5399 u120 120),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u57 Z2953 57),Z6457,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4074,(R (R (R Z7497 u52 52) u85 85) u116 116),(R Z612 u80 80)⟩,⟨(R u91 Z1389 91),Z4937,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z5569,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R Z3208 u110 110),Z6731,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z878 u85 85),Z4256,Z7658,(R Z878 u85 85)⟩,⟨Z1534,(R Z5088 u14 14),Z1534,Z1534⟩,⟨Z2551,Z5800,Z2551,Z2551⟩,⟨Z3321,Z6876,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7050,(R u1 Z92 1)⟩,⟨Z1102,Z4512,Z1102,Z1102⟩,⟨(R Z1762 u100 100),(R Z5191 u14 14),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2829,Z6214,Z2829,Z2829⟩⟩,⟨⟨Z455,Z3817,Z7262,Z455⟩,⟨(R u72 Z1230 72),(R Z4658 u120 120),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2100 121),Z5428,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6550,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z668,Z4118,Z7558,Z668⟩,⟨(R u91 Z1421 91),Z4978,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2341 46),(R (R Z5668 u100 100) u120 120),(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3253,Z6762,Z3253,Z3253⟩⟩,⟨⟨Z911,Z4308,(R (R Z7737 u52 52) u116 116),Z911⟩,⟨Z1550,(R Z5104 u14 14),Z1550,Z1550⟩,⟨(R Z2590 u116 116),Z5872,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3375,(R (R (R Z6913 u52 52) u70 70) u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R (R Z6960 u70 70) u85 85),(R u1 Z10 1)⟩,⟨(R u91 Z964 91),Z4378,(R (R Z7793 u52 52) u116 116),(R u91 Z964 91)⟩,⟨(R u91 Z1596 91),(R Z5131 u14 14),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2710 37),Z6027,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u72 Z172 72),Z3642,(R (R Z7124 u52 52) u116 116),(R u72 Z172 72)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z4554 u100 100),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1883 37),(R Z5276 u100 100),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2884 u40 40) u52 52),Z6283,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨Z508,Z3860,Z7333,Z508⟩,⟨Z1328,(R Z4712 u120 120),Z1328,Z1328⟩,⟨(R Z2191 u44 44),(R Z5490 u120 120),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z3112 57),Z6678,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z761,(R Z4168 u14 14),(R (R (R Z7593 u52 52) u85 85) u116 116),Z761⟩,⟨Z1476,Z5056,Z1476,Z1476⟩,⟨Z2427,Z5736,Z2427,Z2427⟩,⟨Z3277,(R Z6809 u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3508,(R Z6982 u70 70),(R u65 Z29 65)⟩,⟨(R Z1011 u52 52),Z4434,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1641,(R (R Z5148 u14 14) u100 100),Z1641,Z1641⟩,⟨Z2766,(R (R (R Z6086 u52 52) u70 70) u116 116),Z2766,Z2766⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3718,(R Z7202 u85 85),(R (R Z272 u14 14) u38 38)⟩,⟨Z1170,(R Z4585 u100 100),Z1170,Z1170⟩,⟨(R u101 Z1903 101),Z5364,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2941 121),(R Z6405 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,Z3884,Z7390,Z565⟩,⟨(R u27 Z1371 27),(R Z4910 u14 14),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2259 108),(R Z5532 u100 100),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3173,(R Z6714 u70 70),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z796 16),Z4210,(R Z7631 u85 85),(R u16 Z796 16)⟩,⟨Z1513,(R Z5074 u14 14),Z1513,Z1513⟩,⟨Z2488,(R Z5771 u100 100),Z2488,Z2488⟩,⟨Z3302,Z6843,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R (R (R Z7031 u52 52) u70 70) u116 116),(R u1 Z45 1)⟩,⟨Z1063,Z4468,Z1063,Z1063⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5174 u14 14) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2805 u120 120),Z6158,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),Z3775,Z7235,(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨Z1210,Z4622,Z1210,Z1210⟩,⟨(R u101 Z1995 101),(R Z5404 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2973 121),(R (R Z6479 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z642 u14 14),(R Z4084 u100 100),Z7507,(R Z642 u14 14)⟩,⟨(R u91 Z1393 91),Z4955,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),Z5587,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3219,Z6743,Z3219,Z3219⟩⟩,⟨⟨Z894,Z4270,(R (R Z7682 u52 52) u116 116),Z894⟩,⟨Z1538,(R (R Z5092 u14 14) u100 100),Z1538,Z1538⟩,⟨(R Z2564 u52 52),(R Z5843 u120 120),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3331,(R (R Z6880 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,(R (R Z7064 u52 52) u116 116),(R u65 Z116 65)⟩,⟨Z1106,Z4520,Z1106,Z1106⟩,⟨Z1786,Z5197,Z1786,Z1786⟩,⟨Z2843,(R (R Z6219 u52 52) u116 116),Z2843,Z2843⟩⟩,⟨⟨(R Z480 u14 14),Z3824,Z7284,(R Z480 u14 14)⟩,⟨Z1238,Z4666,Z1238,Z1238⟩,⟨Z2117,Z5441,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6556 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z4128 u14 14),(R (R Z7562 u52 52) u116 116),(R (R Z718 u70 70) u80 80)⟩,⟨(R u91 Z1425 91),(R Z5002 u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 (R (R Z2354 u14 14) u38 38) 46),(R Z5708 u100 100),(R u46 (R (R Z2354 u14 14) u38 38) 46),(R u46 (R (R Z2354 u14 14) u38 38) 46)⟩,⟨Z3260,Z6769,Z3260,Z3260⟩⟩,⟨⟨Z921,Z4320,(R (R Z7759 u52 52) u116 116),Z921⟩,⟨(R u27 Z1558 27),(R Z5108 u14 14),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z5973,Z2594,Z2594⟩,⟨Z3382,(R (R Z6919 u70 70) u85 85),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R (R (R (R Z6967 u52 52) u70 70) u85 85) u116 116),(R u1 Z17 1)⟩,⟨(R u91 Z973 91),Z4390,(R (R Z7844 u52 52) u116 116),(R u91 Z973 91)⟩,⟨Z1606,(R Z5136 u14 14),Z1606,Z1606⟩,⟨(R u37 Z2719 37),(R Z6038 u70 70),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u72 Z184 72),Z3652,Z7136,(R u72 Z184 72)⟩,⟨Z1148,(R Z4562 u100 100),Z1148,Z1148⟩,⟨(R u101 Z1890 101),Z5316,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2917 57),Z6353,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z512,Z3864,Z7340,Z512⟩,⟨Z1332,(R Z4720 u120 120),Z1332,Z1332⟩,⟨(R u108 Z2197 108),(R Z5495 u120 120),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3137 121),Z6687,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z766,(R (R Z4176 u14 14) u120 120),(R Z7600 u85 85),Z766⟩,⟨(R Z1495 u85 85),(R Z5061 u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2432,Z5741,Z2432,Z2432⟩,⟨Z3281,(R Z6816 u85 85),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R (R (R Z6997 u52 52) u70 70) u116 116),(R u65 Z33 65)⟩,⟨Z1018,Z4443,Z1018,Z1018⟩,⟨(R Z1653 u80 80),(R (R Z5154 u14 14) u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2776 u38 38),(R Z6090 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3724,Z7212,(R Z323 u8 8)⟩,⟨Z1194,Z4590,Z1194,Z1194⟩,⟨(R u101 Z1937 101),Z5370,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2945 121),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z589 u44 44),Z3891,(R (R Z7394 u52 52) u116 116),(R Z589 u44 44)⟩,⟨(R u91 Z1380 91),(R Z4919 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),(R Z5545 u100 100),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3180,(R Z6719 u70 70),Z3180,Z3180⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4218,Z7643,(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R Z1524 u14 14),(R Z5079 u14 14),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u121 Z2516 121),(R (R Z5779 u100 100) u120 120),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3311 u120 120),Z6847,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,(R Z7035 u70 70),(R u65 Z69 65)⟩,⟨Z1068,(R Z4476 u100 100),Z1068,Z1068⟩,⟨Z1726,(R (R Z5179 u14 14) u120 120),Z1726,Z1726⟩,⟨Z2811,Z6169,Z2811,Z2811⟩⟩,⟨⟨(R u1 Z417 1),Z3786,Z7248,(R u1 Z417 1)⟩,⟨Z1219,Z4638,Z1219,Z1219⟩,⟨(R u101 Z1999 101),Z5415,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2977 121),Z6513,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z648,Z4098,Z7519,Z648⟩,⟨(R u27 Z1397 27),(R Z4962 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2316 101),Z5606,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3234,Z6748,Z3234,Z3234⟩⟩,⟨⟨Z901,Z4286,(R (R Z7693 u52 52) u116 116),Z901⟩,⟨Z1542,(R Z5096 u14 14),Z1542,Z1542⟩,⟨Z2574,Z5850,Z2574,Z2574⟩,⟨Z3341,(R (R (R Z6897 u52 52) u70 70) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7091 u52 52) u116 116),(R u65 Z126 65)⟩,⟨Z1110,Z4528,Z1110,Z1110⟩,⟨Z1791,(R Z5212 u100 100),Z1791,Z1791⟩,⟨(R Z2853 u120 120),Z6225,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z485 u14 14),Z3829,(R (R Z7288 u52 52) u116 116),(R Z485 u14 14)⟩,⟨(R Z1249 u120 120),(R Z4678 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u46 Z2136 46),Z5457,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6581,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R Z4140 u14 14),(R Z7569 u85 85),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨(R u91 Z1429 91),Z5011,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,(R Z5712 u100 100),Z2389,Z2389⟩,⟨Z3265,Z6777,Z3265,Z3265⟩⟩,⟨⟨Z929,(R Z4330 u100 100),(R (R Z7763 u52 52) u116 116),Z929⟩,⟨(R u27 Z1565 27),(R Z5112 u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2618 u52 52),Z5995,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3388,(R (R (R Z6928 u52 52) u70 70) u116 116),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R Z6971 u70 70),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z4414,Z7848,(R u91 Z982 91)⟩,⟨Z1621,(R Z5140 u14 14),Z1621,Z1621⟩,⟨(R u101 Z2734 101),(R (R Z6052 u70 70) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3663,(R (R Z7163 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1152,(R Z4570 u100 100),Z1152,Z1152⟩,⟨(R u101 Z1894 101),(R Z5323 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2931 121),(R (R Z6386 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),Z3874,Z7360,(R u27 Z531 27)⟩,⟨Z1350,Z4728,Z1350,Z1350⟩,⟨(R u108 Z2205 108),(R Z5505 u120 120),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3144 121),(R (R Z6691 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4180 u14 14),(R Z7604 u85 85),(R Z772 u80 80)⟩,⟨Z1500,(R Z5065 u14 14),Z1500,Z1500⟩,⟨(R u46 Z2438 46),(R Z5748 u120 120),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3287,Z6824,Z3287,Z3287⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R (R (R Z7005 u52 52) u70 70) u116 116),(R u1 Z37 1)⟩,⟨Z1036,Z4450,Z1036,Z1036⟩,⟨(R Z1657 u80 80),(R Z5159 u14 14),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2788,(R Z6098 u70 70),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z332 72),Z3747,(R (R (R Z7223 u52 52) u85 85) u116 116),(R u72 Z332 72)⟩,⟨(R Z1198 u85 85),(R Z4606 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1971 37),(R (R Z5378 u100 100) u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2949 57),(R Z6438 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z605,Z4062,(R Z7489 u85 85),Z605⟩,⟨(R u91 Z1384 91),Z4924,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z5549 u100 100),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3199,(R (R (R Z6727 u52 52) u70 70) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z849 1),Z4242,Z7650,(R u1 Z849 1)⟩,⟨Z1529,(R (R Z5084 u14 14) u120 120),Z1529,Z1529⟩,⟨Z2537,(R (R Z5785 u100 100) u120 120),Z2537,Z2537⟩,⟨(R Z3315 u120 120),Z6854,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z7041,Z88⟩,⟨Z1098,(R Z4500 u120 120),Z1098,Z1098⟩,⟨(R Z1737 u38 38),(R (R Z5187 u14 14) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2821,Z6188,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z437 65),Z3810,Z7255,(R u65 Z437 65)⟩,⟨(R Z1226 u8 8),Z4646,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u57 Z2067 57),Z5420,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2981 121),Z6525,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z660,Z4110,(R (R Z7535 u52 52) u116 116),Z660⟩,⟨(R u27 Z1401 27),Z4972,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2325 u110 110),(R Z5634 u120 120),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3245,Z6755,Z3245,Z3245⟩⟩,⟨⟨Z907,(R Z4300 u120 120),(R (R Z7727 u52 52) u116 116),Z907⟩,⟨Z1546,(R Z5100 u14 14),Z1546,Z1546⟩,⟨Z2586,(R Z5864 u120 120),Z2586,Z2586⟩,⟨Z3355,(R Z6905 u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R Z7097 u85 85),Z141⟩,⟨Z1114,(R Z4538 u120 120),Z1114,Z1114⟩,⟨Z1817,Z5224,Z1817,Z1817⟩,⟨(R Z2857 u120 120),(R Z6241 u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z496,Z3835,Z7308,Z496⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4688,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2157 108),Z5462,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u108 Z3090 108),(R (R Z6588 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z727 16),(R Z4148 u14 14),(R Z7576 u85 85),(R u16 Z727 16)⟩,⟨Z1450,(R Z5038 u120 120),Z1450,Z1450⟩,⟨Z2404,(R Z5716 u100 100),Z2404,Z2404⟩,⟨Z3269,Z6801,Z3269,Z3269⟩⟩,⟨⟨Z933,(R Z4354 u120 120),Z7767,Z933⟩,⟨(R u27 Z1572 27),(R Z5116 u14 14),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2641 u116 116),(R (R Z6013 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3410,(R Z6947 u70 70),Z3410,Z3410⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R Z6956 u70 70),(R u1 Z6 1)⟩,⟨(R u27 Z941 27),Z4364,Z7790,(R u27 Z941 27)⟩,⟨(R u91 Z1590 91),(R Z5127 u14 14),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,Z6022,Z2700,Z2700⟩⟩,⟨⟨(R Z164 u8 8),Z3637,Z7113,(R Z164 u8 8)⟩,⟨Z1134,Z4548,Z1134,Z1134⟩,⟨(R u37 Z1880 37),(R Z5264 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2874,(R (R Z6277 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨Z502,Z3854,(R Z7327 u85 85),Z502⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4704,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2181,(R Z5472 u100 100),Z2181,Z2181⟩,⟨(R u57 Z3106 57),(R (R Z6674 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4158 u14 14),(R Z7586 u85 85),(R u16 Z733 16)⟩,⟨Z1469,(R Z5052 u120 120),Z1469,Z1469⟩,⟨Z2418,Z5732,Z2418,Z2418⟩,⟨Z3274,(R Z6806 u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,(R Z6979 u70 70),(R u65 Z26 65)⟩,⟨Z1001,Z4428,Z1001,Z1001⟩,⟨Z1628,(R Z5145 u14 14),Z1628,Z1628⟩,⟨Z2755,(R Z6082 u70 70),Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3708,Z7178,(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1164,(R Z4580 u100 100),Z1164,Z1164⟩,⟨(R u101 Z1899 101),Z5333,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2938 121),Z6398,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z550 91),Z3881,Z7369,(R u91 Z550 91)⟩,⟨Z1356,(R Z4906 u14 14),Z1356,Z1356⟩,⟨(R u108 Z2253 108),Z5514,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u46 Z3161 46),(R (R Z6699 u52 52) u116 116),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R u16 Z783 16),Z4194,(R (R (R Z7627 u52 52) u85 85) u116 116),(R u16 Z783 16)⟩,⟨Z1507,(R Z5071 u14 14),Z1507,Z1507⟩,⟨(R u108 Z2467 108),(R Z5760 u100 100),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3296,(R (R Z6835 u52 52) u116 116),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7028 u70 70),(R u1 Z42 1)⟩,⟨(R Z1041 u116 116),Z4462,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5165 u14 14),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2802 u120 120),(R (R Z6154 u52 52) u116 116),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3756,Z7229,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1205,Z4616,Z1205,Z1205⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5400,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z2954 57),Z6473,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,Z4078,(R Z7498 u85 85),Z618⟩,⟨(R u91 Z1390 91),Z4945,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z5571,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R Z3209 u110 110),Z6734,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z883,Z4260,(R (R Z7678 u52 52) u116 116),Z883⟩,⟨Z1535,(R Z5089 u14 14),Z1535,Z1535⟩,⟨Z2558,(R Z5812 u120 120),Z2558,Z2558⟩,⟨Z3322,Z6877,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,Z7051,(R u1 Z99 1)⟩,⟨Z1103,(R Z4514 u100 100),Z1103,Z1103⟩,⟨Z1763,(R Z5192 u14 14),Z1763,Z1763⟩,⟨Z2830,Z6216,Z2830,Z2830⟩⟩,⟨⟨Z459,Z3818,Z7263,Z459⟩,⟨Z1232,(R Z4660 u120 120),Z1232,Z1232⟩,⟨(R u121 Z2102 121),Z5431,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6553 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z669,Z4120,Z7559,Z669⟩,⟨(R u91 Z1422 91),Z4984,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z5671 u100 100),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3257,Z6763,Z3257,Z3257⟩⟩,⟨⟨Z916,Z4310,Z7738,Z916⟩,⟨Z1551,(R (R Z5105 u14 14) u100 100),Z1551,Z1551⟩,⟨(R Z2591 u116 116),(R (R Z5938 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3376,(R Z6914 u70 70),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3439,(R (R Z6961 u70 70) u85 85),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),Z4380,Z7794,(R u91 Z967 91)⟩,⟨(R u91 Z1597 91),(R Z5132 u14 14),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2712 37),Z6028,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z173 72),Z3644,Z7128,(R u72 Z173 72)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z4556 u100 100),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1885 37),(R Z5294 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2885 u40 40) u52 52),Z6286,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨Z509,Z3861,Z7334,Z509⟩,⟨Z1329,(R Z4714 u120 120),Z1329,Z1329⟩,⟨(R Z2193 u44 44),Z5491,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3118 57),Z6680,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z763,(R Z4170 u14 14),(R Z7594 u85 85),Z763⟩,⟨Z1477,(R Z5057 u14 14),Z1477,Z1477⟩,⟨Z2429,Z5737,Z2429,Z2429⟩,⟨Z3278,(R Z6813 u85 85),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3509,(R (R (R Z6988 u52 52) u70 70) u116 116),(R u65 Z30 65)⟩,⟨(R Z1013 u52 52),Z4436,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1645,(R (R Z5150 u14 14) u100 100),Z1645,Z1645⟩,⟨Z2768,(R (R (R Z6087 u52 52) u70 70) u116 116),Z2768,Z2768⟩⟩,⟨⟨Z300,Z3719,Z7203,Z300⟩,⟨Z1173,(R Z4586 u100 100),Z1173,Z1173⟩,⟨(R u101 Z1904 101),Z5366,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2942 121),(R Z6413 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z570 16),Z3885,Z7391,(R u16 Z570 16)⟩,⟨(R u27 Z1377 27),(R Z4914 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2261 108),Z5533,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u46 Z3174 46),(R Z6715 u70 70),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4212,Z7633,(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1515,(R Z5076 u14 14),Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R Z5772 u100 100),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,(R (R Z6844 u52 52) u116 116),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R (R (R Z7032 u52 52) u70 70) u116 116),(R u65 Z63 65)⟩,⟨Z1065,Z4470,Z1065,Z1065⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5175 u14 14),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,Z6162,Z2806,Z2806⟩⟩,⟨⟨Z406,Z3776,Z7236,Z406⟩,⟨Z1212,Z4626,Z1212,Z1212⟩,⟨(R u101 Z1996 101),(R Z5412 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2974 121),(R (R Z6480 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z643 u14 14),Z4086,(R (R Z7508 u52 52) u116 116),(R Z643 u14 14)⟩,⟨Z1394,(R Z4956 u100 100),Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z5596,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3231,(R (R Z6744 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z895,Z4272,(R (R Z7683 u52 52) u116 116),Z895⟩,⟨Z1539,(R Z5093 u14 14),Z1539,Z1539⟩,⟨(R Z2565 u52 52),(R Z5847 u120 120),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3333,Z6881,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3602,(R Z7082 u85 85),(R u65 Z117 65)⟩,⟨Z1107,Z4522,Z1107,Z1107⟩,⟨Z1787,(R Z5198 u100 100),Z1787,Z1787⟩,⟨Z2847,(R (R Z6220 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R Z481 u14 14),Z3825,Z7285,(R Z481 u14 14)⟩,⟨(R u72 Z1239 72),Z4668,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u46 Z2122 46),Z5443,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6558,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z4130 u14 14),(R (R Z7563 u52 52) u116 116),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨(R u91 Z1426 91),Z5005,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),(R Z5709 u100 100),(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,⟨Z3262,Z6774,Z3262,Z3262⟩⟩,⟨⟨Z922,Z4324,Z7760,Z922⟩,⟨(R u27 Z1559 27),(R Z5109 u14 14),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2606,Z5981,Z2606,Z2606⟩,⟨Z3384,(R Z6920 u70 70),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,(R (R Z6968 u70 70) u85 85),(R u1 Z18 1)⟩,⟨(R u91 Z977 91),(R Z4406 u120 120),(R (R Z7845 u52 52) u116 116),(R u91 Z977 91)⟩,⟨(R u16 Z1614 16),(R Z5137 u14 14),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u37 Z2720 37),(R Z6046 u70 70),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R Z191 u100 100),Z3653,(R (R Z7141 u52 52) u116 116),(R Z191 u100 100)⟩,⟨Z1149,(R Z4564 u100 100),Z1149,Z1149⟩,⟨(R u101 Z1891 101),(R Z5317 u100 100),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2923 57),Z6365,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z515 27),Z3866,Z7341,(R u27 Z515 27)⟩,⟨Z1344,Z4722,Z1344,Z1344⟩,⟨(R u108 Z2198 108),Z5498,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3138 121),Z6688,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z768,(R Z4177 u14 14),(R (R (R Z7601 u52 52) u85 85) u116 116),Z768⟩,⟨Z1496,(R Z5062 u14 14),Z1496,Z1496⟩,⟨Z2433,Z5742,Z2433,Z2433⟩,⟨Z3282,(R Z6817 u85 85),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z6998 u70 70),(R u65 Z34 65)⟩,⟨Z1026,Z4444,Z1026,Z1026⟩,⟨Z1654,(R (R Z5155 u14 14) u100 100),Z1654,Z1654⟩,⟨(R Z2777 u38 38),(R Z6091 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3742,(R Z7215 u85 85),(R Z324 u8 8)⟩,⟨(R Z1195 u85 85),Z4594,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1958,Z5371,Z1958,Z1958⟩,⟨Z2946,(R (R (R Z6434 u52 52) u85 85) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z593,(R Z4052 u14 14),Z7395,Z593⟩,⟨(R u91 Z1381 91),(R Z4920 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5546 u100 100),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3188,(R Z6721 u70 70),Z3188,Z3188⟩⟩,⟨⟨Z830,Z4226,Z7647,Z830⟩,⟨(R Z1525 u14 14),(R Z5080 u14 14),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u121 Z2519 121),(R Z5782 u100 100),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3312 u120 120),Z6851,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R Z7036 u70 70),(R u65 Z70 65)⟩,⟨Z1095,Z4480,Z1095,Z1095⟩,⟨Z1727,(R Z5180 u14 14),Z1727,Z1727⟩,⟨Z2813,Z6177,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z424 1),Z3787,Z7252,(R u1 Z424 1)⟩,⟨(R Z1222 u8 8),Z4640,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2000 101),Z5416,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2978 121),(R (R Z6517 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z654,Z4102,(R (R Z7527 u52 52) u116 116),Z654⟩,⟨(R u27 Z1398 27),Z4964,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2317 101),(R (R Z5613 u100 100) u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3236,Z6750,Z3236,Z3236⟩⟩,⟨⟨Z904,Z4292,Z7694,Z904⟩,⟨Z1543,(R Z5097 u14 14),Z1543,Z1543⟩,⟨Z2577,Z5851,Z2577,Z2577⟩,⟨Z3351,(R Z6901 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7093,(R u65 Z127 65)⟩,⟨Z1111,Z4530,Z1111,Z1111⟩,⟨(R Z1812 u100 100),Z5215,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2854 u120 120),Z6226,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z486,Z3830,(R (R Z7289 u52 52) u116 116),Z486⟩,⟨Z1254,(R Z4680 u120 120),Z1254,Z1254⟩,⟨(R Z2141 u44 44),Z5458,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z3074 u52 52),(R (R Z6585 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z724,(R Z4142 u14 14),(R Z7573 u85 85),Z724⟩,⟨(R u91 Z1430 91),(R Z5014 u100 100),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2392,(R (R Z5713 u100 100) u120 120),Z2392,Z2392⟩,⟨Z3266,(R Z6793 u85 85),Z3266,Z3266⟩⟩,⟨⟨Z930,(R Z4332 u100 100),(R (R Z7764 u52 52) u116 116),Z930⟩,⟨(R u27 Z1566 27),(R Z5113 u14 14),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2632,Z6009,Z2632,Z2632⟩,⟨Z3390,(R Z6929 u70 70),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R Z6972 u70 70),(R u65 Z22 65)⟩,⟨Z985,Z4416,(R (R Z7849 u52 52) u116 116),Z985⟩,⟨(R u16 Z1622 16),(R Z5141 u14 14),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u101 Z2738 101),(R Z6058 u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3665,Z7166,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1154,(R Z4572 u100 100),Z1154,Z1154⟩,⟨(R u101 Z1895 101),Z5324,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2932 121),(R (R Z6387 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z534,Z3875,Z7361,Z534⟩,⟨Z1352,Z4730,Z1352,Z1352⟩,⟨Z2207,Z5506,Z2207,Z2207⟩,⟨(R u121 Z3149 121),(R (R Z6693 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4182 u14 14),(R (R (R Z7623 u52 52) u85 85) u116 116),(R Z773 u80 80)⟩,⟨Z1501,(R Z5066 u14 14),Z1501,Z1501⟩,⟨(R u46 (R u16 Z2439 16) 46),(R Z5749 u120 120),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨Z3290,(R (R Z6825 u52 52) u116 116),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3539,(R Z7006 u70 70),(R u1 Z38 1)⟩,⟨(R Z1037 u116 116),(R Z4454 u120 120),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1658 u80 80),(R (R Z5161 u14 14) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2796,Z6102,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z334 72),Z3749,(R Z7224 u85 85),(R u72 Z334 72)⟩,⟨(R Z1200 u85 85),(R Z4608 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1972 37),(R Z5381 u100 100),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2950 57),(R Z6445 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4063,(R Z7491 u85 85),(R u108 Z606 108)⟩,⟨(R u91 Z1385 91),(R Z4927 u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5550 u100 100),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3202,(R Z6728 u70 70),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z859 65),Z4246,Z7655,(R u65 Z859 65)⟩,⟨Z1530,(R Z5085 u14 14),Z1530,Z1530⟩,⟨Z2541,(R Z5786 u100 100),Z2541,Z2541⟩,⟨(R Z3316 u120 120),Z6855,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3577,Z7044,(R u1 Z89 1)⟩,⟨Z1099,Z4504,Z1099,Z1099⟩,⟨(R Z1759 u100 100),(R (R Z5188 u14 14) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2824,Z6197,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z441 65),Z3811,Z7256,(R u65 Z441 65)⟩,⟨(R Z1227 u8 8),Z4648,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u57 Z2074 57),(R Z5421 u100 100),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2982 121),Z6526,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z663,Z4112,Z7536,Z663⟩,⟨(R u27 Z1402 27),(R Z4975 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2330 46),(R Z5648 u120 120),(R u46 Z2330 46),(R u46 Z2330 46)⟩,⟨Z3246,Z6759,Z3246,Z3246⟩⟩,⟨⟨Z908,Z4302,(R (R Z7728 u52 52) u116 116),Z908⟩,⟨Z1547,(R Z5101 u14 14),Z1547,Z1547⟩,⟨Z2587,(R Z5869 u120 120),Z2587,Z2587⟩,⟨Z3359,(R Z6906 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z151,Z3620,(R Z7098 u85 85),Z151⟩,⟨Z1115,(R Z4540 u120 120),Z1115,Z1115⟩,⟨Z1822,(R Z5231 u120 120),Z1822,Z1822⟩,⟨Z2858,Z6245,Z2858,Z2858⟩⟩,⟨⟨Z497,Z3837,(R (R Z7316 u52 52) u116 116),Z497⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4692,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2158 108),Z5463,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u108 Z3094 108),Z6590,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z728 16),(R (R Z4150 u14 14) u100 100),(R Z7578 u85 85),(R u16 Z728 16)⟩,⟨Z1455,Z5039,Z1455,Z1455⟩,⟨Z2406,(R Z5721 u120 120),Z2406,Z2406⟩,⟨Z3270,(R (R Z6802 u52 52) u116 116),Z3270,Z3270⟩⟩,⟨⟨Z934,(R Z4356 u120 120),Z7768,Z934⟩,⟨(R u91 Z1580 91),(R Z5120 u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2642 u116 116),(R (R Z6014 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3412,(R Z6948 u70 70),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R Z6957 u70 70),(R u1 Z8 1)⟩,⟨(R u27 Z945 27),Z4368,(R (R Z7791 u52 52) u116 116),(R u27 Z945 27)⟩,⟨(R u91 Z1591 91),(R (R Z5128 u14 14) u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),Z6025,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z166 u8 8),Z3639,(R (R Z7114 u52 52) u116 116),(R Z166 u8 8)⟩,⟨Z1136,Z4550,Z1136,Z1136⟩,⟨(R u37 Z1881 37),(R Z5270 u100 100),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z6278 u52 52) u116 116),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z506,Z3858,(R Z7329 u85 85),Z506⟩,⟨Z1307,Z4708,Z1307,Z1307⟩,⟨Z2185,(R Z5477 u120 120),Z2185,Z2185⟩,⟨(R u57 Z3110 57),(R (R Z6675 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z734 16),(R Z4162 u14 14),(R Z7588 u85 85),(R u16 Z734 16)⟩,⟨Z1470,(R Z5053 u120 120),Z1470,Z1470⟩,⟨Z2420,(R Z5734 u120 120),Z2420,Z2420⟩,⟨Z3275,(R Z6807 u85 85),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,(R Z6980 u70 70),(R u65 Z27 65)⟩,⟨Z1003,(R Z4430 u100 100),Z1003,Z1003⟩,⟨Z1634,(R Z5146 u14 14),Z1634,Z1634⟩,⟨Z2758,(R Z6084 u70 70),Z2758,Z2758⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3713,Z7183,(R (R Z270 u8 8) u38 38)⟩,⟨Z1167,(R Z4582 u100 100),Z1167,Z1167⟩,⟨(R u101 Z1901 101),(R Z5336 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2939 121),Z6399,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R (R Z7388 u52 52) u116 116),(R u91 Z554 91)⟩,⟨Z1357,(R Z4908 u14 14),Z1357,Z1357⟩,⟨(R u108 Z2255 108),(R Z5517 u120 120),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u46 Z3166 46),(R (R Z6700 u52 52) u116 116),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u16 Z784 16),Z4198,(R (R (R Z7628 u52 52) u85 85) u116 116),(R u16 Z784 16)⟩,⟨Z1509,(R Z5072 u14 14),Z1509,Z1509⟩,⟨(R u104 Z2469 104),(R Z5767 u100 100),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3297,Z6837,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R Z7029 u70 70),(R u1 Z43 1)⟩,⟨Z1044,Z4464,Z1044,Z1044⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5171 u14 14),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2803 u120 120),(R (R Z6155 u52 52) u116 116),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z3757,Z7233,(R u104 (R u72 Z389 72) 104)⟩,⟨Z1206,Z4618,Z1206,Z1206⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5401,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2955 57),(R (R Z6477 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z639 u14 14),Z4080,Z7501,(R Z639 u14 14)⟩,⟨(R u91 Z1391 91),(R Z4948 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z5572,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R Z3210 u110 110),(R Z6735 u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z885,Z4262,Z7679,Z885⟩,⟨Z1536,(R Z5090 u14 14),Z1536,Z1536⟩,⟨Z2560,(R Z5839 u120 120),Z2560,Z2560⟩,⟨Z3326,(R (R Z6878 u52 52) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3593,Z7052,(R u1 Z101 1)⟩,⟨Z1104,(R Z4516 u100 100),Z1104,Z1104⟩,⟨Z1765,Z5193,Z1765,Z1765⟩,⟨Z2831,(R (R Z6217 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨Z469,Z3820,Z7264,Z469⟩,⟨(R u72 Z1233 72),Z4662,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u121 Z2106 121),Z5432,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6554 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z670,(R Z4122 u14 14),Z7560,Z670⟩,⟨(R u91 Z1423 91),(R Z4987 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R (R Z2351 u14 14) u38 38) 46),Z5687,(R u46 (R (R Z2351 u14 14) u38 38) 46),(R u46 (R (R Z2351 u14 14) u38 38) 46)⟩,⟨Z3258,(R Z6766 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z918,Z4312,Z7739,Z918⟩,⟨Z1553,(R Z5106 u14 14),Z1553,Z1553⟩,⟨Z2592,(R Z5954 u70 70),Z2592,Z2592⟩,⟨Z3378,(R Z6916 u70 70),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R (R Z6962 u70 70) u85 85),(R u1 Z15 1)⟩,⟨(R u91 Z970 91),(R Z4384 u100 100),Z7795,(R u91 Z970 91)⟩,⟨(R u91 Z1598 91),(R (R Z5134 u14 14) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2714 37),(R Z6030 u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z175,Z3645,(R (R Z7133 u52 52) u116 116),Z175⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4558 u100 100),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5295,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2915 57),Z6288,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z510,Z3862,Z7338,Z510⟩,⟨Z1330,(R Z4716 u120 120),Z1330,Z1330⟩,⟨(R Z2194 u44 44),Z5492,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3132 121),Z6685,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z764,(R Z4172 u14 14),(R Z7595 u85 85),Z764⟩,⟨Z1483,(R Z5058 u14 14),Z1483,Z1483⟩,⟨Z2430,(R Z5739 u120 120),Z2430,Z2430⟩,⟨Z3279,(R (R (R Z6814 u52 52) u85 85) u116 116),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R Z6989 u70 70),(R u65 Z31 65)⟩,⟨(R Z1014 u52 52),Z4438,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1647,(R (R Z5151 u14 14) u100 100),Z1647,Z1647⟩,⟨Z2771,(R (R (R Z6088 u52 52) u70 70) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R Z321 u8 8),Z3721,Z7205,(R Z321 u8 8)⟩,⟨Z1184,(R Z4587 u100 100),Z1184,Z1184⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5367,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u121 Z2943 121),(R Z6415 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z576 16),Z3886,(R (R Z7392 u52 52) u116 116),(R u16 Z576 16)⟩,⟨(R u91 Z1378 91),(R (R Z4917 u14 14) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2262 108),Z5535,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u46 Z3175 46),(R Z6717 u70 70),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4214 u100 100),(R (R Z7639 u52 52) u116 116),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1518,(R Z5077 u14 14),Z1518,Z1518⟩,⟨(R u57 Z2493 57),(R Z5773 u100 100),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3306,Z6845,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R (R (R Z7033 u52 52) u70 70) u116 116),(R u65 Z64 65)⟩,⟨Z1066,Z4472,Z1066,Z1066⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5176 u14 14),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2808,Z6166,Z2808,Z2808⟩⟩,⟨⟨(R u1 Z408 1),Z3780,(R (R Z7244 u52 52) u116 116),(R u1 Z408 1)⟩,⟨Z1214,(R Z4634 u120 120),Z1214,Z1214⟩,⟨(R u101 Z1997 101),(R Z5413 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2975 121),Z6485,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z645,Z4090,Z7509,Z645⟩,⟨(R u27 Z1395 27),Z4959,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2294 37),(R Z5598 u100 100),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3232,Z6746,Z3232,Z3232⟩⟩,⟨⟨Z896,(R Z4276 u100 100),(R (R Z7684 u52 52) u116 116),Z896⟩,⟨Z1540,(R Z5094 u14 14),Z1540,Z1540⟩,⟨(R Z2567 u52 52),(R Z5848 u120 120),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3337,Z6882,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3603,Z7085,(R u65 Z118 65)⟩,⟨Z1108,Z4524,Z1108,Z1108⟩,⟨Z1788,Z5201,Z1788,Z1788⟩,⟨Z2850,Z6221,Z2850,Z2850⟩⟩,⟨⟨(R Z482 u14 14),Z3826,Z7286,(R Z482 u14 14)⟩,⟨(R u72 Z1241 72),Z4670,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u46 Z2134 46),Z5452,(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6562,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z4132 u14 14),(R Z7567 u85 85),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨(R u91 Z1427 91),(R Z5008 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R Z5710 u100 100),Z2382,Z2382⟩,⟨Z3263,(R (R Z6775 u52 52) u116 116),Z3263,Z3263⟩⟩,⟨⟨Z924,Z4326,Z7761,Z924⟩,⟨(R u27 Z1560 27),(R Z5110 u14 14),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2613,Z5989,Z2613,Z2613⟩,⟨Z3385,(R Z6922 u70 70),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,(R (R Z6969 u70 70) u85 85),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),(R Z4408 u120 120),Z7846,(R u91 Z979 91)⟩,⟨(R u16 Z1616 16),(R (R Z5138 u14 14) u100 100),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u101 Z2729 101),(R Z6048 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z194,Z3656,Z7142,Z194⟩,⟨Z1150,(R Z4566 u100 100),Z1150,Z1150⟩,⟨(R u101 Z1892 101),Z5320,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2929 57),Z6381,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),Z3868,(R (R Z7358 u52 52) u116 116),(R u27 Z518 27)⟩,⟨Z1345,Z4724,Z1345,Z1345⟩,⟨(R u108 Z2201 108),(R Z5503 u120 120),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3142 121),(R (R Z6689 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z770,(R Z4178 u14 14),(R Z7602 u85 85),Z770⟩,⟨(R Z1498 u85 85),(R (R Z5063 u14 14) u100 100),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2434,(R Z5743 u120 120),Z2434,Z2434⟩,⟨Z3283,Z6819,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R Z6999 u70 70),Z35⟩,⟨Z1027,Z4446,Z1027,Z1027⟩,⟨(R Z1655 u80 80),(R (R Z5156 u14 14) u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2778 u38 38),(R Z6092 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z326,Z3743,(R Z7217 u85 85),Z326⟩,⟨(R Z1196 u85 85),Z4596,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1969 37),Z5372,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2947 57),(R (R (R Z6435 u52 52) u85 85) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4054,Z7396,(R u108 Z595 108)⟩,⟨(R u91 Z1382 91),Z4921,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z5547 u100 100) u120 120),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3193,(R Z6722 u70 70),Z3193,Z3193⟩⟩,⟨⟨(R u1 Z836 1),Z4234,(R (R Z7648 u52 52) u116 116),(R u1 Z836 1)⟩,⟨(R Z1526 u14 14),(R Z5081 u14 14),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u121 Z2525 121),(R (R Z5783 u100 100) u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3313,(R (R Z6852 u52 52) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,Z7039,(R u65 Z71 65)⟩,⟨Z1096,Z4482,Z1096,Z1096⟩,⟨(R Z1734 u38 38),(R Z5181 u14 14),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2815,(R Z6181 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z429,Z3789,(R (R Z7253 u52 52) u116 116),Z429⟩,⟨(R Z1224 u8 8),Z4642,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u104 (R u72 Z2052 72) 104),Z5417,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨(R u121 Z2979 121),(R (R Z6518 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z656,(R Z4106 u120 120),Z7528,Z656⟩,⟨(R u27 Z1399 27),Z4966,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2320 101),(R Z5616 u100 100),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3239,(R Z6751 u85 85),Z3239,Z3239⟩⟩,⟨⟨Z905,Z4296,(R (R Z7701 u52 52) u116 116),Z905⟩,⟨Z1544,(R (R Z5098 u14 14) u120 120),Z1544,Z1544⟩,⟨Z2584,Z5852,Z2584,Z2584⟩,⟨Z3352,(R Z6903 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,Z7094,(R u65 Z129 65)⟩,⟨Z1112,Z4532,Z1112,Z1112⟩,⟨(R Z1813 u100 100),Z5216,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2855 u120 120),Z6230,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z488,Z3832,Z7290,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4684,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),(R Z5460 u120 120),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z6586 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z725 16),(R Z4144 u14 14),(R (R (R Z7574 u52 52) u85 85) u116 116),(R u16 Z725 16)⟩,⟨Z1446,(R (R Z5017 u100 100) u120 120),Z1446,Z1446⟩,⟨Z2401,(R Z5714 u100 100),Z2401,Z2401⟩,⟨Z3267,Z6794,Z3267,Z3267⟩⟩,⟨⟨Z931,Z4342,(R (R Z7765 u52 52) u116 116),Z931⟩,⟨(R u27 Z1570 27),(R Z5114 u14 14),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2636,Z6010,Z2636,Z2636⟩,⟨Z3403,(R Z6931 u70 70),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,(R Z6973 u70 70),(R u65 Z23 65)⟩,⟨Z989,Z4420,(R (R Z7850 u52 52) u116 116),Z989⟩,⟨(R u16 Z1623 16),(R Z5142 u14 14),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u101 Z2740 101),(R Z6062 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3666,(R (R Z7167 u52 52) u116 116),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1158,(R (R Z4574 u100 100) u120 120),Z1158,Z1158⟩,⟨(R u101 Z1896 101),Z5325,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2933 121),(R (R Z6388 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3876,Z7365,(R u91 Z541 91)⟩,⟨Z1353,Z4732,Z1353,Z1353⟩,⟨Z2222,Z5507,Z2222,Z2222⟩,⟨(R u121 Z3150 121),(R (R Z6694 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4184 u14 14),(R Z7624 u85 85),(R Z774 u80 80)⟩,⟨Z1502,(R Z5067 u14 14),Z1502,Z1502⟩,⟨(R u16 Z2445 16),Z5750,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3291,Z6826,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R Z7007 u70 70),(R u1 Z39 1)⟩,⟨(R Z1038 u116 116),(R Z4456 u120 120),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1659,(R Z5162 u14 14),Z1659,Z1659⟩,⟨Z2797,Z6130,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z335 72),Z3750,(R Z7225 u85 85),(R u72 Z335 72)⟩,⟨Z1201,Z4610,Z1201,Z1201⟩,⟨(R u37 Z1973 37),Z5397,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2951 57),(R Z6447 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4064,(R Z7492 u85 85),(R u108 Z607 108)⟩,⟨(R u91 Z1387 91),(R Z4933 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5567,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R Z3205 u110 110),(R Z6729 u70 70),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z866 65),Z4248,(R (R Z7656 u52 52) u116 116),(R u65 Z866 65)⟩,⟨Z1531,(R Z5086 u14 14),Z1531,Z1531⟩,⟨Z2547,(R Z5787 u100 100),Z2547,Z2547⟩,⟨Z3317,(R (R Z6874 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,Z7048,(R u1 Z90 1)⟩,⟨Z1100,Z4506,Z1100,Z1100⟩,⟨(R Z1760 u100 100),(R (R Z5189 u14 14) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2827,Z6199,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z443 65),Z3813,Z7260,(R u65 Z443 65)⟩,⟨Z1228,Z4650,Z1228,Z1228⟩,⟨(R u121 Z2093 121),Z5424,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2998,Z6534,Z2998,Z2998⟩⟩,⟨⟨Z665,Z4114,Z7538,Z665⟩,⟨(R u27 Z1403 27),Z4976,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2332 46),(R Z5653 u100 100),(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨Z3251,(R (R Z6760 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z909,Z4304,(R (R Z7729 u52 52) u116 116),Z909⟩,⟨Z1548,(R Z5102 u14 14),Z1548,Z1548⟩,⟨(R Z2588 u116 116),(R Z5870 u120 120),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3372,(R Z6908 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z161,Z3632,(R (R (R Z7103 u52 52) u85 85) u116 116),Z161⟩,⟨Z1117,Z4542,Z1117,Z1117⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5240,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2861,Z6249,Z2861,Z2861⟩⟩,⟨⟨Z498,Z3839,(R Z7320 u85 85),Z498⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4696 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2159 108),(R Z5466 u100 100),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u108 Z3097 108),Z6599,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4152 u14 14) u100 100),(R Z7579 u85 85),(R u16 Z729 16)⟩,⟨Z1456,Z5040,Z1456,Z1456⟩,⟨Z2411,Z5722,Z2411,Z2411⟩,⟨Z3271,Z6803,Z3271,Z3271⟩⟩,⟨⟨Z935,Z4358,(R (R Z7787 u52 52) u116 116),Z935⟩,⟨(R u91 Z1584 91),(R (R Z5123 u14 14) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2644 u116 116),(R (R Z6015 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3415,(R Z6949 u70 70),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35801 ok35801)
