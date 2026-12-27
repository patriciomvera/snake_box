import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s17698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371846796239801221150) (lf 57349) (lf 57349)) (lf 93696104730989123072213014) (lf 1612353545167495206) (lf 3252619)) (node (node (lf 87420906365063) (lf 882803943993278496) (lf 87420906365063) (lf 87420906365063)) (lf 8523341855) (lf 2007157) (lf 1135014319085289502)) (node (node (lf 6241394717) (lf 74775381278728) (lf 6241394717) (lf 6241394717)) (lf 1958095) (lf 70927023841377) (lf 1117009268907638868)) (node (node (lf 8265006124671624741008) (lf 882793492458536992) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14698569883) (lf 3359035) (lf 8264979098121896673304))) (node (node (node (lf 873787397950718084) (lf 9297996781644673400884) (lf 873787397950718084) (lf 873787397950718084)) (lf 4362543129) (lf 16712081577) (lf 3441023)) (node (node (lf 3556974611) (lf 107764152664132) (lf 3556974611) (lf 3556974611)) (lf 12953526433) (lf 16980549845) (lf 1008913530592428078)) (node (node (lf 88521357615247) (lf 393228) (lf 88521357615247) (lf 88521357615247)) (lf 12544308438262509879364) (lf 3227913) (lf 1117018065000661092)) (node (node (lf 6912548903) (lf 13153894436) (lf 6912548903) (lf 6912548903)) (lf 123709890928797) (lf 3457353) (lf 7895918118056491204636))) (node (node (node (lf 9597689991) (lf 9371972920119112007752) (lf 9597689991) (lf 9597689991)) (lf 11585104751532957909018) (lf 68726792478821) (lf 138551552508028)) (node (node (lf 1253401) (lf 1048627) (lf 1253401) (lf 1253401)) (lf 7822338331541218279556) (lf 1693419988264583224) (lf 900827140340645946)) (node (node (lf 1318945) (lf 693632413309550606) (lf 1318945) (lf 1318945)) (lf 16711868629) (lf 3473689) (lf 864776900026302492)) (node (node (lf 12416524425) (lf 1048624) (lf 12416524425) (lf 12416524425)) (lf 1008926177661403294) (lf 3473751) (lf 8486313007608072929308))) (node (node (node (lf 7379454313395251101828) (lf 98416625664012) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1581213) (lf 140203907735727) (lf 878307490923020316)) (node (node (lf 85232590957989897477251082) (lf 693629114774667272) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12175328519692063621130) (lf 70926889607277) (lf 1135014321366990912)) (node (node (lf 123705863954577) (lf 1071934784022380558) (lf 123705863954577) (lf 123705863954577)) (lf 16711753881) (lf 3375401) (lf 8264843990133075312664)) (node (node (lf 1369129474381430824) (lf 14764834908) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 6913040483) (lf 3178861) (lf 8486466129995403804700)))) (node (node (node (node (lf 286727) (lf 1080969474959999016) (lf 286727) (lf 286727)) (lf 1515671) (lf 16175128805) (lf 3449251)) (node (node (lf 927837190414786694) (lf 16577200160) (lf 927837190414786694) (lf 927837190414786694)) (lf 17114341567) (lf 8121131061) (lf 900827139132686376)) (node (node (lf 10805813403) (lf 882790193923571724) (lf 10805813403) (lf 10805813403)) (lf 1513262256791076936) (lf 70927023611969) (lf 131955758227542)) (node (node (lf 1368227) (lf 87966299324448) (lf 1368227) (lf 1368227)) (lf 68725987057749) (lf 3522875) (lf 9297996766251510611992))) (node (node (node (lf 4630585349) (lf 9150611980239078457396) (lf 4630585349) (lf 4630585349)) (lf 8120639513) (lf 1117019166727536808) (lf 107213659177000)) (node (node (lf 5704687645) (lf 1466448) (lf 5704687645) (lf 5704687645)) (lf 680003) (lf 16443416757) (lf 1135014320159031342)) (node (node (lf 10805829783) (lf 990899676335603724) (lf 10805829783) (lf 10805829783)) (lf 14832804037) (lf 3244301) (lf 1117019164512288870)) (node (node (lf 15503515811) (lf 884772) (lf 15503515811) (lf 15503515811)) (lf 9298167940976811344076) (lf 3178833) (lf 9150296715071022415900))) (node (node (node (lf 11208351879) (lf 1117024664016584800) (lf 11208351879) (lf 11208351879)) (lf 16845856923) (lf 1639378441399517284) (lf 878304192119652376)) (node (node (lf 10330428900450345598984) (lf 120958292295760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 44535120437257) (lf 8523849851) (lf 131954483085370)) (node (node (lf 53328528793625) (lf 9529753614) (lf 53328528793625) (lf 53328528793625)) (lf 15101255833) (lf 3195163) (lf 131954281414720)) (node (node (lf 26941189316623) (lf 120959433146436) (lf 26941189316623) (lf 26941189316623)) (lf 1144034166482518174) (lf 3277149) (lf 7896044218846057807900))) (node (node (node (lf 106507) (lf 974860) (lf 106507) (lf 106507)) (lf 2072757) (lf 8855513644349823500462) (lf 1008913529384468508)) (node (node (lf 981871590655615122) (lf 74772159692808) (lf 981871590655615122) (lf 981871590655615122)) (lf 1925325) (lf 14020102025499227619420) (lf 1008916280780783688)) (node (node (lf 123705863938201) (lf 10335059994) (lf 123705863938201) (lf 123705863938201)) (lf 1117015867253129368) (lf 3309873) (lf 9297861658262689251352)) (node (node (lf 434227) (lf 1048684) (lf 434227) (lf 434227)) (lf 1876069) (lf 3342701) (lf 9371954881531346681884)))) (node (node (node (node (lf 1204357) (lf 1144046258022760488) (lf 1204357) (lf 1204357)) (lf 1564823) (lf 16175128745) (lf 3187075)) (node (node (lf 9731948680) (lf 1466404) (lf 9731948680) (lf 9731948680)) (lf 17114325151) (lf 7852564565) (lf 1026927928699289640)) (node (node (lf 120957017759898) (lf 84669643309068) (lf 120957017759898) (lf 120957017759898)) (lf 5839167571) (lf 70926620958785) (lf 1026943873429831776)) (node (node (lf 10773132748219717271556) (lf 10738303008) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 12839366271999406669852) (lf 3547567) (lf 8265105198911463276568))) (node (node (node (lf 303109) (lf 9298276004821570879540) (lf 303109) (lf 303109)) (lf 12953526441) (lf 7449976939) (lf 107215269789760)) (node (node (lf 1237015) (lf 14765416540) (lf 1237015) (lf 1237015)) (lf 1859779) (lf 974951) (lf 954870335466537012)) (node (node (lf 87421577519247) (lf 15972810764) (lf 87421577519247) (lf 87421577519247)) (lf 1098999269653364932) (lf 3162383) (lf 138554572824700)) (node (node (lf 1384489) (lf 7248412708) (lf 1384489) (lf 1384489)) (lf 9298154428528259072156) (lf 3293521) (lf 6641611578635998052380))) (node (node (node (lf 9740205143286557491204) (lf 12013461584) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1532085) (lf 13503584176538450182222) (lf 1008913529116033048)) (node (node (lf 101715631349897) (lf 135805658841168) (lf 101715631349897) (lf 101715631349897)) (lf 1646789) (lf 17114833147) (lf 900827140743299136)) (node (node (lf 53330676293657) (lf 882783597659455502) (lf 53330676293657) (lf 53330676293657)) (lf 16711950549) (lf 3440927) (lf 138554572406908)) (node (node (lf 16040452263) (lf 990899676335702084) (lf 16040452263) (lf 16040452263)) (lf 70925010313249) (lf 3490145) (lf 1080966175619760156))) (node (node (node (lf 147335430619140) (lf 12013535244) (lf 147335430619140) (lf 147335430619140)) (lf 4362592315) (lf 958563) (lf 1135014318951071772)) (node (node (lf 1286173) (lf 9127460872) (lf 1286173) (lf 1286173)) (lf 1925315) (lf 2089087) (lf 1117002671837872200)) (node (node (lf 106113677861009) (lf 120956614574106) (lf 106113677861009) (lf 106113677861009)) (lf 6241869851) (lf 3506485) (lf 9150296712871999160344)) (node (node (lf 1482931) (lf 130850474541136) (lf 1482931) (lf 1482931)) (lf 59930162274341) (lf 3309935) (lf 1117024659453181980)))) (node (node (node (node (lf 1335431) (lf 8264979113515059462196) (lf 1335431) (lf 1335431)) (lf 3825639465) (lf 16175112361) (lf 3416479)) (node (node (lf 1204243) (lf 2023472) (lf 1204243) (lf 1204243)) (lf 70922862469153) (lf 16712114405) (lf 1144021519011135528)) (node (node (lf 34636696870927) (lf 87966299193356) (lf 34636696870927) (lf 34636696870927)) (lf 1744981) (lf 3514795) (lf 1135030264486920288)) (node (node (lf 10773348927599102173188) (lf 87968178634784) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 123709890978005) (lf 3293509) (lf 9298275989428408090648))) (node (node (node (lf 1105927) (lf 1135039060378615872) (lf 1105927) (lf 1105927)) (lf 16711622825) (lf 16846282987) (lf 125357412974692)) (node (node (lf 5838725143) (lf 1466476) (lf 5838725143) (lf 5838725143)) (lf 11953940559313576148996) (lf 2023655) (lf 1116999922052169780)) (node (node (lf 12819095707) (lf 130849266335756) (lf 12819095707) (lf 12819095707)) (lf 1761491) (lf 3195157) (lf 1144052856904466556)) (node (node (lf 26940786647049) (lf 655408) (lf 26940786647049) (lf 26940786647049)) (lf 17114554583) (lf 3490133) (lf 9150368772665060474908))) (node (node (node (lf 84122371432583) (lf 74772159815688) (lf 84122371432583) (lf 84122371432583)) (lf 16980074653) (lf 140203907735787) (lf 1135014318682636312)) (node (node (lf 828750302635278472) (lf 74772159496200) (lf 828750302635278472) (lf 828750302635278472)) (lf 745551) (lf 17114816731) (lf 1026927930309902400)) (node (node (lf 88521357631641) (lf 130851414065166) (lf 88521357631641) (lf 88521357631641)) (lf 16711852185) (lf 3326241) (lf 6420169582758764707864)) (node (node (lf 131403384938639) (lf 14764703824) (lf 131403384938639) (lf 131403384938639)) (lf 1843421) (lf 3359079) (lf 9150449837458353291292))) (node (node (node (lf 9961448981879698046982) (lf 882803943590625306) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 4228341807) (lf 2056437) (lf 1008913529518686238)) (node (node (lf 1946378253) (lf 9127854088) (lf 1946378253) (lf 1946378253)) (lf 1695823) (lf 17114816703) (lf 1008922877850550356)) (node (node (lf 7084274890716363292816) (lf 84669643751450) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 14832853147) (lf 3424567) (lf 6862999526919656341528)) (node (lf 1482805) (lf 134155788370116) (lf 3391859) (lf 6862999530218191224862))))) (node (node (node (node (node (lf 286725) (lf 1135039058096914462) (lf 286725) (lf 286725)) (lf 1515699) (lf 16040911075) (lf 3375481)) (node (node (lf 96217938927759) (lf 10737836064) (lf 96217938927759) (lf 96217938927759)) (lf 12953575611) (lf 8389599349) (lf 1144021518340046878)) (node (node (lf 51129505521677) (lf 9529573388) (lf 51129505521677) (lf 51129505521677)) (lf 1695887) (lf 70927023841345) (lf 1135023667417153620)) (node (node (lf 8265006124671490523280) (lf 10737713184) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 16846119067) (lf 3391803) (lf 8412553050711841521688))) (node (node (node (lf 1089541) (lf 1080973873811882036) (lf 1089541) (lf 1089541)) (lf 8120705081) (lf 16174882985) (lf 107212585435160)) (node (node (lf 3557007385) (lf 1071964475467087940) (lf 3557007385) (lf 3557007385)) (lf 106115624272032) (lf 16980549813) (lf 1035935128356700206)) (node (node (lf 105014166282395) (lf 5369102348) (lf 105014166282395) (lf 105014166282395)) (lf 14832804051) (lf 3326217) (lf 1135032463510175844)) (node (node (lf 3154436131) (lf 990899676335603748) (lf 3154436131) (lf 3154436131)) (lf 139103322218653) (lf 3490121) (lf 8264852999531353325596))) (node (node (node (lf 10134560903) (lf 9371981927318366765128) (lf 10134560903) (lf 10134560903)) (lf 1564859) (lf 1639378441399517284) (lf 139651064135806)) (node (node (lf 1677910025) (lf 1466496) (lf 1677910025) (lf 1677910025)) (lf 8412634141899923931268) (lf 2040053) (lf 954870335869190202)) (node (node (lf 18144022470681) (lf 693632415188598798) (lf 18144022470681) (lf 18144022470681)) (lf 14430150809) (lf 3490073) (lf 131951865495580)) (node (node (lf 101166412513416) (lf 120952453726256) (lf 101166412513416) (lf 101166412513416)) (lf 1144037465285902494) (lf 3490135) (lf 9150395794262824747036))) (node (node (node (lf 7379454317793297612932) (lf 98417028366348) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 2072769) (lf 132507191861423) (lf 900827138327379996)) (node (node (lf 85232590957988797898440714) (lf 87970057289736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1695949) (lf 68727732019293) (lf 1144021520621748288)) (node (node (lf 123708011454623) (lf 78073916162062) (lf 123708011454623) (lf 123708011454623)) (lf 1008923978503880856) (lf 3457321) (lf 8486204919017992585240)) (node (node (lf 167129056133160) (lf 130856648556636) (lf 167129056133160) (lf 167129056133160)) (lf 7181492323) (lf 3195245) (lf 8486511165991677591580)))) (node (node (node (node (lf 548871) (lf 9371846801737359360040) (lf 548871) (lf 548871)) (lf 1564851) (lf 16711999717) (lf 3473785)) (node (node (lf 927837191354318991) (lf 87966299349024) (lf 927837191354318991) (lf 927837191354318991)) (lf 17114325179) (lf 8389566565) (lf 954870334661230632)) (node (node (lf 121506840682651) (lf 10334978060) (lf 121506840682651) (lf 121506840682651)) (lf 184723389923400) (lf 70926889590881) (lf 1117010368419266646)) (node (node (lf 1859747) (lf 107762877497376) (lf 1859747) (lf 1859747)) (lf 68725987057693) (lf 3350935) (lf 1080973871932833816))) (node (node (node (lf 106501) (lf 9298185932829023305780) (lf 106501) (lf 106501)) (lf 12953526453) (lf 1117024664419893416) (lf 107214061830190)) (node (node (lf 10182836931263069306884) (lf 974928) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 811075) (lf 9298276040562678857908) (lf 1144021519413788718)) (node (node (lf 105014166282383) (lf 655372) (lf 105014166282383) (lf 105014166282383)) (lf 16443482325) (lf 3260685) (lf 1135033563021803622)) (node (node (lf 15503581351) (lf 15972810788) (lf 15503581351) (lf 15503581351)) (lf 8265136760400524181660) (lf 3211601) (lf 6641584557038233780252))) (node (node (node (lf 1122313) (lf 1135039062526099552) (lf 1122313) (lf 1122313)) (lf 12953542837) (lf 200119438647396) (lf 878307490654584856)) (node (node (lf 88520954929289) (lf 135804450734160) (lf 88520954929289) (lf 88520954929289)) (lf 180325276262468) (lf 8389615675) (lf 1116999922454822970)) (node (node (lf 53330676293663) (lf 78070694576142) (lf 53330676293663) (lf 53330676293663)) (lf 14430052505) (lf 3277083) (lf 1144024266179592264)) (node (node (lf 34637904994319) (lf 13154222148) (lf 34637904994319) (lf 34637904994319)) (lf 1843297) (lf 3318163) (lf 8264979100320919928860))) (node (node (node (lf 122891) (lf 2023436) (lf 122891) (lf 122891)) (lf 16980025501) (lf 9372026984762365821102) (lf 1026927927893983260)) (node (node (lf 981886983952629915) (lf 9127198728) (lf 981886983952629915) (lf 981886983952629915)) (lf 1695939) (lf 16980599005) (lf 1026930679290298440)) (node (node (lf 106113677893777) (lf 84667764342810) (lf 106113677893777) (lf 106113677893777)) (lf 1117015867118911640) (lf 3326257) (lf 6641539518842936737816)) (node (node (lf 483379) (lf 15972958318) (lf 483379) (lf 483379)) (lf 59930162520133) (lf 3162479) (lf 9150611967044938924060)))) (node (node (node (node (lf 1335429) (lf 9150395804158429397038) (lf 1335429) (lf 1335429)) (lf 2023615) (lf 16711999657) (lf 3219847)) (node (node (lf 10738606222) (lf 12013142052) (lf 10738606222) (lf 10738606222)) (lf 1581121) (lf 7852564533) (lf 131954482937896)) (node (node (lf 1302559) (lf 84670985486348) (lf 1302559) (lf 1302559)) (lf 102157552558725185994768402) (lf 3162371) (lf 1035951072684589152)) (node (node (lf 10773348927599102173218) (lf 130852622024736) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 12839492374438441861148) (lf 3178821) (lf 9298122867041077215256))) (node (node (node (lf 565253) (lf 9298185936127558189114) (lf 565253) (lf 565253)) (lf 12953526425) (lf 7315742819) (lf 109964250185800)) (node (node (lf 2080579607) (lf 14764925020) (lf 2080579607) (lf 2080579607)) (lf 1613893) (lf 974935) (lf 1008913530995081268)) (node (node (lf 10671579287) (lf 1048588) (lf 10671579287) (lf 10671579287)) (lf 1540295949585891350) (lf 3211535) (lf 139654084452478)) (node (node (lf 26940786663461) (lf 130849266335780) (lf 26940786663461) (lf 26940786663461)) (lf 9298167940976408625308) (lf 3342673) (lf 6862972507520915324956))) (node (node (node (lf 9740205152082650513412) (lf 9127223304) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 16980074677) (lf 13503516619794991923246) (lf 1026927927625547800)) (node (node (lf 10805780617) (lf 12013535312) (lf 10805780617) (lf 10805780617)) (lf 13490495625) (lf 16980599019) (lf 954870336271843392)) (node (node (lf 10625612834976808796184) (lf 9530114062) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 15101239449) (lf 3490079) (lf 139654084034686)) (node (node (lf 12819226767) (lf 107759387934788) (lf 12819226767) (lf 12819226767)) (lf 70925010214945) (lf 3514795) (lf 9150422815860589019164))) (node (node (node (lf 147336437276682) (lf 12013649934) (lf 147336437276682) (lf 147336437276682)) (lf 4362592303) (lf 1007715) (lf 1144021518205829148)) (node (node (lf 2214830107) (lf 120955406614536) (lf 2214830107) (lf 2214830107)) (lf 1053962173398220994) (lf 70927023726655) (lf 1135017070347386952)) (node (node (lf 123705863905425) (lf 10335649818) (lf 123705863905425) (lf 123705863905425)) (lf 1810651) (lf 3522869) (lf 9297870665461944008728)) (node (lf 1532083) (lf 13134604253569890156580) (lf 3342703) (lf 1135039057962696732)))) (node (node (node (node (lf 1597575) (lf 8412553066105004310580) (lf 1597575) (lf 1597575)) (lf 3825639449) (lf 16711983305) (lf 3441021)) (node (node (lf 221203) (lf 12013142064) (lf 221203) (lf 221203)) (lf 11806208975238511067168) (lf 16712114389) (lf 878307492130979886)) (node (node (lf 10551816850933027127318) (lf 990879885126008844) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 5704933445) (lf 3547567) (lf 1144037463741677664)) (node (node (lf 1368103) (lf 1071944679627030560) (lf 1368103) (lf 1368103)) (lf 121510733455517) (lf 3342661) (lf 6420178592157042720796))) (node (node (node (lf 1006706695) (lf 1144046259633373248) (lf 1006706695) (lf 1006706695)) (lf 9150449853405299277976) (lf 1958123) (lf 126456924602470)) (node (node (lf 10671562903) (lf 974956) (lf 10671562903) (lf 10671562903)) (lf 11953940565910645915652) (lf 2023639) (lf 1135014320561684532)) (node (node (lf 10671546511) (lf 8590589964) (lf 10671546511) (lf 10671546511)) (lf 1761431) (lf 3227925) (lf 702645114417414168)) (node (node (lf 10920724715757726105608) (lf 14764703792) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17114554527) (lf 3539285) (lf 6862999529118679597084))) (node (node (node (lf 92919001391241) (lf 98415418146824) (lf 92919001391241) (lf 92919001391241)) (lf 1581237) (lf 140203907735783) (lf 1144021517937393688)) (node (node (lf 32437673631771) (lf 78074452492296) (lf 32437673631771) (lf 32437673631771)) (lf 876623) (lf 17114816699) (lf 1035935129564659776)) (node (node (lf 88521357631633) (lf 9530507278) (lf 88521357631633) (lf 88521357631633)) (lf 16711950537) (lf 3457315) (lf 6641530511643681980440)) (node (node (lf 131404458745999) (lf 884816) (lf 131404458745999) (lf 131404458745999)) (lf 15101304993) (lf 3408231) (lf 1080973872201269276))) (node (node (node (lf 9961593097067773902854) (lf 12013748250) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 4228341791) (lf 2007219) (lf 1026927928028200990)) (node (node (lf 6241361947) (lf 990866690986868744) (lf 6241361947) (lf 6241361947)) (lf 7449747535) (lf 17114718399) (lf 1026937276360065108)) (node (node (lf 8264866511433774596240) (lf 1071941381092147226) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1794259) (lf 3473719) (lf 9297969744653746339864)) (node (lf 3825639461) (lf 1892455) (lf 3424627) (lf 8264952079822667284510))))) (node (node (node (node (node (lf 90119) (lf 6862999535715749363752) (lf 90119) (lf 90119)) (lf 1564857) (lf 16040911015) (lf 3408249)) (node (node (lf 783713206245908614) (lf 12013797408) (lf 783713206245908614) (lf 783713206245908614)) (lf 12953575599) (lf 8121131109) (lf 878300894658461736)) (node (node (lf 6241361933) (lf 78070694395916) (lf 6241361933) (lf 6241361933)) (lf 16040714383) (lf 70927023808609) (lf 1144030866671910996)) (node (node (lf 1335331) (lf 87966299226144) (lf 1335331) (lf 1335331)) (lf 1810525) (lf 3440955) (lf 8486340027006813945880))) (node (node (node (lf 872488965) (lf 9371846808334429126708) (lf 872488965) (lf 872488965)) (lf 3825541145) (lf 1117024664420122824) (lf 107212853870620)) (node (node (lf 5704491033) (lf 107764153057348) (lf 5704491033) (lf 5704491033)) (lf 1597507) (lf 16443547861) (lf 131954482987054)) (node (node (lf 10805829787) (lf 13153894412) (lf 10805829787) (lf 10805829787)) (lf 14295916741) (lf 3178765) (lf 1144039662764933220)) (node (node (lf 6912598055) (lf 655396) (lf 6912598055) (lf 6912598055)) (lf 139103053717709) (lf 3539273) (lf 8486213928416270598172))) (node (node (node (lf 11208302727) (lf 1135039060915486792) (lf 11208302727) (lf 11208302727)) (lf 12819325083) (lf 200118431989860) (lf 878287699444989976)) (node (node (lf 2214797321) (lf 1048695) (lf 2214797321) (lf 2214797321)) (lf 8412670170696942895236) (lf 2039993) (lf 1008913531397734458)) (node (node (lf 35736342749213) (lf 87970459942926) (lf 35736342749213) (lf 35736342749213)) (lf 15101255881) (lf 3522841) (lf 1134992877669023772)) (node (node (lf 128655344124066) (lf 7248412720) (lf 128655344124066) (lf 128655344124066)) (lf 1144037465285836958) (lf 3539287) (lf 9297969746852769595420))) (node (node (node (lf 7379454317793767399558) (lf 417804) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16980123805) (lf 140203773452463) (lf 954870333855924252)) (node (node (lf 102815008776339) (lf 720650712538939400) (lf 102815008776339) (lf 102815008776339)) (lf 1679555) (lf 70926889558125) (lf 954873085252239432)) (node (node (lf 88521223381137) (lf 87971265249306) (lf 88521223381137) (lf 88521223381137)) (lf 1117015867253227672) (lf 3522857) (lf 1080949682676662296)) (node (node (lf 167130062790702) (lf 14764998748) (lf 167130062790702) (lf 167130062790702)) (lf 15504023779) (lf 3244397) (lf 1080987066340999196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080987067146305576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1466535) (lf 16712081639) (lf 3506553)) (node (node (lf 927837191354310790) (lf 98417028759584) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226783) (lf 8389566549) (lf 963877533915988008)) (node (node (lf 14832345243) (lf 84667764260876) (lf 14832345243) (lf 14832345243)) (lf 184724396580942) (lf 70926889590849) (lf 1135024766928781398)) (node (node (lf 55528894275619) (lf 10738073632) (lf 55528894275619) (lf 55528894275619)) (lf 68725718556701) (lf 3375425) (lf 9371846792941266337816))) (node (node (node (lf 2483134469) (lf 9150620987438333214772) (lf 2483134469) (lf 2483134469)) (lf 12416622745) (lf 1117024664285675688) (lf 107214464483380)) (node (node (lf 10182981046451145162756) (lf 2023504) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 1614019) (lf 991351) (lf 878307492533633076)) (node (node (lf 10805829775) (lf 14764703756) (lf 10805829775) (lf 10805829775)) (lf 16443416773) (lf 3293453) (lf 1144040762276560998)) (node (node (lf 15503515783) (lf 1048612) (lf 15503515783) (lf 15503515783)) (lf 9298167940976811344028) (lf 3244369) (lf 6862945485923151052828))) (node (node (node (lf 40134926082057) (lf 1144046261780856928) (lf 40134926082057) (lf 40134926082057)) (lf 1581243) (lf 1957999) (lf 900827138058944536)) (node (node (lf 10805780631) (lf 16576774224) (lf 10805780631) (lf 10805780631)) (lf 180324806459400) (lf 8523833435) (lf 1135014320964337722)) (node (node (lf 53328528777241) (lf 9529851918) (lf 53328528777241) (lf 53328528777241)) (lf 16711868569) (lf 3490077) (lf 131956428898400)) (node (node (lf 61026184060943) (lf 130855037943876) (lf 61026184060943) (lf 61026184060943)) (lf 70925010313297) (lf 3375457) (lf 8412553052910864777244))) (node (node (node (lf 221195) (lf 12013142028) (lf 221195) (lf 221195)) (lf 2072733) (lf 9372022478413690945710) (lf 131954482839580)) (node (node (lf 981886983818403986) (lf 74772159791112) (lf 981886983818403986) (lf 981886983818403986)) (lf 1794255) (lf 16980549853) (lf 1035937878545055816)) (node (node (lf 123705863938193) (lf 107762474844186) (lf 123705863938193) (lf 123705863938193)) (lf 6241869907) (lf 3391797) (lf 6862900447727854010392)) (node (node (lf 417827) (lf 120953527566416) (lf 417827) (lf 417827)) (lf 59930162520101) (lf 3211631) (lf 9150620974244193681436)))) (node (node (node (node (lf 1597573) (lf 7379535397975390371892) (lf 1597573) (lf 1597573)) (lf 9076653869361316282518) (lf 16712081637) (lf 3375485)) (node (node (lf 87970662170760) (lf 16576544804) (lf 87970662170760) (lf 87970662170760)) (lf 70922862583857) (lf 7852433461) (lf 1116999921246863400)) (node (node (lf 18144022454287) (lf 882793492458504204) (lf 18144022454287) (lf 18144022454287)) (lf 14430150867) (lf 3227907) (lf 131956429316192)) (node (node (lf 10773348921001831055364) (lf 10738466848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 12839492372788973043740) (lf 3195205) (lf 9298167903037351002136))) (node (node (node (lf 4630814725) (lf 1080987068756918336) (lf 4630814725) (lf 4630814725)) (lf 16711688377) (lf 8255283307) (lf 116561319952468)) (node (node (lf 1677910023) (lf 16577691740) (lf 1677910023) (lf 1677910023)) (lf 55531042054213) (lf 2040055) (lf 1026927929504596020)) (node (node (lf 105014032031887) (lf 120952453726220) (lf 105014032031887) (lf 105014032031887)) (lf 1540295949585891350) (lf 3293455) (lf 1135043458626453624)) (node (node (lf 26940786663433) (lf 8590589988) (lf 26940786663433) (lf 26940786663433)) (lf 17114603735) (lf 3162451) (lf 7895990175650529263644))) (node (node (node (lf 9740205152083657170950) (lf 12013600776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1532061) (lf 13503584176538449985582) (lf 131954482806808)) (node (node (lf 12416458905) (lf 16576938064) (lf 12416458905) (lf 12416458905)) (lf 13490495625) (lf 16980598971) (lf 963877535526600768)) (node (node (lf 10625756950164884652056) (lf 120955809267726) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 16711852233) (lf 3211553) (lf 5829873772398985314328)) (node (node (lf 16040583343) (lf 1071964470836330564) (lf 16040583343) (lf 16040583343)) (lf 1585337444088905760) (lf 3391845) (lf 9297996768450533867548))) (node (node (node (lf 1206980094170578948) (lf 98415820800014) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 4362592287) (lf 1007699) (lf 878307491057238046)) (node (node (lf 18143888236557) (lf 9127690248) (lf 18143888236557) (lf 18143888236557)) (lf 14832738501) (lf 14093889002893577470014) (lf 1144024269602144328)) (node (node (lf 123708011454617) (lf 10335813658) (lf 123708011454617) (lf 123708011454617)) (lf 14832853203) (lf 3359031) (lf 6862945483724127797272)) (node (lf 1466531) (lf 15369789637) (lf 3482023) (lf 9372062967922403770396)))) (node (node (node (node (lf 1597587) (lf 8486340042399976734772) (lf 1597587) (lf 1597587)) (lf 8120639541) (lf 16711983273) (lf 3359103)) (node (node (lf 1812127763) (lf 13154803780) (lf 1812127763) (lf 1812127763)) (lf 11806492703664705568800) (lf 16712114357) (lf 900827139535339566)) (node (node (lf 10551816850933027094542) (lf 294924) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 6241820741) (lf 3383707) (lf 1035953271707844708)) (node (node (lf 2751782947) (lf 87969520812064) (lf 2751782947) (lf 2751782947)) (lf 123709890928845) (lf 3375433) (lf 6641539521041959993372))) (node (node (node (lf 1543626759) (lf 9371900862525073948744) (lf 1543626759) (lf 1543626759)) (lf 1531963) (lf 1925347) (lf 16107724944)) (node (node (lf 10268893319) (lf 2023532) (lf 10268893319) (lf 10268893319)) (lf 125908377247941) (lf 2039929) (lf 1144021519816441908)) (node (node (lf 12819095695) (lf 693632410356760590) (lf 12819095695) (lf 12819095695)) (lf 14430134423) (lf 3375385) (lf 1026904287588679704)) (node (node (lf 10920724719606218145800) (lf 884784) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 17114521759) (lf 3359063) (lf 8264952078723155656732))) (node (node (node (lf 110511187435657) (lf 74774777298952) (lf 110511187435657) (lf 110511187435657)) (lf 12953493661) (lf 132507192058031) (lf 878288799225069596)) (node (node (lf 85231410240267290920763402) (lf 639585919246123016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 647179) (lf 9372081034554964132026) (lf 131954483134528)) (node (node (lf 106113677910169) (lf 990869989521752078) (lf 106113677910169) (lf 106113677910169)) (lf 15101141145) (lf 3227941) (lf 6862891440528599253016)) (node (node (lf 1071961176664227982) (lf 15972810832) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1843361) (lf 3457383) (lf 9371846795140289593372))) (node (node (node (lf 9961593105863866925062) (lf 16577151002) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 8523341883) (lf 2056419) (lf 131954482855966)) (node (node (lf 51129237069837) (lf 74774039101448) (lf 51129237069837) (lf 51129237069837)) (lf 5436465167) (lf 1148555360443678910) (lf 1035944475614822484)) (node (node (lf 8265006124671624773784) (lf 84670985928730) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 2056411) (lf 3506487) (lf 7822257240352062128152)) (node (lf 11363716797751741530148) (lf 13208400242012121219110) (lf 3506547) (lf 9150395795362336374814))))) (node (node (node (node (node (lf 155655) (lf 1080966176425066536) (lf 155655) (lf 155655)) (lf 1515687) (lf 1108016365720846502) (lf 3424633)) (node (node (lf 927828394321764486) (lf 10738393120) (lf 927828394321764486) (lf 927828394321764486)) (lf 12953575583) (lf 8121131093) (lf 878307491728326696)) (node (node (lf 10478164982626875817996) (lf 720660604922314764) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 53331750412361) (lf 70927023808577) (lf 1026938375871692886)) (node (node (lf 10699552943005363372067) (lf 10737811488) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 68725987057755) (lf 3506491) (lf 9150422813661565763608))) (node (node (node (lf 2483101701) (lf 9298167918430513791028) (lf 2483101701) (lf 2483101701)) (lf 8120639529) (lf 1080990369708572840) (lf 107212988088350)) (node (node (lf 5704687641) (lf 655411) (lf 5704687641) (lf 5704687641)) (lf 565315) (lf 16443547829) (lf 1116999921649516590)) (node (node (lf 88521357582479) (lf 107757508788236) (lf 88521357582479) (lf 88521357582479)) (lf 121510330785989) (lf 3195149) (lf 131956831969382)) (node (node (lf 11745435815) (lf 14764703780) (lf 11745435815) (lf 11745435815)) (lf 139103053717661) (lf 3162443) (lf 1080950782456741916))) (node (node (node (lf 10134610055) (lf 1144046260170244168) (lf 10134610055) (lf 10134610055)) (lf 1532059) (lf 200119438647402) (lf 878300893584719896)) (node (node (lf 3825410057) (lf 2023552) (lf 3825410057) (lf 3825410057)) (lf 1646665) (lf 2056315) (lf 1026927929907249210)) (node (node (lf 35736342749209) (lf 720654011073822734) (lf 35736342749209) (lf 35736342749209)) (lf 16711950551) (lf 3162395) (lf 1008911879311720512)) (node (node (lf 1433647) (lf 13153992772) (lf 1433647) (lf 1433647)) (lf 1144037465017401502) (lf 3195229) (lf 7379535384781250838556))) (node (node (node (lf 7379454317793767399556) (lf 1466380) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1482909) (lf 9372026984762366017742) (lf 963877533110681628)) (node (node (lf 837756402579759250) (lf 9127100424) (lf 837756402579759250) (lf 837756402579759250)) (lf 1794253) (lf 70926889492573) (lf 963880284506996808)) (node (node (lf 106113677893785) (lf 8117288053041151606810) (lf 106113677893785) (lf 106113677893785)) (lf 1117010369560772760) (lf 3211569) (lf 9150287705672744402968)) (node (node (lf 167130062790696) (lf 15972810860) (lf 167130062790696) (lf 167130062790696)) (lf 8634112179769926238370) (lf 3309933) (lf 9150593952646429409308)))) (node (node (node (node (lf 1106053) (lf 1135039058768003112) (lf 1106053) (lf 1106053)) (lf 1564839) (lf 16175128777) (lf 3539321)) (node (node (lf 88520417992841) (lf 87968916832288) (lf 88520417992841) (lf 88520417992841)) (lf 17114325167) (lf 8389566517) (lf 1008913530189774888)) (node (node (lf 14832378013) (lf 990876586591076364) (lf 14832378013) (lf 14832378013)) (lf 184724396580936) (lf 70926889394241) (lf 1144031966183538774)) (node (node (lf 55528894308389) (lf 120957017227296) (lf 55528894308389) (lf 55528894308389)) (lf 12839492374438441861204) (lf 3440961) (lf 9298113859841822457880))) (node (node (node (lf 4630618117) (lf 1135039059573309492) (lf 4630618117) (lf 4630618117)) (lf 16711622837) (lf 1925227) (lf 107214867136570)) (node (node (lf 10182981059645553131524) (lf 14764703795) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 1728707) (lf 1040503) (lf 900827139937992756)) (node (node (lf 12819112095) (lf 884748) (lf 12819112095) (lf 12819112095)) (lf 134705007206597) (lf 3326221) (lf 136355549569144)) (node (node (lf 8486285992611741450374) (lf 120952453726244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298167940976811278492) (lf 3260753) (lf 1080956280014962716))) (node (node (node (lf 9740061028098481635332) (lf 1144050660901109880) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12953542813) (lf 69826438291503) (lf 954870333587488792)) (node (node (lf 10268893321) (lf 130853897093200) (lf 10268893321) (lf 10268893321)) (lf 1477224663142137864) (lf 8523833403) (lf 1144021520219095098)) (node (node (lf 53330676293661) (lf 107761669537806) (lf 53330676293661) (lf 53330676293661)) (lf 15101239497) (lf 3408159) (lf 1135030261064368224)) (node (node (lf 11745419407) (lf 13154385988) (lf 11745419407) (lf 11745419407)) (lf 53332555735073) (lf 3440993) (lf 8486340029205837201436))) (node (node (node (lf 1206980094170578948) (lf 16576544780) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1135012671697354908) (lf 1974510) (lf 1116999920441557020)) (node (node (lf 981886983952621714) (lf 107761266884616) (lf 981886983952621714) (lf 981886983952621714)) (lf 1794243) (lf 139105000128732) (lf 131954818703432)) (node (node (lf 123708011454621) (lf 10335420442) (lf 123708011454621) (lf 123708011454621)) (lf 8255152219) (lf 3473717) (lf 8264852997332330070040)) (node (node (lf 417811) (lf 1071977664975962192) (lf 417811) (lf 417811)) (lf 64328745918533) (lf 3285391) (lf 9298194926834138529820)))) (node (node (node (node (lf 1204359) (lf 7822257255745224917044) (lf 1204359) (lf 1204359)) (lf 4362543157) (lf 16175112393) (lf 3391869)) (node (node (lf 10738606216) (lf 1466416) (lf 10738606216) (lf 10738606216)) (lf 70922862534705) (lf 16980582645) (lf 1135014319756378152)) (node (node (lf 17044242358287) (lf 10737680396) (lf 17044242358287) (lf 17044242358287)) (lf 8043744303020015894674) (lf 3252619) (lf 1117015865977405536)) (node (node (lf 10773348927598900822020) (lf 990879885126402080) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 12839492374438441811996) (lf 3227973) (lf 1135039057694261272))) (node (node (node (lf 13221568645) (lf 1117024661869101120) (lf 13221568645) (lf 13221568645)) (lf 12416524441) (lf 16040943843) (lf 123158389719136)) (node (node (lf 5838675991) (lf 884787) (lf 5838675991) (lf 5838675991)) (lf 11953868501719538221060) (lf 2089207) (lf 131954483036212)) (node (node (lf 10671579279) (lf 7248412684) (lf 10671579279) (lf 10671579279)) (lf 188024407908374) (lf 3326223) (lf 1144050657881211000)) (node (node (lf 31339370061861) (lf 13153894448) (lf 31339370061861) (lf 31339370061861)) (lf 17114603679) (lf 3375445) (lf 8264925057125391384604))) (node (node (node (lf 9740205152083657170948) (lf 9127780360) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 2072763) (lf 13503584176538181550126) (lf 1116999920173121560)) (node (node (lf 12416393353) (lf 9126903816) (lf 12416393353) (lf 12416393353)) (lf 1646729) (lf 17114816747) (lf 1008913531800387648)) (node (node (lf 10625756967207516225564) (lf 9530343438) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14295834777) (lf 3277089) (lf 6198808653873847435288)) (node (node (lf 16040452239) (lf 107760730112068) (lf 16040452239) (lf 16040452239)) (lf 1585337444088807456) (lf 3539301) (lf 1080969474154692636))) (node (node (node (lf 1171471) (lf 135799216144398) (lf 1171471) (lf 1171471)) (lf 8523358271) (lf 111830139851395718072385586) (lf 954870333990141982)) (node (node (lf 51129505521691) (lf 130851011411976) (lf 51129505521691) (lf 51129505521691)) (lf 14765629636) (lf 17114816751) (lf 963886881576763476)) (node (node (lf 123708011454609) (lf 990876586591518746) (lf 123708011454609) (lf 123708011454609)) (lf 16846135515) (lf 3408183) (lf 6862972505321892069400)) (node (lf 1466515) (lf 16443547845) (lf 3359091) (lf 1080956280149180446)))) (node (node (node (node (lf 1597603) (lf 9150422829054728552500) (lf 1597603) (lf 1597603)) (lf 4362543145) (lf 16712081609) (lf 3383707)) (node (node (lf 10403111059) (lf 16577495108) (lf 10403111059) (lf 10403111059)) (lf 12953575585) (lf 16980549861) (lf 954870335063883822)) (node (node (lf 88521357615255) (lf 5369004044) (lf 88521357615255) (lf 88521357615255)) (lf 7852433477) (lf 3211529) (lf 131956697751652)) (node (node (lf 3154452519) (lf 393252) (lf 3154452519) (lf 3154452519)) (lf 139103322218709) (lf 3408201) (lf 6862900449926877265948))) (node (node (node (lf 2617368583) (lf 9371909869724328706120) (lf 2617368583) (lf 2617368583)) (lf 1414197357364863026) (lf 2056427) (lf 136352529252472)) (node (node (lf 14429708439) (lf 15973376110) (lf 14429708439) (lf 14429708439)) (lf 8412670172896167502018) (lf 13872528070710259515448) (lf 878307492936286266)) (node (node (lf 7010483411371519295630) (lf 7231817309306648477710) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 15101255893) (lf 3424537) (lf 131951597060120)) (node (node (lf 11342766217) (lf 15972810800) (lf 11342766217) (lf 11342766217)) (lf 1144037465285902542) (lf 3424599) (lf 8412526031313100505116))) (node (node (node (lf 7379382255801213173892) (lf 98415820259340) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16980123829) (lf 140203907735759) (lf 878300893853155356)) (node (node (lf 85232590831888008332066826) (lf 84671522357256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 876635) (lf 2072701) (lf 1116999922857476160)) (node (node (lf 106113677910161) (lf 78072573984782) (lf 106113677910161) (lf 106113677910161)) (lf 16711950489) (lf 3309861) (lf 7895909108658213191704)) (node (node (lf 35737416622121) (lf 1048656) (lf 35737416622121) (lf 35737416622121)) (lf 15101304993) (lf 3539303) (lf 9150539909450900865052))) (node (node (node (lf 9961593105864873598986) (lf 98416626106394) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 4228243487) (lf 9224480056518695862450) (lf 1116999920575774750)) (node (node (lf 2214830093) (lf 1071931485487497224) (lf 2214830093) (lf 2214830093)) (lf 7449731087) (lf 70927023841401) (lf 131955624009812)) (node (node (lf 8265006124671624773776) (lf 990876589007536154) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1794203) (lf 3522871) (lf 7896044216647034552344)) (node (lf 134152768102578) (lf 1612353544697692198) (lf 3539315) (lf 9297969747952281223198))))))
set_option maxRecDepth 524288 in
private def p17698 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71c04640e186e2038255ac31d05752a8616a82c4952304140394a3786e228ce04d80e2945b009403a4a23807601ea289c40307cd06360c6851293e700ec03e46198526288a30bc2150c2310140d74609805601c2300c071000201f20c3c1870aed17fe003807a8bfb10c40e684548bf700ec292853100f917e6096830314d917d617a8aac8b7316e419041a3860a2a420cec1a3033a078a2f5c069146501b60368a368bcf01a42f345478056151a2dec4890b79145e153851689f70c0427d45d3896628b22c8c4b113e50ffe25883fe880312c420043fd89620ff215bc2a7056d0aee15382ba85730a9c15c433389660cca25fc4ad097d130625684c0866b12cc19a44f5895e13d206ec06d01b9038e03680e281c301b407040df80da037a03fc06b00fd07f60f481fc80f301ac03c407b80d601ea039c06900e501d603480748b170c0c55045898b2216222b2c5910ac915162c885448af318242bc455b8c12156a29bc58b0a6d170e2e985c28b73174c2dc45a38ba6168a2a6c5d30a99061e2fa81868b4317d42d045d58c3217e22dac6190c2d169e30c85d48b0718642c1400d8c020032189c61106250b8630882e08a271844289457d8c2217aa23bc5ff08ed15ee2fe84768af317ec23b43138b6a0c4a170c5a705c108062be82008aef15ec100455b8af2080228ac5770401061e2ad8186801b145400645138a260032556c0370585292e1568a4a942712dc50944fd896e13f218bc2af062d0b0615682c0835712e40d544078972101a1f3c2b107cd0afe15682be858b0ab416242c3855a0b0a2f8c3051559151e034854686ef0f7c2f7437586ee0dd22f7c2f50bdd172e2e585f095670fd41fb847e95630c0c0434517805e0fc428b451f80d6147c299805100f60304089817a955f010c02282148a470fa422543798bca1112085c58b0a45019e085837880cb019400780669403080423b8a010aed2ab602481d901112aae098821486eb0dd423f4613838208522bfc2010b2215fa2a4c6130a912a1621e8a84943b085402481cf0119171e50e85c6955310b421583e5080d28e615682f505aa00dc51c4aa186fe04dc5504aa78a3e149e3098526954b1b5c37185050dbd2a8e2308a78954303a454fc017010d2a760e982149537075c4fa439387a20e4a54cc43f08fd15ae2c5856a952f0c5423f45f98bf211da548c1d708762a422a9c5d30aa5178e2f186130b552a5615682f514ed14e617a8a9480af184c29c405580ae000402a4a95855a0ea41978327152514ee300853a8b9f181c2e745bf8c1216fa524c373149115662c5855895270bcc21bc439086e11fa548c1c500320232547c2ad006e0b4c1614a8d83ca055c0e3811301192a2e1f889a4951300741794a8786fe03aa542c18b038913ee27d83c495070ac423f4a81818a013a53fc319072928f61bf80ee8a5f162c29742dd85ba0b6451e4a7d87a6256a2f7c3290755155e2f7855694f7184c2e34a798876071400f82f294ef10ec1794a7586e60f12539c08b011a29c6020809694df02e42434a6d8082023c0434a6b847a29a621d81c494cf00940384a6585b6296a1e4c4bb096e0f22531c13d051e02322a3c0710a4a18442a380f9147929560968a5494c30b44262836b057a109252fc02500a528de07a806f013628da2a5c5ef0a95297601b806294b727dc0384a5983ee07d401049f793ee111a52bc0d100bd29560eb808c94a703040a880630362079a528c1d7011115a62e58568946700bc519406f80d200ac07f806e949f049c095821493e706844f945e7805601d44fb8444878f172c2f343c3878e0bb41e14a4d88be11641794a4b806e0b4c1624a4987b60eba523c5950b55291601780710612290e297858b0b65148630085209483184c2f14a3f88420da2120c1eb01b6090230fc1eb0481187630f861c842308441514a3d8136037a51dca3100e11656309859494730ca41604a3781be28d64fc8524946701bc15b8a318a5e162c2cd4a2f896227ca2c0c61f0b0128b605c83329457034c02f4a2381a605f2191c32308fd16f6256821d1445121e2568487066613042b9ca2b0b79146e28d85728aeb080426085751457187c30145638bea158a303c6090c0d28a6263823e944f032428c860c944b158c2fa860a944713040fe8a218ada1812483c0fb120d287e0aa8527143b184c2aa45f785120a8a2c7c58f019114fe304853e8b8317042eec5f50bb9147628e85f708ed15b630c856c943714742ba82008bb3187c2ec49ff840227fc29e458f8a7e18242c74541844a06f406485630bea15022c6c40504290a6e2c6829a8a870b5c06980628a3314642a14a1983e612dc26d847e83ff07c40ff4a17899608fa50ac61f0b79284e26884fc86f30de407445e58bca165e3008596866f12cc19b4a11805a283e0388a0d83c6149c30985668a2f01c429485170b2e0ae2505c52b0b9317bc2e44a09854e0fc401a82b88abf1664122c5cb0abd048e122812301cd281e0e6807c940b0dfc179455d805a1574038c06900e101f6035807c940708cc1514a018c3217e24ffc61f0ae927f6062815493f71494298c6110a61032e065821493f318442a349f78bce172c296455d832a14a4300855c8ba3174c2e8423f83d608fa199c311066527d6182808c88cb12dc23281ab8356101a4f9c3e107f9) (ReplayFast.packedGroup 6 0x2f2257ecb1913490e4607b839081bf037c49545af83b604f44fa4579831218422a5c36b06c613141de8b3b080a11b2274c01314d10b7657e8062813f027c07740df922e24bc06f8931123a2c3c1e385b1178e2a2206fc303173a242c497891710d2219448e8b1907e2075c539811301e6026c18e831f06360b74222844b05b60b7c219843501be15e42a5861b0b5e0c341e984e885bb17841e389f90b620b745e4c30d178f0f4c4994b9d860624bc09b837f14e6071c0eb893105f610c448e8b0f0bc20f1c2be85b108aa0c342788b9c95fb035c5848aab15f92f161f8844489a7134c179496781f203fc08289669463048407542b780ea28c415b4bc385f623da5e0cb1f06152efe16488e287070bec4f1438187060e02523c2b7148e0c3a5dec303025a022a5ddc30301192b9e573830e95ab293c56a4b3b897602fc10a4195806a0652564c2d1159115ce24485728c030bf4300429d828e0a7251ac0fd1469038e07c80e29443087451045bd890a1302189c2a90625133e0f485bc887b09f426743e7887a0f9a59ac21d166928de1828b3a862f0dec18b437981f628da15cc3790571298e1818a6297730a640f241ef850a0772068c1ef03d6034255ac02f156a2a420f6c3cd0619065e0f681e9005a065a5d8c3731619048e084812295e72c240314a43971e290c5cf4a2b8082023c51542dd81e60b7202acaa700a9147e01d851e8c2b147430a84e895070abc5414a9381e62bca1ccc2ad064e0e645494195832a0ae22e8c12501d50c2617e83088ae702dc2e88573066d28865d88a2116a92ede19d83c0976b132c274458f890a089c25f429d816608842c7829c976701340de4bb1891207f227ac4c909e92b3e17e8acf145915b62b681fc975f12fc2dac4e90b6a18125d6c5b106192e0e017807114622c6251ac371170628d403944cf899e13d25d5c0b301912e9e5d380de975300f401f855a813b02d4059809d174f0b6403d4ba58a42013a5d1c63700412e8607f8156846f08dc10a4b9f820601ca5cec3cb07892e6e0f1821f03c92e66276847e972f026c06e4b958372079a5c9c2fd17230f345c0409d813a02cc06f4b8f879e0c325c6c46108dd27f608089fc9717009c540c1b915012e2621d846c970f07040324ae795ce16aa0c0c11301820f2c0c04b2185fa00ec1858b2100a52e165278084941b2834039411f813e047c0744b8381fa037a5c0cb4515212dfe01b82c496fb07ac13d857e96f706845bcc3e107fd2a2617d830c84930e0c1248a888c43188427a4b7786e203dc06f4b7580520b2415b4b7385a20ca415f444389be110a5b8c2db08892dbe02d823701b12db609b80ee96630dcc1bb405180760bf4028852116612dae30784c094030f845004b4181ea2d02544ca8901d90afe17a82be96d30e7c25084ee96bb12b411480b30ab5038e04d802b16ba038a5b3c02f00e12d9617e807c96c700ec439440383a2075410a43e787ea100c1f34b1b963612fa5b0c5270b560c2a5afcb170c050d9625d84b506c92d762a5852b00e901e601d807896b718742e64b5985fa0c2a5abca4706152d5624485d096a700bc51d82b696a312e425b8466969f009c01d8052969b2abc03142e188620bec1704acf80762b3c2924b4b861e111416383e905892d265488a0b07210ece17e8a22875b0eb417383b2968f0ba40e249f793ee01d2568c37115a12d16521830c968714b429a8071000201ea5a0c02f00e92cfe12380ec967b02cc0a480c89677076c095808a96730ab417a82f2966f13442774b3589121302509c28f08c2284a14ec27505392cce16d8b318b5a0c2a597c2fd06162c8c03e4ac786e62b1a596c02d00e115be2b1856e9657040c03a4b2989be0f2c1d44b2781aa033410a4b2581fa0dc41c84b238a6e16ca184c3cf06112c8608585b2963f290c0384ad3825a2b4a0a2c14503c916262c485de963b10ec56e455f8012014a0cac55f032910fe1be843e963715fc3074b19806a0fc415d4b178b0208fa58ac2d700c92c4e0e6807e940f0bfc5034b1189ce0f441cb45d1843a12fa269c3af07561284269847e8517136c14584fc8af717442bd443f887e0bca587c3f115dd2c361ec83a89617184c06080628c2706fc3094b0981ae033c10a4b07856a1b6254ec1cf15392c1609d813d04292c0e2188452960303fc57fc4310bcd2bf60ed8a7295f7011c0248214955704d45554af98126017a57bca1b0ac206f257ac46b081211b2579c09b01590c5e19c831695e301ec4fd807495df10c42224aed89be112a575c09901dd2ba601d805095cf149c0374a058876281255aca3115690f9e0c583e6831b0634057461982261862572ca1b15c714f40644a6d811e0c142f88a4f14d929461828a5095c30f7c0bd4adf94620ae256ec1d7038917ae15385ea95b706e456cca67154e297a0f0c27503c10e061c0847e8bd7041418e85ea95af06e450845778bba15da56ac087008e085255cc2ff15712b4e18183c4864b0c94196847e81a30dc407140cb81a2032a55dc2c7145500ce0198aba95a3026c07d80de959f14c403d4acd86520b02565c4e708951106220839495930b0c1608325094a0fd423f4a0586022812563c30105e52b1603e85350ad2078a561c4e7088d2b0604d80de957f15c455ec51901912aee22285e515692ae601d8a06956f)) (q (ReplayFast.packedGroup 6 0x7cc0fb8a3d10c12a7e0e38a6894b30b2442a444386fe2a7a005c04114b10016002800b05c10afe17a83291762110c15f4bd5894e11fa06ec02501b92f2e09b808c88870fa42214bc980220c5a5dfcbb1062e13aa5dec3e916e52bae0898aea85bb0dc407b82dc958315245604a2b806e0b4c5154a59855a00dc52c4ba187a60c325ccc5e315dd2a9e0908aa689d713ac5cc4b9d831e133a5bbcb4500e117fe08a85ff16ed019e0928066972f00bc46a4b87831207125c2c33d078110ae25c84b508552c0e1818137010d2ba608981c700fd2a0654089de954f04240bc4a9983e607d40e24a8b8862151a543c4e717a52a0616488f894e72f2c2964a6b970e14b2527c5c90729282626f823a93e303e44a0438f85be0e3a474ca67154e2ba246ac2fd178121fe0928109048e2a1a2a5ca8508fd0e061c080ee87cb10b421583e507f10c8e19583228727040c16ec4e707250ade01783a9075e0c6407882b684a312bc258845081bf07145428a9881bb0bec5e0408589be2fa202ac1b900aa2cb2019c0331372037c06e8033010a277401780710a5a0f1c58789a484770f7c5f4408581ba0b7406f8033010a00bc03885290b2e148429682451712075c57980190072011c0248a6903e6090c1268251042a2c9c262823b0362013c4d283f11632029c0cc408581be00bc03885290b2e021401988e907e22c6418c81d70066037c5de8af3156a020447d81a307be095c5f44547820a139c4fb451784c605f216ec085012e294406f802f006601c42948521003200e416e898d1502269216ec0df005e00cc04280710a4a27e418288e501fe075c53482dd14e608f44b78113172d0c3e04b8a50810b17e404242dd848e29a2042c033010a26320ecc5e90a5e2cb2042c0df01ba00cc042802f00e214b42b483c716660c0c53981c71772269458789f0810b037c01780dd00e214ac2ab80330226021406080ff02a6076414c803301be2a2c01780710a5a0f1c57789f083b3030408981530532033c020813d11aa234c3098b0903b215e2042c0dd010a037c0898033026e269401780710a4a27e429683c7161e0b744bd408581be0374019808485bb2b0416f8bc4810b03fc089802f00e214ac2ab85290b2e14b4122813b027a02140d882dd07e22c640cc80a702aa054c1e5829911a62f7a16ec893112a184a042c13d026e03fc182804102260b5c01780710a52165c29289f900ca018c041801305ba0fc458c8ab5063202144bb843b07b221fc2a542dd810a25aa095c54712dd037601989da810b026c53580dc80670c3c164808511d604ac042830f058e037c4de89bf1132225c5eb843105ba023c069899f00ca0fc40df81c10bce00cc52780f115c226ea16ec98700de149c2d58517061904ae042830f058e226444b8a0901be02144c389bd089a00bc4cf83f100e214b429383c70b5611145b882df085e2f241864127893e0fe2042c0df061e0b1c16e8085059200bc47a80710a5a14a429383c70b2e16ac47383f11632112c5b8831909be0c341e5838917d223ca042c08f01a601940d880d3011e01040178b0300e214b429383c70ad216ac0f181c70112021417c83050256049c18683cb0382157c45f8b0f11212c0e0d8808f008226a445c88bd142206fc0e081c717090c1e17d8b0285bb0b7406f802f060e01c429385ab0a5a0f1c18782c911ce0fc45b8830d05922e745df42dd8082037c017830700e2149c2d5852d078e0c3c1638ba107e22f145878b7105be10bc1868bc91326222444281d705ba27d45ee896497930c3c16380df07a627ac02088c71186075c16e89f517ba25d25d0c0df005e01c429385ab0a56155c29685691742260c4d58bd515112e860208983135a0f4c14c81e5038e2e844fa430781be00bc03885270b560c1c4c88bc917c50c1e18780df005e01c4296852b0a4e15a42ab85ab060a26445f1830717ce0a644f44be7932207940e38a731743044c5d04be3861a297e1e989e8861f037c1878be68a2f0f4c4e0430f81be00bc52f851700e22d4c29383190b560c2c1878a650796137c1c48be317d2269a5f1c0df14be00bc5f14be9821e0eb25f2c98f163f0f4c4f24a5f81be2f9458f88f5135206e45968a110a52071c2908a5f00722bca5f2c5f917c92f9e4de8517133d2f9606f802f163e2f8e28b80710a4e16ac1878bd513052c7e06f802f13222c7c4f483d3061d2f860f981f514d12f7e0e0813d0276157a5eec1130a8d2f6e1d6831916312f661ed837309f52e1e1e38aee95e70c0c096808c81bf037c4954a55897612dc1e140df81be2bcc1648a549677184c06580649413023c0698a0894ab17e446b4a09970e29b22cdc30314a9157e0df82d70c262cec1b4c4b506d1065626f83ac821700a450483f10372166c0ca810b0abd2f5e17d89be86730ce423f4bd587a626b25e9c431088d2c361b984df16192f4601c808895e72bcc49745dd8bba182a5e7c5d50bb616425e6c5d90c0613025c4c305096e12e40eb8b8897970f1c2254bc985f6279a599c04115352bce01a891c85730b5c5794035941200d41f8859716660ae254fc303026e2a7c07740df81be24aa5e3c113158303cc56042dd860a075c5398041026a04c43098247038a004c0c482dc973b0f4c47c439186e20e4206fc0df0b2e16b42cc83c7122e24bc48e8bc505b6) (ReplayFast.packedGroup 6 0x21540f383870ace149c2a480731466244a0fac4c716761de43c484890a1607d2510c14113f7131c1318261049a096c4fd8acf168a1eec3ea875d0f5a122428580b3138212fc510860d03722af25a2cb3b0ef21e24244850b07162eba59dc0a310422bde285838b10a92b3e130824d04b62b1640c87cb01461e021eac4830a160e2c1ea84c0953f207c3c387d381461f4a54cc0b302351dc6051877094eb02cc5be4a6b81461fea52fc45b080d28260d28a08944f289c2604a0983d22cd430180a304fe1eca4fdc7f90f3e028c3b6494381721dfa2e6c0a30f9d147e17e8a9906190ce6139819f043e2bda0a7c4e7079a147a0a5c36b06c6130c19c407f8296053c1e98acf005623e40a08a5f079e0bf403a85250a6201ec03f8be507a628e44e7800907a627044d681df07e215720f0c069117622dc0d889a9031a02d401f80c90a7a286c0e581e100fd07460e882b8887b10f42e6436989760da249fc3cd175a2b2a0ecc1d915dd24f6096817c91a70bf45bb451f94ca2dda07cc0f90a3e237c43dc86d01fe03e44b2887b005625cc03885290b2e14b41e3896911370fc458c844b0632282243dc86d01fe03e44b280f107b621ea43ecb45165921ee4b6887b10fa0bd401b82d5151e0b041fa83f7064e0dd427583ae8a3f147c07c896e89a70dd4269487380e227ec503451f8a3e21b607c810512e1218e5598b728a3f03fc07c89650a3e03c4598451f81f2218c07f80f912ca0f7c07c802b01fe2594078804b10da024403885270a3e24fc4a18035127921b6019896c90c70b244b6443786ea0c9c21b8b388c3f0a140e2444f834a113c517411b84f6187c08d85538aa6161a28fc2fd0a3d216e57785e10bd214c42978a07000201c20c0c18103251fd617e82c916ad1fa626582408fcf1fa43fa85090fcd1fa628385110fd115f6019809487370c141cd4539870e2f4a1d3c1cd0bc217a41e380050afa15ac2d885fd03ca1424544439b87420e6c1d3853887330cbc1cc48558452120c5d7405980b2025a41cc48f03f918861be83be845f02dc06441f7893a032e11781fe80bf0bec0f6404380be01140218b3a80bf017c03081bf019507ce0f981f706fe2db22fdc16b10710dde1b9810f06ed176e0128a5a8b6b0c0c1ed812d14e913362fd8a6684ef29ac5334251839a0bfc562400585f610c42f0857d04a217a42b58531039a17f450381e5173609dc0028ba9099a18822d3c2fb0862094429881cd0bfa281c0f28b9b099209dc5d4862088c70f842ed85a707e501e603c846e83eb2d541c585b482ff190c03ec5070c7d01e623188b910be024442a889b10da234c42d887514ce00ec2968525078e15a4298807d05b62b0c46488631772079403c839d0526044c1ed810f02fd01f60fa81f3153e01f242ac86703ea07cc42a8a6716c614942988873153e2d92231cb9903ea07cc534885f038e118c23088a910ce182429385ab0a4a14c40fa81f710e60bf45b2807f061a00e408983cb16920f125ccc8b9006e22a444e85351122219c5eb8b2d07e2043c1ef81958a5a28ec1e38319032a112a13fc27f0166286a028c2c900a128ee0178a3b0575259e15782ad05ca0ebc198492989ba2a0a48dc2850545241e11384c08b9f173c5da455192ce241c48780f31235153e48480fb125111d606d827b0172046c2a8854f0b7e160c19a84750481241e0808906969700cc0494b4985de008202cc09300b2023230dc1750545090613d82408b9f186c30384be89eb0a0427a43d58b9e0f5230ec66b004110f630e843c944b28940ddc227033e06ea5a0c05b08512c5617182e707892b7e17282ef0755287e178801f038923a601288e89147034c58a423780522b7c53340bd860a01042f8805f00c2228c05e82368333069c0ee4193804e013a001c1990006064a102c47908fa0fe20e1c20f040a070a452c43b114903d607a8a1f16812b865cc8a8893eb034c570443985d210e20edc1db13e915e613d8a1683a307442bc45fd85fe17f2446c12f17b10e7629a888c831b00c40c64399873a0e6256ac1b9004a2cb42ae852900122e92536c2e7078128de2f88a3715a9295e5a4852d0a4e0c641e385ab169511560eb813714790ffe0208a6d011e295a1f1c50908ae11541f183fe953316ac54c85a880a7009c0dc8052969f06e45a7443988722b225d6c3c717592c4e17f8b1297af224445c8bd711612f7e230828f09f92f7600c801300c12f5e1f88ab4979f03fc50f806e977700cc0484ae5914a10bc15f4a998a9214c42ff4393973e14b429583c70b922b0c16f8392947b01045dd49f381662df45b5456f83fa15bc0dd48bf89620f845e740bd817602f404348a5855a0bd456348a381120a3404348a18a6a2282442c02d11a9220617e89f290e3086c5724863838e2f82430c1dd153114d644888970a6a219c596852d0ad2221451e81e70532230a29ac53510be219c29a80330016220459685270b56228c17d8ba11149217e0fa81f3163914d64398535038e225c0fa81f3039a29a445f4535910a225c42f887305fa14d4300807f0a5a149c2b485ab03ca052c18645358a6614d429885270ad216a403981e5029e0c3242fc86310be0bf4430807f0a6216a4438830c90c3217c08a886094e30c144fa8a71011500d61648034947b21540dc889090e30f4c43848618226))) (q (q (ReplayFast.packedGroup 6 0xeba0a6c2d314b902c65b0807281030a241ea80b107720204130826305ce29241bf817702820534102825b0b82012c13c833d08be1dbc3b9838b01f224b222fc0db01d611d43c8838b0f250cf6051833d01f2117c06d80eb12260f34486445f8ffe0e2c496433d8ff6209c13fc0db0166173213cc289016213645ef83b907aa05dc040820504c2096c13c87b10f6e1d643cd87b5043602cc59e853d142a0cda13cc2890162136427e845b07aa05dc040814d040a098c130825b04f21e943e087ef0fc61d8c10d84cb0bba145213cc14d04f2098405883b90512136427e845b08be0f540bb8141010207ac102826304b60694247827f0ed21d7c05c833d05120814130825b0eb602c41dc83d502ee08642a5875684ff13a43de827f044a1eac2a5c423147d09fe13f85158a7a2cf2274c0b3043609fc571448f8f421d543ce80b710e1117e25884b30fc10cf628a85830af10c5625982010b860cda058cb8d07aa020415080b101220a2425b807906061922075c0f9121d02c61ea84b705120a8403c80b10ae609341308263029a02040bb8205062a0cf40758421083e2d34274846e81d70504075845f091e152c05187988a97036c1c587e90ed6161a247c77108bf087424480a308be1dcc1c5850b0b9d117e05184b700f202a424787e904821e3c26384fd08be2a1454b83c0891f16143038b34867b0a2412d824d04c605041508315096e01e4557826101d60b5c24782e308de13a4226845b150a018c21084190c260cf4263854b0ece036c12085890b0e0e143b5c54d020f03e408347678ed62bdc3ff458981b609042c286070b121dec4158761845216f22c4c38b0a1625fa2a5c813106220b43fe88290af206942c48a2e891f11bc22f8a78867b12dc5c2847e862b12dc03c847909fa117c2748bb70eb9046e06d811a816315cc144825b049a0984131814d01020f5424782a102ee07ac10284b700f211bc22d846108be0c54240833d0c921d843b487590ec609e425881a5012213a42a587670eba087428580b116351d8610d8079096e118422f86490902116c22681410a96024402584e90eba02c451387ed0f721ea425881a514ea177c0538a2f0fbe12943f5475d8c260b5c5a6464995f602322a5c4610936105420f83ad149a0bdc1628b7f001e2bcc048433d8902118422d844d0f3a1d6c3e287b10f82132c0d284b10a9629d419e85df0f8628bc20a87be8a9708a426187c288b3013415e433d84f62d7c2604315849a02041ea846f08be11840bb84b700f213dc1e0833d062a152a19ec08107aa05dc237845f078213dc22c84610512096c126826104c6053424782a1096e01e41d68a4d05ee0f9c23f833d170e08522eec279162d15ce144825b04c2053404083d502ee05040f582050ae61d843d187bd171a02cc10d87b70b82012c064853d04fe1f8c22d846e8b830934040846f034602422b9c5dd029a15cc06d8289049a0984131808107aa03ac0bb8141040a1e543f485870a9a03e408385c11221177612d8263029a0f540bb85730166036c0a080a3104e1736265811a8b83139c48945738512096c04083d502ee0814535876e891f05dc1448205091e13f423c84c712ce05042b984730cee193c2c8c0db153115ce322865f0adf029c332448f85ca0bac55144738152029432343d58102024c237846114e102060af8081012503ce07c80f312290eee32b8387814619ba040c46f01020a24126815f0546118425b809709d208c4103807905710af624981f5831e15ba079c0f31211053614481f502be0a8c103814d08c2020c0ee414d870e07d40af8289054608c4102826304c2093412d814d09ee11ba0a6c4fd07760edc1de814d0ef219243ae8775149a133c054818f0efa1e0c54284a5057a0fe20a6c4730f7620640a683d488e7028c3ea87cb0f92142c2b94387851207d40af82a3046a0814130824d04b62a7a0fac261049a096c0fa838708e61f4c40f427f896209fa239c38704c60984126825b08e6123c05987f901461e7a247c235083e108420a85f70282123c40288151036089402680c90a7a17642c88549889a11ba247c5c10b9a1524249848f1065173605187c68b83028c3d6454984360684026856f031e028c3e64473881a173440e438783ea0a24102824d0f0e0e1c2068784870f0934144820504b61db40fa878704c20e1c1a0894308e50e1e3ae83870ef111ce1a0841508421dfc3c1877516f6170419b438781521df20fac289040a098c130824d04b607d45ef84fd089a116c1c3814102ee15243bc875d0f121ddc3c28781043a142c0d2847316891526256822907aa1eec3e7879f14121eca1eac229014620841ea8818870f0a2410281f509fa2f7c1c3427f834a09fa239c47316aa17741fe438794e2024a102c171140507d6126825b03ea0874114877883eb11f41318261049a0a2412d81f502ee0a8c103823114be0e1c2a487750ef2192426c84cf031e1e0c05482050efa11bc15e8a4c8a93152405187f88a93050c05980a3100a208424185490a8a2daa2a4c0c9014a013440b834f10290e1e3dd875d0f9e1e7c3d681a1091207a425684c10c0609fc5c687b283eb131c1318261049a0a2412d81f5054608c45678b450eba1e7c0a489fa83eb0934130826304b60a4c5108ac50362136407584c703ea1f543ae850b1382) (ReplayFast.packedGroup 6 0xac4156826f07d20fe42b7849f094e106c36f86e101ea1ab428589cb0832102459a86870db6180c30581a10bb216842008ae1059509be07986d90e5209bc37047298e9607e407980090eaa1b7c27f850b0dc61b5c3ab87290d0d1d5e0ac81f905e2007c08782550a32071432e8199851e11840cc475581e61d2c0fc872908421a1a394c2ad0eaa26820acc1f902b203cc394826d0dc11d560c782670d591d2e07986dc82b30564394c009055a272c27389c882b309bc0ac807f03f11a6e1db86808cbb006c17583b7010d1466178801f0a3101fe00480f301ea0bc400f807f0c821466049846f04aa2b7203fc51900fd05660fc826f04ce18ec35d856f0e460ab434b818f1346197400482ef055a0bac1af8719069a0f444c081590781197615682af0cba199e24d83308cbb196405387028adf0ac4156856e8c77108439845ff882a1cc22b7c49907f109be13681f981e6002433085ff0c7619bc0fc850f0a1219c43398497166d07e60fc865f0c7607dc33741f98cd218ec33785ff055a0abc32e864503f219c424b83310add07e60fc863b0cde03cc330800905620abc26f85030ce609bc50c849b0add197631d835f0cdd18ee2ff80f30cc20024111850d0a22141c33886690ce62cdc1db84a10cba19941da8a6f0ccd17fe079866100120ac415785ff0c7619bc28386730cda12dc30f463b81e619842ff82b1055e12d4336861f80f213aa303c8a109d517fe00482ef05ca0ebc33883b10a1a0d4433745cf8e5e1ccc27f873087731414397430985de126c4b340f3877203cc177801d04c2093413180ed0cda0bbc17282ad0a9e0c241d743b981e6098412d824d07720a8c11985828b13195405186b687730bc400f861e81e70ee42c482ad00120bbc00e8261049a098c07680f30ce219bc27f86730102173a2c7c24d03890ee62c4823512360bc400f83b9054516262c4841f0842163c00a801b00c205c4031458f8b120934178801f082a108412d81c508de163c0eb80910c51163e23781d70122163c31c45898012096c130846f0bfe05dc0ba85888bff093413182f1003e17042eec4610389174e338866f0a1619a22e7c2ad01e618922e6c2ad0b8b153c1ef80f28a9f21b42a745c18b82171438d84ff0e311716282850b0e71170639a87370a021c5a2c8c6790cd21b142c886508b1f117431645898c5a188c05186248b071adc2b9c6550a97028c336454389420cc222ec2ad0a7906ae158845d035514f60c789a088371b4429e841b01e914f620b84150219147e28f87390a121c6228fc50f0a061c6a28cc50f0a221cd224ac4950e6a144438c4515802a006c2a144e9869e1bfa19bc0b9066d136639b85030e69130e00484950a1a140c1db8736897f05b431f44958a1a143c38b446d8cae143432543b985060712184c1770c790ade25b84d115050a9610b883884a30bc4175845f0462246c23642498de21bcc27f86f483c30ee434d419182721a5a099c1330e5504e6343850d0d2904ce394850d0db5043636886f10a1a1bca07ac7310e5e143436e405b80b61c5203fc64102da1c6202dc7310a161cba029c7330a061cc2004c933001200cc26c400989b20bbc17282b1055e230c463895b13be0bf409989e509d6002452283cb056d002626c8009002a006c1638a8100a6024c030405380a6277c26c8a8100120b1c09c80ff018204cc4f2895b00b61894130810d0c6225d403f811501e904e600a801b15f104ce4ad89df05fa231c461805309b22d9c29385ab0a56155c29289f90a62005400d830902060f3c2ff82c7150225d408f8113026604e45858154823f0bbc12840b581521b4a050cb070da501561e7851e80a72654004c933001201dc24a80910096136400a801b135a2cb42968529048a165c02982c701a6018c0d8805502da056c0b580a1016a0dac20e811f056a000c091c0a70ca5047e3278677053a1b4a05ac2ad055e043c19840a189860dac18c8b1913d101560048077092a024400a8053058e006c4ef84d901a6018c17e88c71186012c017814105de007402a8a830902130c050887b0246047c30940a18c8a19bc11484bf0c1a146406480b3016a2bc202ac00900ee125404889df1382136417e89ad002a014c163801b01a6018c0e08b2d0a52165c29d85250a6214b42b4804b02820a9423c81ff00aa191432f80a70436028458c81e11475015617882e505d6092443d405393be13645cb800989b200bc24a89c1135a256c596808f0a5a14a454088f9048a14845a981b900aa014c00480a70321136615689ce892b0ab424a84d91502273a26cc63309b218e431e841f081e108c31f863b0c52163c30185d916f5136631984170c79125624a82d70c65125600a801b15750846505839484130824108448f822613ea23ac90d01f624d2128c01d01d20954077424384a207340008a0e83ab075421d824303890e3e5208a7b079a139c1c78ac288bf08c42fb4005800a2f4a1dcc6a90a1a1a9a19ec287050a022a0fac0b304ea286a06cc2250b7902ee05d878d04c2096c3ee80a3104902ee19e80bb04b6209205dc359046a02ec10c880b0e9608445b740bb8176210420a8846817720f405d880b0842211a05dc495031e02ec02581f50342210c20688468177125411a834d01b220fc05d88010ba607f428d85c4867b05c43a5427986e6)) (q (ReplayFast.packedGroup 6 0xedc26384db06be1084100819b04ea0a9434586fd0c9e1bdc14d86c2854b0ad4348871d0ca61c1c363829b843e068405b81eb0629080634486e50dd6193437386c10dda087c0d0848d016e12cc18881eb04e228020b4c14700fe06640b4414780120ac4157841d0932102c1af841500a61bfc34986550e4e0d1c50c821f0962068438486c9062202dc0f582710402170c19a4095816a0164004807f012a051c1a883b700a60d6c20a81dc84e722fc37641dd8dea1c9415a8704828f002428783f30d42108400483f30d1e087c0cf81df081a105420f87130e221ba40fc835916f219442ef85651765025605a80590012143c04a83f30d4219e4210868f03be00241f9851f05620abc206841f0e261ba425881f906b2126c3288a190166013436281eb0671025605a809500b2002415882af00a61a9433e8351068e09cc37f87090966077438f841d09321a4c1af8a19043e067c0ef86550d92051c0f581f50535077603f82b502d30d6c3774095816a016403f801f002a006c00e835b012a198c20a861d056a0d443324095816a01641ad801b05d602340b481dd084202520eec0930c6502561a8807f012a18d415a84150c7102561ad801500360a9404a419b8cf60ad433b416982da18ac0b68627016a01641ad816902da0504319862301661084314804d033e077c2a0411d8dda1044344405980121434149801b05d619bc07a8495024e130c02c86cb09b62f7c04684bf012618fa02cc4c300120a4c286811d08da002402c829308de03d202cc49502d2049c14980f505d6118402c863e823b132c0f582930012143424a81270756130c33f827501ea08840a380b30746156c03bc07708b6118409981a503c101de0cd80090562101c09981a503c20a3c0ee8077023a154c11f43ab89660ed438543a380121434261867f04ea161450b42a586be018a0fcc07f00120fcc37c841503ef0ad438841998e3e0ad437f40b5816a07dc004850d052601fc24a81f9054a1c04052846d0332129c39082b506ba0432152c2ad055e12a419841f980120f6424a40b581e2002428781f9016a04e41af86b301521be20fcc50d0526125435c80a3015211b41a98700827311cc35880a30c9d03ce37f80a90d6d02d61a8830880ff0024079807f016a0eac1d181f9045a0a941a88138854b00240fc82a500fe0e8c28186bb0762028c32c43b1816a00241d581f901e60d7c11642a580fe02d41d180f30d5a028c054864b06b21b4a116c51f0dc61b8428086d683f30eac05a80f3001207e41d8822d0549106e20d86dc845b01e420d822c87630f640fc43ab876202d403f80f105de0b9424b84d1056e13bc0f8807907b20eac1ac8588892702a438143b180fe03c405a81f905de0b941d7835107610fce398850f0e290e8e0fb80b48647128c15b426f87e62a9205ac07f01e203cc00480b506461b7c37084ff0a161b8c13786d687430d4c325432380fe03c400480b5092a049c137c2170b99094e178801f0bb9085e177801d076e03a2093c4d90a1a141c39c40b580fe03c400482ef055a007409380b503e2128c12980ed056e085c2e283f2842f03cc00481f109460adc37185050dae007403f80f105de094c07685cc82e705cc3184159896e134403c8a82816b01fc07982ad055e056435680b50152150c36940b5801203cc03f822d042e1b8c28286d7073e02d2116c0790db9085e26884b71506128405a415980120ac415682af0a22141c0ac84a106620e7c1f98715096e134403c832282b305640fcc07f055a153c03f80f105de007459f415980fe0bbc17280f107560ac415682af003a13b409c84b7076e286427580e900f221e433e80db0d9104e638280a90d79049e03f80f300121b7c0ac8139073e1c04093800900fe03cc36f8159073e1c040fc81ff814a195a0fcc4a3033308b40ff4139855a0abc2a1807f04d204e20acc3f30e2e12dc26884a500f22a0c25084a302731c04093c0a90d7101fe03f826703f101fe137815903f203cc00482b1055e049c1f48217074603d424a83a1095601fc39a86b909b2286428c865d055a066429e813883330bc400f819880ff085c1d181f9001201fc1374199833207121d1c21704de05640fc80090746124c28dc715094b14443974493801209bc10b81f902b20e8c1f984b708bb0ac4157861e87e70fcc38d85070e2d0fce28885090e6d085e1f9821688371ccc284871487e712d40ac81f905620ab4157810f0c0d0a9625a82b1055e13aa10bc12704de0a9435d8217092618ec34b818f0e62103439583e107e6175c190c51b03f90a96093826f02b207e4004850f06420a9420d845d0d65106e09381f908ba146431642a58916143c1c286b70e2a0d1c0c783a10e120a9437f83110b7215c2190c26f0012143c0ac81f906421adc38a83a10dfe0fb6053835f0ca90c86093848b04de00242878159070a07e415689cb09c21084342868f03d20e841a3868b0d1a12cc18883210b6e16ec28e851b07da0a92093c26f02b207e400481270835048e09186fa824f0ac415683a3094a049c38885110e41129615882af096a15bc30f871e883709bc0fc800908361c8c287871f0e22146431c441b82b207e4079800905de0b9415882ad07f215bc25280f50752106c31f851982da146220dc00904de15bc0fc807f8a1a01fa137c0f30012) (ReplayFast.packedGroup 6 0xb1c02c82350166105405a807f00ee0d642fb81dc80ef016411a80b3016a01dc2fb865a80ef016411a80b31236105405a8421081a025403b85f70e4902562fb869880ef086c02682bd033e0684351405980a6016435680770dba105420681070db21b6c325821b012a108434381a108b102560298077012a0bbc17286d106aa0ea4075409580ee014c02c86ad00a60d44369835f014e192a03bc05300121b7c28586d700b21ab405a86e3076a0edc36a867500a61b7c19b85c30c1a2cd202cc0b500a61b8c25b800905620abc0f880590dbe142c36b82670cc202545418a19098e1afc06586d5076e19d403b82410172050c2c2864b0b7e0d4c19986d281970abc15880b500a61b8c04a8a1900b21b7c004850b0dae099c33083bd069219d403b81430c95025602980590dbe002428586d704ce198403f84a9094e1b4c36c82b5021a0d7407a405980a61b7403f8415083e025402c86d88167014c17782e5019603a405986d70dba041c325811b0cc20ebc1c58421083e145434386d1009a23ca02cc0590da5046e02980cb01d2043c0754107882a1b6403f83590da60ad41b086d081d71b7420a86d900fe03ac36982b5083e1b42059c05301d202cc074805301960d440b986610da603d6052864a81d30f7407440f381e6191c32f80a50d6103ce09c8665014e1912074c0e904c2032c184824d082a02d4178801f038a107c03f8b8d03b903ae15682af0ccd03a6065826104b60c24079866c81970024065850b00a603a41ee86d6816705b43184077803a0bbc07780530cea1afc26580090a161b5c330824101b616142c3854d020e0e3436983a104f607ac05a80530dc6002407a80b300ee2d72074c0090196142c0a0801f002a006c00e80e901e203ac2e08ba30512057c102824d0d8a132c2c840eb8012142c074814102c605dc0ba86270c4609fc126862e81d303a40b781770c4903a600f801500360074334816b1745032e02986df04b6014c36f86b9033603a4065865681d31c5c02986df05de0b9400e815d02ce19fc074866f075e0e2c12686cb01b603aa065c63f02d60e1a05ac053001213c405a85c1019613fc36f811b0322066e0bb863e8323002427f819105061ae4151824f04660eea0c8c00909fe1ae426484af05e20bbc00f801d0d9609f4130866f01da064434a8231123607120c8c1e90432066c353819f03220a8c143867f0482036c2c289650ab6050c05480b90cae1c041a1870a8337246c0c8c2330146195a08dc0b500a6002406584ff0dbe13c42e082f1003e08ac08d891b0496071208dc00909fe05040b1817502de19fc32b866f0166046c12586ca8237132408d4169814a19c2065c0530dc2096c06541518ce21c0c052865882670bc41778213050624a2065c0b50e6a014c370800909e2173c2e086bb043a032c11884110e56106439185bd0c06176422786a9050a246c30d816f0cb2028c33840cb8d2e02d435d80cb0d2e1c8c0c78735091208742de856d0c09032e0658703016a1cd435d8489043a07a400484f10b9e1704204872b034212bc1a9833f098219643868603016e176450d84f30801032e06586ba824705dc15140cb80a61b8405482610ce102d627880b5019607c409940cb8012032c09183510dfe0fb435b41238e62140438a40cb883e1054065872309e201fc17782eb0de60ad4381815102d1032e20a8079016a13c4004850101961c44099835f082a1ad41a881228197107c004850109e20bbc17580cb028e054437c816986820efa0a8c079016a13c4099835f06a21ac40a8818f02d105461a8815102d3108434541518c9e005400d81b1009a018c47341478dd20d4437240cb8012140403c80b509e201fc15a86e9081a1084376868902661abc06583470dcd032e0c7821900fe0ad424584c906220c840654133896a0bc4177849d024f2a0c12584dc81970f84257847703d207ac357824b0d8102d6278805300fe002411683510dba1b4c20a835b0db2016615a86d080a701fc004829300b213c4281822d024e014c1ad8351082a1bcc38182b50e45016602c8739001202d414987350446032c3918485028e2f34099414780b21ce400480b5092a0a4c39a822301961c8c0a3810d068a1c3424284ad076e0a2c34086cd04ea07ac05c8575001203d40a884230321051e39a807f056a1c0c2de8603142a0edc3408337067e1c32099c0f5089a118422d81e10266069451740cb8196002414980b500b21ce407a84950e6a088c0a3819102a22f7c1db84db076a1a04366870d04ea07ac05c83148197002414980b500b203d420481330e6a088c065814703220544086807f03c2077c0b481bd0a92159430785610bb20ff423884c082d30b244dc415181ea06840cf8133035607820a3c009083203d2065c0b500120a4c20b80f4816b01642ff805900fe002439180b501960fca05ac0590e4601fc05a871901970d6c37982b506a21c0a05ac0590e721034395872300fe0ac41578421083e1a5c37982b50e060d6424d86591432054436681a1096209c40f583590cb2088402683410e1a02dc4ff822e812b126c065405980120ac428780b500b202540a3851f07e611945ef84150e2611e438884210d1e087c0d0841f0dd207e41ac8651009a0af406586b2828f025405a805900fe0d440a3816906b606ac0ee834717be)))) (q (q (q (ReplayFast.packedGroup 6 0x5ac1728177075e05c403e82ad055e007407a849d066200740a840f58ce201f435d8309092502a600480f500f2225c054839d05321b7207ac00900fa041c24b810d009a005400d82b70ade098c08e84210afa018c1ac835f01e90476004807d04c6106c08dc3510285041e03e80b50196014a07ac107012a02ee28481dc8153080c10582a280fb01f405480bb016902e6339866f0a0e198203ec0a900fa047c091407d81ea047407a804d00fa05c404b804c80fb01f405c84a1055a0abc1988369017202a4004845d027e1cca07ac07d0172046c25082ad055e056407a804c824709bc004411b80fa02e425082b1055e046c15684eb0661047e03e81270171046e03e80b909420ab4157815900f2098c08d40f589722d041b440b9815202d203ec0a9016a043405481dd00fa02e413180a08173141c00440a982c603d405480b9009a014c08f82890245059e52c88a882c702a405c805a823f014c118842c81730ab415780b9023e03d405481438332043205cc0b9052602a408dc173001102e625b84d1026602a408d80b90d6d04ce15882af02e9046e054872e817303d4054810d0172046c0cc40b9843a11ec054800904c602e207ac0a9096e01340a184d1026603d410586b702c61b7410282650ae5058e0a180a9052604cc44b800902e60a641ee839c81730ab41578173076e0ed433a86d50172121c3698159873e0cc206dc01d009a05dc1448261049a081433882170d9a196406d869a80b7016c0044143803a1cc4054c0a90103020402640a980f204340298a13056e046c099848100fa028411180a90df61a7c237844d08b61bf40d28bcd145d02a608682b5033602a41368142828f2c642f28bc48287199415a866a8267127c15b410d8dde01e40a1810d028e0564099805282b304340a186d10dd2059c37841478da21ba437a85090011050e1318142821b04343774143803a1bca086c10d02861bc4004801d0de602ec237842908b61bd428382630da1050e34483cb082a0d1c0a386eb0dce1244188801d0de612d403c82b1055e125c23f84d50d8207ac26384150dd611bc226840d04e504760268177012d043608684210de10436208804d003a1bcc05d86eb021a1b440bb825108dd0436242801d0de600240d8811d0446141c26086f50c06284c2ec869d034a152451740bb893e058a03ec0bb0e01013631e8143021a01f431a863d00f2013425082b702de05fc004410d86a2043205dc6f1056a1c8203ec31900fe06440a1815906be01f405d41598322050c0cf834702b201f418c816f00fe002431c81dd056a141c3784159876a050a03ec16f001201f431e804d093e05620cfc191063218f40a1810d06cd06460a1835b06ba06420cdc49f09461ad20c8c04d032202a4053826d0c89064602681910d72195c052826b0cdd06460b780090a0e064431e8079009a191c191865a83230134052862504d618b20bac1f1094611fa0b3c5110011050e0a1800882c70ac415683f88287050c0b3863102c618da0b9c51b0db9059e026849702ce18da0b7c1430c61059e0a18631009a142431e815982b2190a0b1c5110c7d057601989268287098c026413f87721c52099c497056d049e15682af023f0e7c2a1411b89420ada086c07f082a0d6c05d40f585620abc0f88bd481db00cc4e940eb8452088436f405380a6007437040b5803a02d439c40e98a0213d200ec4df003902ce0e0855e80ef00ac2a3405988562aa2026c641003b01640048077009a02cc17782e5003a09842e983af049a03b42a8404d809a0d7405a80b300b203a4075865b02260984126811f0ce6036c36740eb81d2044c07a8059016609841ea824d023e188c31780db0c4903a607a8059016603ac086821701d2093c50f410d809a03d403b8059016602d439b8683050e0a8c118822b0d321af420b84cf031e1c92075c059016602d403f80eb0d060a1c1048033027d03ae07a8059016603aa07ac04d00b202cc05a873301ea1adc125825d0d9219b410b835d0caa036c1db867c81b7050c06d896481eb013407a835d0ca903d602680a709d101360268059016a1ccc14480b3054608cc11586550d6e09842a5404d80ee016405980b500fe01e4026823108be104448d82a30e6e1cb43558287050604cc2568483034a1a0c367841903ba12a435e821d13e603d2026c05901660134075c2f1003e163c074c5f7040e11840f783d50cb901360268059016602d407486bd01d61aac48d82330cb60984051867281d702d403b86990e6e120c02c80b3033e03ac11982a3044e12b414382830d061b3c1a4870f120e02e45be860e81d7005400d8063012e190a074c07900b202cc11584a70219013603c807700b202cc05a807f001203a439b81dd0e4a092434c80eb12361aac02686bd0952043609982a2809b063c02680f586a6196a026c761009a2892075c7250e6e1a64119822b0cb61af43b0804d031e182c2148563035606ec35540e980b202cc03b80810bee08ac31f86290c722e7431640bb8c7218cc15a863480ef016411a80b3016a01dc2fb8732812b07dc37c407780b202cc05a8077012a032c05d836106aa196c0538704819708d42fb409580b208d404a841f019501de02c8235058e01dc04a80cb882a01e425a8059016a01fc17882ef03ba1af424d8126812b016405985f680ef) (ReplayFast.packedGroup 6 0x172422589c705be076c1f889ae840b139c051420381a602cc45140a384c61e5c3f980a304b620ba0ffc4e10c1203e429687650fca15a428787d703ca079c0af824d039608943d387d103fe08fa0fcc5fb0fe507de4e089e91266277c0fc81f6834322cc0d041f98bf2256c51c804b05fa2794015810515222e0429685250a5214ac43f83c713f214ec2e4897503f208061b8809b15a20de41ca80ad015e15e410d81ff8b0a14fc59e41f986320e242918a4a83ef27a44ef81f70bf2034c1ee89e51266230c4ad88c7139e00ac30488d50a520b1c2cb81bb13d622340d58319163226b20d5c36b06c6131419d81ab08062abc10a8613002618420fbc9e9070a066c4e781f587e226b20f8c2a1053e08520d0c1a113c507be43f847483d700b403a41e1863a25720cac19516cd077e2b485cb0a6206820eecab916462a220edc105156a0c7422041d9947224b20e8c00f153507160518822837b031456a419188d206442c641bb848606c40e6885b07d2109c1fd83070bda17cc29385370c0100162d880050b5100561f88014800b00142b485cb0b4d068621881cd05fe216c1218a070bfa2c4c5cd845303422dec01e82810aed06be0178a7300e105fe0bf81af0a22142442741af82fe20ec2828836835b0c1451b410d86fa04320acc37d02b10136169804c835712ec3ae414b86ca052a0d4c22103e903ee07c80fa834b24ac1e6892c833f00244c640fb925a03ec485419b93ca24cc55a89ce83331f943f885110fad0646148828d08d505fe42688490a0e20d20bbc59b061d05d61e688f882e70f4c0b24167879e059a02ac055121505c609389e482df2ad44ae416d8c3207920b5c4d5070104be09784fa82d3184c15c415785320f440ab416782062e7c296852b0ad2155c0b2c2991519039e1368516802f005c0734163821e0a7c0be415987ba13dc569415185a20f7453682c282870a440ed40cd81aa033450e413f80562dda09cc03705aa2e2417a830505820b0c19783f5086d04ce0328bdd01ae033c0ea8403155e185a093c3d311a5048e5218008823f00b408ec3cd11a5046e01688d280a70f3418685ab127e0e3c1f48052821b0b9c1bd8ab3151d041e192814a81eb0f3c00440f386062f2a075c305014b0bd403fc373017501f602080a4801303ac4c98983122e261c03e807f11c628e44c58b670a52165c2968569078e00bc16b8009128a024c46983cb13220fc458c844b0632137c1d689950a1e079c0f281b1038e2f7412a8a6881d7245c4c3807d00fe238c51c898b16ce149c2d585250a6214b42e585690012251417e8887110607345038b1315122e6c0f2803f007a09d42bf85df07c6265206cc301016901f603e898e801301fc47188890a6a00cc4c5803705aa0364182807d131e0bd42fa82c107ee0fd4193839b0732002206dca5700e501f64c88917005601f206cc07f11c600cc4c582d51322245c4c980d9131e17d44c183e903b103664c9899100be2652065c09b022628d2004c00909a502ee0048a768173002450240b780122b1a05ac009087d02a600482f28043002401040a5836206fc0e081e315562ada02fca870bc6017a050cb05147902560e68b2e8103184c0e8407f9306009c444853500fe0b244c58917165a14b41e3899100fa263c17a8b7306520fa41fb83f516e2112c1ba8b2916ed01fe4c189870372009c0258b21128a245c04b8ad914222f040e382f917a101f60a7899480db2bbc4c8405d8212091c518405b86e201b2029c31916fd014600481a9035a0082026c499065a2dfa022c02b01f201d200fc0690a720b8200ec045035d005621883a70889002603f8009002a014a00dc02900a1005600e80150012006c39a8355001203d200dc009002a12f403e801b08460d5c34b8659082e1c8c06c86030bb2103c5bd872a803712f400f801506a20d3c03e40158012005406d801a803f002402d401b803e002400d805a803f0054004801d0e060a2402680cb040a05ac0b486588037020400ac0b50013005400f801b0012098c20d4015802a107c00f801b0012098c137401f802a006c02e809501420d741a7825f06b6002405c801f014a141c0ff40a5814a196a050c05d002a0d741a7825f0c961b4c1ad80eb068a1b5405b825f090e1b7a04ac26b00bb09b400a835d069e03ca00fc7050e02141c369401b803611bc12b82528037134400a801b092e13bc136835506b62b7a00dc009096e13440998015009a006c02e826304da05cc3368b690271006e01980910099005605080a907ba01f424b84b501762a0c0868015150202a403e810d009a0bbc1758621078a0d040af841b082a025200ac07d002a006c08380630842107400f811b00f9007e03e80150036041c031842105e20bac2098467009a02a40478497096a02ec54184d5003e0abc0df8009083607bc06f410781a602a205dc0a900fa04340268167011e034c03c820d04160bc400a801b05d6018c209846710c10286050807d01ea125c05484b5021a134415b813302ce034c03c8582814301f407a8497015204340268015003605ac0b2816d0012028420e841500c6106c0b382b6814302a4026816d02b6059403e80f5092e0434177801500360bac083806302ce0adc1e24095812a02ec050410780fa043417782eb08420f041a0819881eb014c17780a9009a)) (q (ReplayFast.packedGroup 6 0x299c29285311102071c44c8012811f023c4dd40af86520bd45648bc910c5028e0e3801386520bd45d88b7305a20fdc160801100260c5c06f84d510c502765de8276811f23ac4908025137a053c4e0407b879e03145e7407980be24ca034c11313f9010e01e8a39007f01a4021803e80d3010c495404d8896111c1f482df14fe0b12021c04d008611ba029c16112a9010e029803d0bf20b5401b82b3009a01e40258301023a034c1ee8369021a04bc02180690c12269c4aa89e5005614a444283e710fe06ac29d82cd020e03ec4b883190b4613dc310809b0c1a0f141a080af166a056c0af87e70fb101a61ee82d501a60da4086812f0bf201a4051895a80d3034c1ee836900960bf45c98b8100560414548887f03561494294852b12ea0c644fc853b0b920802029c9d9007a276c16a80a313bd00fe01e82d51266014c497403d8bf200fc01e89b6807f00f449080d9007a0f7c087899f02de26f201ec03d011e00fc094403d825604a402680790282012c01e8069124a253c4d0889f005a2cb4442811b0a4a14a416383cb01a60b3429889f90a761694446854503560c6443f896d01f2026c05780ad03f602740644069807a271a01fc3df01a6013403c810f13ea060c14f88a305ae080c05f8a3e807b0a9c026812900f2050402580d307be21fc01e892f1352255c45e88bb116e25cc034802f00e20b5c07c809b0a4a14a429889f90a76165c44681ab06320aec05780ad031a063c0fd809d007e284406481cb13fd00f6094887f07be034c08780b3009a01e40a0804b02da242c435886910ca240c48e82d705fa0fc404d8933021214cc2b385ab061a22340d583191632051c2cc859305be10cc21a83c70896139428781e703ca06dc0d981cb02fa045c01e807a82fb15fc18a831308ed05b60178071032a1494294852707e20fbc29889f90a7616ac4a4896916b203e404d82b5015e02b410d809d157e07f2059c12913b60f7c069804d00f20b5c1b4888d03560c6449580b316cd04a62fc80d981b204a44e4414b81da1822094c0d9124a03644a7812901b20bf45c889ce81b3052c49680d90255058603885250a6214b42e58569115e06844f040d9805e04a40a5844d12aa278417e807116ee034c294859701b1052e0b0814b025105860b0812912ae05744ad416381da01c20b0c1291726066c0fa89e8829724bc4818933123a0bf41f8893e825711bc026411d823a27a2094c9c7125627644ef89db005e139c5b38a5b0a560b7c2e481da81db14b40ef8524816714a42cb8afc809b02cc51c81f701da01340598a2b023b24bc4ab89a9023e2782076c04d13b502ee16d830c809b02cc51c804d133e013449080b3145607dc05d804d005a253408e89ba817701344dc4053806e24b4433886b00be014c1ff8930809b07dc05d80b305a628ac02681d900a7014c17e8902817702cc51c82d3145601340fb80bb134e252417e8052817700b40a78b2d0a4a14c429685cb0ad228e41698a2b01a622d445788b112aa068417e83dd060210ec1f38107021a13dc1e28ae908d5028e0928a91063214b45bf83c707d22b2a026c1f70166034c169804d0f16028c16984e7108a09b413481c50fb50136059804d014728e44ec404d83ee139c02683dd01a6028c13687508147028c0c1404d83ee02cc27382b300960b3c2ce85a50b02151402680ed04da139c51c80d30096028c05d81410fca1d943eb8161052e2eac3d340ed87ba212a026c1f7016628e427380d3009603b413683cb1472034c05d8a39014606643eb8257009a0a543e88a2909dd03b63cb80bb0fe607e40ad8297167a200a05dc10503dd02ce05989bd016626dc0598921006603b40fb80b3129a00bc46983cb079a26ec4cf83f1016f043c0ca40b38166272c059892f016600cc07688b903ee255c4d48b2d0236047c2968525079627842b48531021e02dc4f381cd02da2c4a05bc87f021e22f405b80f90e8502de180888d021e0dcc1e582d701a621fc0d580bb01f20e943f9812b0a1e057c3eb40b38166249407680b303ee04a416b81bb01a6012c44e889f1342273408d811f08760f2c4e4810f111a21fc0a580b6825317e44a741099482165444d40b382c603b40fb82d701a600cc481886510d6219c48e82fd002a0fc4498893f125a0f7c1808373111a10ec05d81ab074a0cac095812901660f94262810882c707dc0768b670a52165c29683c702ba00cc0b18955113625220b1c2d701a603b401781f711a60f2c1b481bb16ce14a42cb852d078e057402580d9021e226c44889ab06e621fc44683010176052e0d583a501f21d0c0ff87f281b30b5c1e5836905ee269c45889e301b22c6418c81ab0296062c0ea415d805e053a092c10509ce2a4403b852b05be293a076c0ed13710426201819081db049408480ed12bd0426092815d021217e44a8810f07be058c0ca416f87e20652084c12502ba07dc08485f912a225744a089f103c2139c1b882111521042606981f7021205bc019808f13a20814553416f92a205bc0b1c3f1129505760ae8904824b276c092892a82570b5c11d832b021e0f7413c82e306e6034c0b18bb70782184c1a083e4824b07dc1ee80d300960824087812510fe03e40ff8742824b00ac0518a5b02fa0b7c0898125025508260fb820909ce2762104c609005614b42958a5b078e) (ReplayFast.packedGroup 6 0x6c09c830500822cb4296852b0ad2155c07f8b1f006b05944f24031803e004c02180090036001451c8954804f007c00980430012006c0138012803f004c0218009147224b41e78005120614d400080410b5e0b544358b3308aa044c09d890b0c2603dc1b88a5d018205545608554800b004c00f8a3913c224bc17e8004803f00c4012801f0036269c012801f0062006c01681708063009417e8013006e0b4c0ec8b8f0b5629ec5208101009a139c4994027947226ea012c01300860022011c0131472278200fca39002500060098a3900020e0c49680130086002458f887d134d00060008013008600244f3801b1261000600082fb000b004c021812280032474000801305aa010c07a800900160104490886b125e2a2457085ab0b6216cc1f48a7b00ae15a42ac8a8f16fe0b8c17383190722242c03e824714ba03040808031015a2bac0aa4001800225544f18001115e22cc4f089bb029624b2000c001002600fc00440018002256417e8a43126100061e78005137a255c54485ab0b52149c2988a0700022cac497400585f600145218902800b0f3c54482fb14862484432805f0009006e5cf85270b560f3c18682d905b6004c01b8b9f0206295a009c01b004a23bc012801f0026008c47982f505f201fa011c02502ea009401c801f05fa236c0098027025a04140e88022804f009401c801f05fa236c17c82d9012e238c5cf81030a4a008c4fc800f1606021c5e388de8047007c16d82d90072036c01a401f8026009400f88a511e5007e0128175170200e2009c01f0036004c01c8035004a214c42b88f70296236a00fc01f05f601a200fc053007200940348023003e03c40828b3111e5007e01a803900362bfc21880730a5a0f1c223848b0a4a02c4163802510ae214c15f88f3003e138c15582a90baa167c166402380a60f2c01c8035004a03d447982f506e60ca401385ef004603c416082c7016101a601288f680a700945e1813f0073009446b402786520bd4181837307b22ec42f78b3909be03c421789f6804b009400d8013006a009c01c8069120624c401d8ab903ba10c404a8533058e290415f81a5126500e6012830300d221ac4338039125a0bd405a80ae80730094013893100f200d2013c02706e60c0454a8068804f009400d8013006a009c481892d012200ec17e803907ba24cc0d284e703da1d3c2d485ad0a6214841d9891d022606e40c980c101cd00e600d801312060bf401d8917171e16b42908b8b1239009e012806910d6219c496802702b20f7409682d106020f9c54d8107003207540664027806a006c0098025122e03d44998299123a06e40f385670ad229042d880bb1585009601a802500e214b41e38069004e00e417a8b7306520fa45768bb08073006c0098039006a009403885250a62014c0a789eb1572256a013c035004a01c429683c700d20b4457280250072009c0cf807b02e2255203dc035079e0e4c469895a804f006c00980390122009403885290a421494298852d0ad201ec4aa8027134d01ee00d8013012200d401280710a52148429285310a5a15a40a7895b004e26b201cc0690036004c01a802500e214b42b48039010a067c03d89ab172a0a644f5407b8036004c01a8069007202140cf82d1004a01c42968569078e2b9404481c714e2044c03d89e5134e0a645ca408585a2299c29683c7010a2b940ac812d07ba29540128089038e2bcc007804901462b2404782e7025e2c9a051c8b1029e230a047c019001e0b4421c810707ea144a044c02515ae269c0a789ac810b0b444d58ad7038e2bcc007808513c60bd45664085804a053c4f54039860600d400d801314ce149c2d585290a4214b42e583c700d20bec21880dd04ee2a2416383e907960afc04281c7011e025c00480f50112269c01c8b8a811f1134181812d15e6003c16182c502a22c541a084f108a20fec2378424810b2b5c042402783722e541498026810b09dc533852d078e2f4c24585cb0ad20c1c0f181b508c62de2034c01b002600d449289a114ce06e429685250a5215a42988521172a0a4c042800900d20244013894e810b0a644e7406994ce14b42b48b95052614a42908ad7038e06e40128af30072064c06083dd127a273c0a7810f1391009e01382fd0076288c0c088d2806b23d400d8013125e26a401a89cb117a22e40518ad6806b006c4978a670a56155c4d4803513ce27844e58085058e023c4ab81d7017e002407a806914e102fe0eb83e7117a22e41ee8af302b20064024810703aa2c9a047c92f023e27a2042c01b002624bc53385290a4226a401a89e715b62d3c01c817712ad00d64f0892f05f62e041e689e88037021401a801b0012235c017812711f10216042808f00360f6c08788d702de239a047c01b11e6021400d88d702ba23e2042c01b11e900d605f801b810a023c04282fd05920f7401a8bbb00360c2c06085a90a62288c089810f02f500d6042802905920bf4064803517822472064c7f516ea0c744f04085810a00cc1648009120629f457340858192034c1ef8029059200cc4818bc116a6299418c808481a700cc4aa803300520b2418e8a47079a256a064c03312ad02fe01988da8167069c324409d895e12c422b408f8012031400d401391d626dc04e801301d6023a04ec08f137a248404e89be802725340478921112e))) (q (q (ReplayFast.packedGroup 6 0x20c05e802900c1001600180411496033c0a6841d05a6033c19d83668007000400980010006043c0048043004e28e401183930009000e000803b0012055400f8b670a5a0f1c122802507e22e0c587802f008a06c40df855d000606140ea8b09014e1cf420c873e808b0b5c099402d805a041a01fc0191639005600a8109010a05840a7843100ee01fa00ac001002a021401f80c906e20584033812d034608f4071403f8002058400a837f00ba019a016c12b010a049c226803f024605f402180570252039c596852d0a520f1c29d8aef07d203fc01681b1037e070450681c7014100b6094804301ce00cc08d80ff006e0b5c1628319155a0b8c016817d0246010403180c1019e035c1ac80ad153a10a40228099011a0144555403f8002008a01dc09300860242006c37d09ae02a2000c0010161001e03c80d28003013c015800100ca02d40cf80ff00ea14b41e3811d161e04fa000c13f00ca0034015800715221494298800115720252003c04b001a013c04e809515221494298852d0ad207345898393000e0a740f2400d80de028c006804f14722dcc1f4803b02122c0403e403b85ea0b4419482c100222dcc1fb83f507d2013c006802b0076023c029805f009a00fc17f80ff15e2044c08a80af176205ac06d408f85ea0ca4160801114ce14b41e38245032e023c0528431161a1122052c00d02b22efa047c00d030605bc076889680df049c19482f5030222e41688b7305820fd40088bbe809f0194015804f007621cc04a4065801a02ea027c043017101160738129024e1824294853b020e10c407f85e707d200cc08d80370056036454983191541007612a84430221003609f80a500ca02c4015800d0086023c15980450a5a149429483c70ad227e429080b900de02d407e80d1007605d404a808915a22b6c0dc801d025e013c0f381c903521672052c0bf011f21fc032401d803a1332032c19f027e02c4032806e80e303d40ad406f801a0c0405280a280cf019c0a7406b887a0542033c07d010a0e4c03f402988322d42006c11d001a04fa00ec2db1585003600e80b100de0504014804b02da05d4038852b0b920034051831d156a17ac08280f7024a0fbc1f5808e801b00a404a80710a4a27e4298852d0ad214a40ba816d054e00ec0358067001a21fc05b80f9017e0674085823711d22e9c1f580c3018e04640c340b787ba051415a80b6828b2e0c05a406f803a02c4014803b033e0254062806f0a521484027813b837202d207bc4e71501023e1cb839502a20dbc1b6857a803b02e408e80b1003a04fc021819f014601961c98088803b02c4021819f00862d2c03780ff0a5a14ac2b48557012a05cc047837307b2022416b82991772079c0e381b100ca2f74060801d02a6123c584401d880a007207ac0f705ba171c0ab40ab9622270204ec15f01ea05940b3814b0275001e07f802b039a0bfc3048873028a14a4003809d0a7602ac0f4814a828b17b42f985cb0a4e15ac5a1814500e5026e07b810302b901ee06d81eb02b901e60168a8a800301ec03c800102c6053a033c0990136019c05f4001800221620c1c00110a1060600088cc82fb0004465417b800224e20bbc001126d05d600088aa82e7000445441718002266a0b7c001119d05b600088a682cf000444541658002223a0b0c00111b1057e000891882bb0004486415b800224ea0acc00111a10556000887682a300041eb414f800223f20a3c001136104fe00089da827700044cc413980022712097c001059504ae00089c28253000449a4127800227b2091c0011191047e00089d2823b00044e3411b8002274208bc00113ad043e0008950821b00044ea4109800223fa083c00113dd03d6000898881d700044ce40e78002265a06fc00112f10376000897a81b700044b540d9800225da069c00112f9032600088e0817f00044b740bb8002277205cc00111e102d600089a48163000449540a38002276204ac0011371023e00088ac811300044ef4085800223ea03fc001120101f600088e480f70004476407980022172034c0011369017e000898480af00044d740558002247a029c001136501360008892807f000444a403d8002249a01cc001124500c6000886e805f00044b040278002251a012c0011295008e000895c803f000443a401b8002254a00ac00111b9004e0008904801300044af400592c6000600280010066255c0128001001200bc002812713d10026002892e800300044e58005800a00940098033001225241f8895b165a149c2d5852d078e2dc45d04013804a000400280150012006c009804113422cb4296852b0ad2155c18180ff02e6273a00dc001129d005600089b68013001417e8015005e2ddc00980430012049c07a8b670a52165c29683c7135a230446283f1178a2c640d78433086a0c6c18f8614802b001401580050026010c0008009024e273a002c01300860024002801b0066000417b892d1206015405c8014800b0094002801b00662d2c48e892112060bf41ec893305322e841e985ab0e8e1654130826317b50056000893112422474492886500660054481401b80022492002c013007a00060098001000a007c00d8957008226f4021802300120c040b389e88047008c00dc013008614d40008009003e006c0188139134e004c01880430a6a000400f8009004e) (ReplayFast.packedGroup 5 0x17e41c28015001e00cc08f8117021a00f427384310bb5003e00583dd002212dc0b9812d0606003c23e837d001a13e45db846f019a2874103840714c1003e0058011051612dc0b9800e801300241bb80a2801f13f4531828f001e00645a38ac88023002c23780950b6a17e400a813b001604b41ee83c30676006c07880130022083c00f834b069a016200fc0f1025a0f741e1833b14aa05cc0f8893c8023006c00f812d07ba0f0c19d8a5502e6004200fc0f107ba0354150893c802704b41ee8a5502e617e418181c300260354118893c803704b41ee83c3067629542fc81730606050400d81c3002608e4118817f0111006e3fb880d0f5e204400d880f003e01ac12c8806803f14241328808803714040748b5b02a1004e059821480230c0c50e400b825a0f7452a8a9b0346217c00c804903aa093412a8b271279001627e813d0009001e1818000800b0a3c045400381720014001830306fe04dc1e4804101e607cc12381d3039e027c077801102d1001600980b9000a002c01640058162026c009802b00ea14a4295853b0b92001406e80db000e037a002c0b9000a0c6400f40138172000c019811d004228e409481770072006c0ae8013022601c2010c0b9000a000c019811d14720c6407f8021027204ac548852b0b9202aa010c0b9000600cc08e8005147203fc18c802b00e614a4295853b0b92006c0108127003e037a010c0b900060104019811d14720b4c01b8305000a03fc039852d0ad214a429d852b0036155c0158319004203645498a530069008605c800501fe01cc294853b0a56172400d802b06320e4c069801f95262c940a4805a803702e422a800280272ccc001400b8006001419480088003000400d400980660472002c0030066047400480050006002c01b804305aa0b0416282e305d20fa4010805f00aa040c039852d078e007c0094021800600dc00583e9008200940188177004e05ec0118aef011a17842f489f90a5e04f408980030062008c021815f008205a40c48b87020200840728ad100f5009e001800b006e00c40208026804b000c00580370049009e0eb8af502860202012c3e900862cb429683c7003e00940368170804b0fa40018041004a2bbc0ac8023011a044c014816903122e1c01080e5004d00a60898003026a009e02d80dc804b000c0208181004602340898027026a0092013c11300060604011804102d206245c3802101ca009602d80de804701040e981cf02d1007e001804103ae2ccc5c4801f15e900260028a390006002c01b8041009600b40be8305166610ec16a82c50012007e14880808027051c57780528013002c01b804115ea)) (q (ReplayFast.packedGroup 4 0x40cf80310005000600080190e8600440008007145a14ac2ab852513f2001404a846f003e006c00e8015047a044c07081570019001e00380010032002c00e82570e89002e237874280030004002801901f6002c080815f001e091c00b801280170414002c001003200142378743004203ea002c001003204a40be8123003e008c00280fb01fe002c07381f1005a003c06a8178800b000400f80110032025400480e7053203143a080050e75007601780248023006400080030022002401080290066039c06589648027174400782ed0025006600080090039001e000812909ce05da000c3d906e600240038027005600642378031006a1d3417a83290bde00045d882650ea614243a44027804e229408e402b80560024075402b8032009c04a811d16e60fa40ad81bd00d10066013811d05ea0064194802b058100d6013811c8067000c0af40318096025a015c2d30171006601b80b88023006405c400d801200444b24001801a0002002c02b140500060028000805f00fc000401d803a0002016c1ad000100ae19e800080532ac4000402780660002012ca510001008e2f880008043162c000401f860a000200dc1d7000100660208000802b022c0004013810e0002008c1370001003e0908000801700040238131010d0026000800b0012) (ReplayFast.packedGroup 0 0x890012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17698 : (runProg 6 (evenMask 217) (s17698,get4 s17698 0) p17698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h38 h47 h56 h74 h85 h86 h94 h99 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u94 (R u86 (R u85 Z1123 85) 86) 94)
  have u82 := (R u94 (R u86 (R u85 Z1126 85) 86) 94)
  have u70 := (R u94 (R u86 (R u85 Z1129 85) 86) 94)
  have u118 := (R u94 (R u86 (R u85 Z1130 85) 86) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s17698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5276,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z1377 27),(R (R Z2619 u35 35) u52 52),Z3854⟩,⟨⟨Z331,Z6310,Z331,Z331⟩,(R u27 Z1572 27),Z2946,Z4248⟩,⟨⟨(R u10 Z684 10),(R (R Z6862 u104 104) u128 128),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u111 (R u101 Z1998 101) 111),Z3267,Z4612⟩,⟨⟨Z828,(R Z7401 u82 82),Z828,Z828⟩,(R u101 Z2320 101),Z3589,Z4995⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5596,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z1400 27),(R u116 Z2691 116),Z3883⟩,⟨⟨(R u10 Z462 10),(R Z6538 u104 104),(R u10 Z462 10),(R u10 Z462 10)⟩,(R u94 Z1644 94),(R u121 Z2978 121),Z4396⟩,⟨⟨Z752,(R (R (R (R Z6973 u35 35) u70 70) u88 88) u99 99),Z752,Z752⟩,(R Z2138 u44 44),Z3353,Z4684⟩,⟨⟨(R u27 Z945 27),(R (R (R Z7522 u35 35) u82 82) u99 99),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2368,Z3656,Z5065⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5778,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1470 u30 30),Z2758,(R Z4044 u8 8)⟩,⟨⟨Z565,(R (R (R Z6597 u35 35) u99 99) u128 128),Z565,Z565⟩,Z1760,(R (R Z3076 u44 44) u52 52),Z4476⟩,⟨⟨Z777,(R Z7060 u104 104),Z777,Z777⟩,(R u108 Z2252 108),Z3436,(R Z4757 u8 8)⟩,⟨⟨(R u116 Z1035 116),(R (R (R (R Z7659 u35 35) u88 88) u99 99) u128 128),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u111 Z2430 111),Z3721,Z5122⟩⟩,⟨⟨⟨Z190,(R Z6038 u70 70),Z190,Z190⟩,(R u94 (R u86 Z1540 86) 94),Z2841,Z4148⟩,⟨⟨Z642,(R Z6771 u104 104),Z642,Z642⟩,(R (R u37 Z1888 37) u38 38),Z3160,Z4548⟩,⟨⟨Z812,(R Z7150 u104 104),Z812,Z812⟩,(R u108 Z2269 108),Z3508,Z4914⟩,⟨⟨(R (R Z1222 u8 8) u22 22),(R (R (R Z7784 u35 35) u99 99) u118 118),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,(R u57 Z2490 57),Z3810,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5369 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1381 91),(R u116 Z2674 116),Z3861⟩,⟨⟨(R Z349 u69 69),(R (R Z6316 u35 35) u99 99),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1586 91),(R u57 Z2950 57),Z4276⟩,⟨⟨(R u94 Z700 94),(R Z6922 u70 70),(R u94 Z700 94),(R u94 Z700 94)⟩,(R (R Z2033 u8 8) u38 38),Z3274,(R Z4636 u56 56)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7426 u88 88) u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z2341,Z3596,Z5000⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5640,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z1404 27),(R u116 Z2697 116),(R Z3988 u8 8)⟩,⟨⟨(R u10 Z478 10),(R (R (R Z6570 u35 35) u99 99) u104 104),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2982 121),Z4416⟩,⟨⟨(R u111 Z757 111),(R Z6995 u70 70),(R u111 Z757 111),(R u111 Z757 111)⟩,(R u108 Z2154 108),Z3375,Z4700⟩,⟨⟨(R u91 Z977 91),(R (R (R (R Z7536 u35 35) u82 82) u99 99) u118 118),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2376,Z3689,Z5070⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5847 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 Z1483 94),(R (R Z2778 u22 22) u38 38),Z4076⟩,⟨⟨(R Z590 u44 44),(R Z6606 u104 104),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1831,(R u57 Z3106 57),(R Z4500 u56 56)⟩,⟨⟨Z784,(R (R (R Z7086 u35 35) u82 82) u99 99),Z784,Z784⟩,(R u108 Z2256 108),Z3443,(R (R Z4855 u8 8) u56 56)⟩,⟨⟨Z1154,(R (R Z7735 u35 35) u99 99),Z1154,Z1154⟩,(R u111 Z2434 111),Z3746,Z5130⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z6067 u35 35) u70 70) u99 99),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u94 (R u86 Z1544 86) 94),Z2855,Z4164⟩,⟨⟨(R Z666 u69 69),(R (R Z6798 u82 82) u104 104),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u101 Z1892 101),(R Z3181 u30 30),Z4564⟩,⟨⟨Z816,(R (R (R Z7311 u35 35) u82 82) u99 99),Z816,Z816⟩,(R u108 Z2274 108),Z3550,Z4919⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R (R (R Z7795 u35 35) u99 99) u118 118) u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2541,Z3817,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5414 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1388 91),(R u116 Z2680 116),Z3866⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z6366 u35 35) u82 82) u99 99),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,(R u91 Z1598 91),(R u57 Z2954 57),Z4292⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z6929 u70 70) u118 118),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R u57 Z2067 57),Z3283,Z4652⟩,⟨⟨(R Z904 u22 22),(R (R (R Z7458 u35 35) u99 99) u118 118),(R Z904 u22 22),(R Z904 u22 22)⟩,(R Z2351 u38 38),Z3620,Z5029⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5650,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u91 Z1425 91),(R u37 Z2703 37),(R Z4008 u8 8)⟩,⟨⟨Z512,(R (R Z6578 u35 35) u99 99),Z512,Z512⟩,(R u101 (R u65 Z1704 65) 101),(R u57 (R u27 Z3014 27) 57),Z4436⟩,⟨⟨Z761,(R (R (R Z7007 u35 35) u70 70) u99 99),Z761,Z761⟩,(R Z2168 u74 74),Z3382,(R Z4716 u56 56)⟩,⟨⟨Z989,(R (R (R Z7543 u82 82) u104 104) u118 118),Z989,Z989⟩,Z2380,Z3694,Z5102⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5923 u104 104),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u94 (R u86 Z1531 86) 94),(R Z2827 u56 56),Z4096⟩,⟨⟨Z608,(R Z6624 u104 104),Z608,Z608⟩,(R u116 (R u108 Z1858 108) 116),(R u121 Z3132 121),Z4516⟩,⟨⟨Z796,(R Z7129 u104 104),Z796,Z796⟩,(R u108 Z2261 108),Z3463,(R (R Z4899 u8 8) u56 56)⟩,⟨⟨(R u85 Z1187 85),(R Z7742 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2451,Z3762,(R Z5134 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z6098 u70 70) u128 128),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,(R u27 Z1554 27),(R u57 Z2916 57),Z4184⟩,⟨⟨Z671,(R (R (R Z6848 u35 35) u99 99) u104 104),Z671,Z671⟩,(R u101 Z1899 101),Z3211,Z4580⟩,⟨⟨Z820,(R (R Z7364 u35 35) u99 99),Z820,Z820⟩,(R u37 Z2285 37),Z3569,Z4934⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7817 u104 104) u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2560,Z3824,(R Z5187 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5591,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1396 27),(R u116 Z2686 116),Z3875⟩,⟨⟨Z406,(R (R (R Z6460 u35 35) u88 88) u99 99),Z406,Z406⟩,Z1626,(R u121 Z2974 121),Z4312⟩,⟨⟨Z738,(R (R Z6938 u70 70) u104 104),Z738,Z738⟩,Z2117,Z3337,Z4668⟩,⟨⟨(R Z909 u22 22),(R (R Z7465 u104 104) u118 118),(R Z909 u22 22),(R Z909 u22 22)⟩,Z2356,Z3639,Z5054⟩⟩,⟨⟨⟨Z88,(R Z5748 u56 56),Z88,Z88⟩,(R u91 Z1429 91),(R u101 Z2740 101),(R Z4028 u8 8)⟩,⟨⟨(R u27 Z531 27),(R (R (R Z6590 u35 35) u99 99) u118 118),(R u27 Z531 27),(R u27 Z531 27)⟩,(R Z1735 u38 38),(R u121 (R u91 Z3040 91) 121),Z4460⟩,⟨⟨(R u111 Z766 111),(R (R Z7014 u70 70) u104 104),(R u111 Z766 111),(R u111 Z766 111)⟩,(R u111 (R u108 Z2197 108) 111),Z3413,Z4732⟩,⟨⟨Z1001,(R (R (R (R Z7652 u35 35) u88 88) u99 99) u104 104),Z1001,Z1001⟩,(R u111 Z2420 111),Z3713,Z5112⟩⟩,⟨⟨⟨Z172,(R Z5997 u104 104),Z172,Z172⟩,(R u94 Z1536 94),Z2834,Z4116⟩,⟨⟨(R Z612 u74 74),(R (R Z6723 u70 70) u104 104),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u37 Z1879 37),(R u121 Z3143 121),Z4532⟩,⟨⟨Z804,(R (R Z7143 u35 35) u99 99),Z804,Z804⟩,(R u108 Z2265 108),Z3475,Z4907⟩,⟨⟨Z1193,(R (R (R Z7770 u35 35) u99 99) u104 104),Z1193,Z1193⟩,(R u111 (R u108 Z2462 108) 111),Z3784,Z5145⟩⟩,⟨⟨⟨(R Z321 u8 8),Z6254,(R Z321 u8 8),(R Z321 u8 8)⟩,(R u27 Z1564 27),(R u121 Z2931 121),Z4228⟩,⟨⟨(R u10 Z676 10),(R (R (R Z6855 u35 35) u99 99) u128 128),(R u10 Z676 10),(R u10 Z676 10)⟩,Z1958,(R u111 Z3253 111),Z4596⟩,⟨⟨Z824,(R (R Z7374 u104 104) u118 118),Z824,Z824⟩,(R u101 Z2311 101),Z3575,Z4979⟩,⟨Z1307,(R (R Z2592 u82 82) u118 118),Z3835,Z5235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5308 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z1378 91),(R u116 Z2621 116),Z3858⟩,⟨⟨Z334,(R (R Z6313 u35 35) u99 99),Z334,Z334⟩,(R u91 Z1580 91),(R u57 Z2947 57),Z4252⟩,⟨⟨Z686,(R (R (R Z6892 u35 35) u70 70) u99 99),Z686,Z686⟩,(R u111 (R u101 Z1999 101) 111),Z3268,Z4616⟩,⟨⟨Z829,(R (R (R Z7402 u35 35) u82 82) u99 99),Z829,Z829⟩,(R u101 Z2322 101),Z3591,Z4996⟩⟩,⟨⟨⟨Z35,(R Z5613 u56 56),Z35,Z35⟩,(R u27 Z1401 27),(R u116 Z2692 116),(R Z3976 u8 8)⟩,⟨⟨(R u10 Z471 10),Z6562,(R u10 Z471 10),(R u10 Z471 10)⟩,(R (R Z1657 u88 88) u128 128),(R u121 Z2979 121),Z4404⟩,⟨⟨Z753,(R (R (R Z6974 u70 70) u88 88) u104 104),Z753,Z753⟩,(R u108 Z2144 108),Z3359,Z4688⟩,⟨⟨(R u27 Z947 27),(R Z7525 u82 82),(R u27 Z947 27),(R u27 Z947 27)⟩,Z2371,Z3658,Z5066⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5782,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u94 (R u85 Z1475 85) 94),(R (R Z2774 u38 38) u56 56),(R Z4048 u8 8)⟩,⟨⟨(R u10 Z567 10),(R (R (R Z6598 u35 35) u99 99) u128 128),(R u10 Z567 10),(R u10 Z567 10)⟩,Z1761,(R u116 (R u108 Z3092 108) 116),Z4480⟩,⟨⟨Z778,(R Z7065 u118 118),Z778,Z778⟩,(R u108 Z2253 108),Z3437,(R (R Z4764 u8 8) u56 56)⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R (R Z7661 u88 88) u104 104),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,(R u111 Z2431 111),Z3722,Z5124⟩⟩,⟨⟨⟨Z191,(R Z6042 u70 70),Z191,Z191⟩,(R u94 (R u86 Z1541 86) 94),Z2842,Z4152⟩,⟨⟨Z643,(R (R Z6784 u35 35) u99 99),Z643,Z643⟩,(R u101 Z1889 101),Z3166,Z4552⟩,⟨⟨Z813,(R (R Z7151 u104 104) u128 128),Z813,Z813⟩,(R u108 Z2271 108),Z3512,Z4916⟩,⟨⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R Z7785 u35 35) u99 99),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,(R u57 Z2499 57),Z3811,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5381,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z1383 91),(R u116 Z2675 116),Z3862⟩,⟨⟨(R Z350 u69 69),(R Z6317 u104 104),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u91 Z1592 91),(R u57 Z2951 57),Z4280⟩,⟨⟨Z701,(R (R (R Z6923 u35 35) u70 70) u99 99),Z701,Z701⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3276,Z4640⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7444 u35 35) u99 99),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z2345,Z3613,(R Z5017 u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5641,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R u91 Z1421 91),(R u116 Z2698 116),(R Z3996 u8 8)⟩,⟨⟨(R u10 Z480 10),(R (R (R Z6571 u35 35) u99 99) u104 104),(R u10 Z480 10),(R u10 Z480 10)⟩,(R u37 (R u1 Z1678 1) 37),Z2998,Z4420⟩,⟨⟨Z758,(R (R (R (R Z7001 u35 35) u70 70) u99 99) u104 104),Z758,Z758⟩,(R u108 Z2155 108),Z3376,Z4704⟩,⟨⟨(R u91 Z980 91),(R (R (R Z7537 u35 35) u82 82) u99 99),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2377,Z3690,Z5075⟩⟩,⟨⟨⟨Z141,(R Z5848 u56 56),Z141,Z141⟩,(R u94 Z1527 94),(R (R (R Z2779 u22 22) u38 38) u56 56),Z4080⟩,⟨⟨Z596,(R Z6608 u104 104),Z596,Z596⟩,(R (R (R Z1839 u35 35) u44 44) u52 52),(R u57 Z3112 57),Z4504⟩,⟨⟨Z787,(R (R Z7087 u82 82) u104 104),Z787,Z787⟩,(R u108 Z2258 108),Z3446,(R Z4867 u8 8)⟩,⟨⟨Z1156,(R (R (R Z7738 u35 35) u99 99) u118 118),Z1156,Z1156⟩,Z2435,Z3756,Z5131⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z6068 u35 35) u70 70) u99 99),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u94 Z1545 94),Z2856,Z4168⟩,⟨⟨(R Z668 u69 69),(R (R (R Z6820 u35 35) u88 88) u99 99),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 Z1894 101),(R u94 Z3194 94),Z4568⟩,⟨⟨Z817,(R (R Z7312 u82 82) u104 104),Z817,Z817⟩,(R u108 Z2275 108),Z3551,Z4924⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7796 u35 35) u99 99) u128 128),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2547,Z3818,Z5180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5518,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1389 91),(R u116 Z2682 116),Z3868⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R (R Z6370 u82 82) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,Z1606,(R u57 Z2955 57),(R Z4300 u56 56)⟩,⟨⟨Z724,(R (R Z6931 u70 70) u128 128),Z724,Z724⟩,Z2086,Z3317,Z4656⟩,⟨⟨(R Z905 u22 22),(R (R Z7459 u35 35) u99 99),(R Z905 u22 22),(R Z905 u22 22)⟩,(R Z2353 u38 38),Z3632,Z5034⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z5696,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u91 Z1426 91),(R u37 Z2706 37),(R Z4012 u8 8)⟩,⟨⟨(R u27 Z518 27),(R (R Z6579 u35 35) u99 99),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1712,(R u57 (R u27 Z3015 27) 57),Z4444⟩,⟨⟨(R u111 Z763 111),(R (R (R (R Z7008 u35 35) u70 70) u99 99) u128 128),(R u111 Z763 111),(R u111 Z763 111)⟩,(R (R Z2193 u44 44) u47 47),Z3384,(R Z4720 u56 56)⟩,⟨⟨Z990,(R (R Z7544 u82 82) u104 104),Z990,Z990⟩,Z2381,Z3696,Z5103⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5993 u35 35) u99 99),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u94 Z1533 94),(R Z2829 u56 56),Z4100⟩,⟨⟨(R u108 Z609 108),(R (R Z6626 u104 104) u128 128),(R u108 Z609 108),(R u108 Z609 108)⟩,(R u108 Z1859 108),(R u121 Z3136 121),Z4520⟩,⟨⟨(R Z798 u8 8),(R (R (R Z7137 u35 35) u99 99) u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u108 Z2262 108),Z3465,(R (R Z4900 u8 8) u56 56)⟩,⟨⟨(R u85 Z1188 85),(R (R Z7745 u104 104) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2455,Z3763,Z5135⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z6134 u35 35) u99 99),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,(R u27 Z1558 27),(R u57 Z2923 57),Z4188⟩,⟨⟨(R u10 Z672 10),(R (R Z6850 u35 35) u99 99),(R u10 Z672 10),(R u10 Z672 10)⟩,(R u101 (R Z1904 u69 69) 101),Z3220,Z4584⟩,⟨⟨Z821,(R (R (R Z7367 u35 35) u99 99) u118 118),Z821,Z821⟩,(R u111 (R u101 Z2304 101) 111),Z3570,Z4935⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z2565 u52 52),Z3825,(R Z5188 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5592,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z1397 27),(R u116 Z2687 116),Z3876⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z6462 u88 88) u104 104),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R Z1627 u30 30),(R u121 Z2975 121),Z4380⟩,⟨⟨(R Z747 u47 47),(R Z6940 u70 70),(R Z747 u47 47),(R Z747 u47 47)⟩,(R u10 Z2126 10),Z3339,Z4672⟩,⟨⟨Z936,(R Z7466 u104 104),Z936,Z936⟩,Z2362,Z3641,Z5059⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5749 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1446,(R u101 (R u85 Z2742 85) 101),(R Z4032 u8 8)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z6591 u35 35) u99 99) u118 118),(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1737 u38 38),(R u121 (R u91 Z3041 91) 121),Z4464⟩,⟨⟨(R u111 Z768 111),(R (R (R Z7015 u70 70) u104 104) u128 128),(R u111 Z768 111),(R u111 Z768 111)⟩,(R u111 (R u108 Z2203 108) 111),Z3415,(R Z4733 u8 8)⟩,⟨⟨(R Z1013 u52 52),(R (R (R Z7654 u35 35) u88 88) u99 99),(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u111 Z2424 111),Z3715,Z5115⟩⟩,⟨⟨⟨Z184,(R Z5998 u104 104),Z184,Z184⟩,(R u94 (R u86 Z1537 86) 94),Z2837,Z4120⟩,⟨⟨Z621,(R (R Z6739 u35 35) u99 99),Z621,Z621⟩,(R u37 Z1880 37),(R u121 Z3144 121),Z4536⟩,⟨⟨Z805,(R (R (R Z7144 u35 35) u99 99) u128 128),Z805,Z805⟩,(R u108 Z2266 108),Z3483,Z4908⟩,⟨⟨Z1194,(R (R (R (R Z7773 u35 35) u99 99) u104 104) u118 118),Z1194,Z1194⟩,(R u111 Z2465 111),Z3786,(R Z5153 u56 56)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z6258 u35 35) u99 99),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1565 27),(R u121 Z2934 121),Z4232⟩,⟨⟨(R u10 Z678 10),(R Z6857 u104 104),(R u10 Z678 10),(R u10 Z678 10)⟩,(R u37 Z1961 37),(R u111 Z3257 111),Z4600⟩,⟨⟨Z825,(R Z7375 u104 104),Z825,Z825⟩,(R u111 (R u101 Z2313 101) 111),Z3577,Z4989⟩,⟨(R u10 Z1321 10),Z2594,Z3837,Z5240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5340,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u91 Z1379 91),(R u116 Z2627 116),Z3859⟩,⟨⟨(R Z347 u69 69),(R (R Z6314 u35 35) u99 99),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u91 Z1584 91),(R u57 Z2948 57),Z4264⟩,⟨⟨(R u10 Z689 10),(R (R Z6893 u70 70) u104 104),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u101 Z2000 101),Z3270,Z4620⟩,⟨⟨Z830,(R (R Z7403 u82 82) u104 104),Z830,Z830⟩,Z2329,Z3593,Z4997⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5616,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z1402 27),(R u116 Z2694 116),(R Z3980 u8 8)⟩,⟨⟨(R u10 Z472 10),(R Z6566 u128 128),(R u10 Z472 10),(R u10 Z472 10)⟩,Z1659,(R u121 Z2980 121),(R Z4408 u56 56)⟩,⟨⟨(R u111 Z754 111),(R (R (R Z6992 u35 35) u70 70) u99 99),(R u111 Z754 111),(R u111 Z754 111)⟩,(R u108 Z2145 108),Z3372,Z4692⟩,⟨⟨(R u27 Z954 27),(R (R (R (R Z7531 u35 35) u82 82) u99 99) u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2372,Z3660,Z5068⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5784 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 Z1476 94),(R (R (R Z2776 u22 22) u38 38) u56 56),Z4052⟩,⟨⟨(R u10 Z576 10),(R (R (R Z6599 u35 35) u99 99) u128 128),(R u10 Z576 10),(R u10 Z576 10)⟩,Z1762,(R u116 (R u108 Z3098 108) 116),Z4488⟩,⟨⟨Z780,(R (R Z7073 u35 35) u99 99),Z780,Z780⟩,(R u108 Z2254 108),Z3439,(R Z4766 u8 8)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R (R Z7664 u88 88) u104 104) u118 118),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u111 Z2432 111),Z3724,Z5125⟩⟩,⟨⟨⟨Z192,(R (R (R Z6065 u35 35) u70 70) u99 99),Z192,Z192⟩,(R u94 Z1542 94),Z2850,Z4156⟩,⟨⟨Z656,(R Z6785 u104 104),Z656,Z656⟩,(R u101 Z1890 101),Z3169,Z4556⟩,⟨⟨Z814,(R (R Z7298 u35 35) u99 99),Z814,Z814⟩,(R u108 Z2272 108),Z3515,(R Z4917 u56 56)⟩,⟨⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z7786 u35 35) u99 99) u128 128),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,(R u121 Z2516 121),Z3813,(R Z5174 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5399 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u91 Z1384 91),(R u116 Z2678 116),Z3863⟩,⟨⟨(R Z352 u69 69),(R Z6318 u104 104),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u91 Z1596 91),(R u57 Z2952 57),Z4284⟩,⟨⟨(R u94 Z707 94),(R (R Z6924 u70 70) u104 104),(R u94 Z707 94),(R u94 Z707 94)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3277,Z4644⟩,⟨⟨Z892,(R (R (R Z7453 u35 35) u99 99) u104 104),Z892,Z892⟩,Z2348,Z3614,Z5020⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5644,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z1423 91),(R u116 Z2699 116),(R Z4000 u8 8)⟩,⟨⟨(R u10 Z481 10),(R (R (R Z6572 u35 35) u99 99) u104 104),(R u10 Z481 10),(R u10 Z481 10)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 (R u27 Z3003 27) 57),Z4428⟩,⟨⟨(R u111 Z759 111),(R (R (R Z7003 u35 35) u70 70) u99 99),(R u111 Z759 111),(R u111 Z759 111)⟩,(R u108 Z2157 108),Z3378,Z4708⟩,⟨⟨(R u91 Z982 91),(R (R (R (R Z7538 u35 35) u82 82) u99 99) u128 128),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2378,Z3691,Z5076⟩⟩,⟨⟨⟨Z161,(R Z5849 u56 56),Z161,Z161⟩,(R u94 (R u86 Z1528 86) 94),Z2806,Z4084⟩,⟨⟨(R u108 Z598 108),(R (R Z6620 u104 104) u118 118),(R u108 Z598 108),(R u108 Z598 108)⟩,(R (R (R Z1842 u35 35) u44 44) u52 52),(R u57 Z3117 57),Z4508⟩,⟨⟨Z790,(R (R (R Z7109 u35 35) u88 88) u99 99),Z790,Z790⟩,(R u108 Z2259 108),Z3456,(R (R Z4885 u8 8) u56 56)⟩,⟨⟨Z1158,(R (R Z7739 u35 35) u99 99),Z1158,Z1158⟩,Z2449,Z3758,Z5132⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6070 u70 70) u104 104),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u94 (R u86 Z1546 86) 94),Z2858,(R Z4176 u56 56)⟩,⟨⟨(R Z669 u69 69),(R (R Z6821 u88 88) u104 104),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 Z1895 101),(R u94 Z3203 94),Z4572⟩,⟨⟨Z818,(R (R Z7353 u35 35) u99 99),Z818,Z818⟩,(R u37 Z2281 37),Z3564,Z4925⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7805 u104 104) u118 118),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2548,Z3820,Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5588,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z1393 91),(R u116 Z2684 116),Z3873⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z6372 u82 82) u104 104),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,Z1615,(R u57 Z2956 57),Z4304⟩,⟨⟨Z726,(R Z6936 u70 70),Z726,Z726⟩,(R u121 Z2093 121),Z3321,(R Z4660 u56 56)⟩,⟨⟨(R Z906 u22 22),(R (R (R Z7460 u35 35) u99 99) u128 128),(R Z906 u22 22),(R Z906 u22 22)⟩,(R Z2354 u38 38),Z3633,Z5040⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5734 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z1427 91),(R u37 Z2708 37),(R Z4016 u8 8)⟩,⟨⟨(R u27 Z520 27),(R (R Z6580 u35 35) u99 99),(R u27 Z520 27),(R u27 Z520 27)⟩,Z1726,(R u121 (R u91 Z3029 91) 121),Z4448⟩,⟨⟨Z764,(R (R Z7010 u70 70) u104 104),Z764,Z764⟩,(R (R Z2194 u35 35) u44 44),Z3388,Z4724⟩,⟨⟨Z995,(R (R (R Z7545 u82 82) u104 104) u128 128),Z995,Z995⟩,(R u111 Z2414 111),Z3697,Z5107⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5994 u35 35) u99 99),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u94 (R u86 Z1534 86) 94),(R Z2830 u56 56),(R Z4108 u56 56)⟩,⟨⟨(R u108 Z610 108),(R (R Z6628 u104 104) u128 128),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u116 Z1860 116),(R u121 Z3138 121),Z4524⟩,⟨⟨(R Z799 u8 8),(R (R Z7139 u35 35) u99 99),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u108 Z2263 108),Z3470,Z4904⟩,⟨⟨(R u85 Z1189 85),(R Z7746 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R (R Z2458 u44 44) u47 47),Z3776,Z5136⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z6138 u104 104),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u27 Z1559 27),(R u57 Z2924 57),Z4212⟩,⟨⟨Z673,(R (R (R Z6853 u35 35) u99 99) u118 118),Z673,Z673⟩,(R u101 Z1936 101),(R Z3234 u47 47),Z4588⟩,⟨⟨Z822,(R (R (R Z7369 u35 35) u99 99) u128 128),Z822,Z822⟩,(R u101 Z2307 101),Z3572,Z4940⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u116 Z2570 116),Z3830,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5593,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z1398 27),(R u116 Z2688 116),Z3880⟩,⟨⟨(R u1 Z417 1),(R (R Z6534 u35 35) u99 99),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1629 u30 30),(R u121 Z2976 121),Z4384⟩,⟨⟨(R Z749 u47 47),(R (R (R (R Z6950 u35 35) u70 70) u82 82) u99 99),(R Z749 u47 47),(R Z749 u47 47)⟩,(R u10 Z2135 10),Z3341,Z4676⟩,⟨⟨(R u27 Z938 27),(R (R Z7467 u104 104) u128 128),(R u27 Z938 27),(R u27 Z938 27)⟩,Z2366,Z3652,Z5060⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5760,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1447,(R u101 (R u85 Z2745 85) 101),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z6592 u35 35) u99 99) u118 118),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1755,Z3052,Z4468⟩,⟨⟨(R u111 Z770 111),(R Z7054 u82 82),(R u111 Z770 111),(R u111 Z770 111)⟩,(R u111 Z2209 111),Z3432,(R Z4745 u8 8)⟩,⟨⟨(R Z1014 u52 52),(R (R (R (R Z7657 u35 35) u88 88) u99 99) u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u111 Z2427 111),Z3716,Z5120⟩⟩,⟨⟨⟨Z185,(R Z5999 u104 104),Z185,Z185⟩,(R u94 Z1538 94),Z2839,Z4124⟩,⟨⟨Z639,(R Z6740 u104 104),Z639,Z639⟩,(R u37 Z1881 37),Z3155,(R Z4540 u56 56)⟩,⟨⟨Z809,(R Z7146 u104 104),Z809,Z809⟩,(R u108 Z2267 108),Z3491,Z4909⟩,⟨⟨(R Z1199 u88 88),(R (R (R Z7774 u35 35) u99 99) u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u111 (R u108 Z2468 108) 111),Z3789,Z5156⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z6260 u35 35) u99 99),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u27 Z1566 27),(R u121 Z2939 121),(R Z4240 u56 56)⟩,⟨⟨Z680,(R (R Z6860 u104 104) u118 118),Z680,Z680⟩,(R u37 Z1962 37),(R Z3259 u128 128),Z4604⟩,⟨⟨Z826,(R (R Z7376 u104 104) u128 128),Z826,Z826⟩,(R u111 (R u101 Z2316 101) 111),Z3578,Z4993⟩,⟨(R Z1329 u30 30),(R Z2616 u52 52),Z3840,Z5244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5359 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1380 91),(R Z2646 u99 99),Z3860⟩,⟨⟨(R Z348 u69 69),(R (R Z6315 u35 35) u99 99),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u91 Z1585 91),(R u57 Z2949 57),Z4272⟩,⟨⟨(R Z695 u30 30),(R Z6917 u70 70),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2016,Z3271,Z4628⟩,⟨⟨(R Z852 u21 21),(R (R (R Z7425 u35 35) u88 88) u99 99),(R Z852 u21 21),(R Z852 u21 21)⟩,Z2332,Z3595,Z4999⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5636,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z1403 27),(R u116 Z2696 116),(R Z3984 u8 8)⟩,⟨⟨(R u10 Z475 10),(R (R (R Z6569 u35 35) u99 99) u104 104),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2981 121),Z4412⟩,⟨⟨Z755,(R (R Z6993 u70 70) u104 104),Z755,Z755⟩,Z2148,Z3373,(R Z4696 u56 56)⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7533 u35 35) u82 82) u99 99),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2374,Z3661,(R Z5069 u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5785 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u85 Z1481 85) 94),(R (R (R Z2777 u22 22) u38 38) u56 56),Z4072⟩,⟨⟨(R u10 Z579 10),(R (R (R Z6600 u35 35) u99 99) u128 128),(R u10 Z579 10),(R u10 Z579 10)⟩,Z1818,Z3105,Z4492⟩,⟨⟨Z783,(R Z7074 u104 104),Z783,Z783⟩,(R u108 Z2255 108),Z3441,(R Z4852 u8 8)⟩,⟨⟨Z1148,(R (R (R Z7733 u35 35) u99 99) u104 104),Z1148,Z1148⟩,(R u111 Z2433 111),Z3743,Z5128⟩⟩,⟨⟨⟨Z193,(R (R (R Z6066 u35 35) u70 70) u99 99),Z193,Z193⟩,(R u94 (R u86 Z1543 86) 94),Z2853,Z4160⟩,⟨⟨(R Z665 u69 69),(R (R (R Z6797 u35 35) u82 82) u99 99),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u101 Z1891 101),Z3172,Z4560⟩,⟨⟨Z815,Z7301,Z815,Z815⟩,(R u108 Z2273 108),Z3546,Z4918⟩,⟨⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z7794 u35 35) u99 99) u118 118),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,Z2537,Z3816,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5413 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1387 91),(R u116 Z2679 116),Z3864⟩,⟨⟨Z384,(R Z6319 u104 104),Z384,Z384⟩,(R u91 Z1597 91),(R u57 Z2953 57),Z4288⟩,⟨⟨(R u94 Z713 94),(R Z6926 u70 70),(R u94 Z713 94),(R u94 Z713 94)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3280,Z4648⟩,⟨⟨Z898,(R (R Z7455 u35 35) u99 99),Z898,Z898⟩,(R Z2350 u38 38),Z3616,Z5027⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5648 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1424 91),Z2700,(R Z4004 u8 8)⟩,⟨⟨(R u10 Z484 10),(R (R Z6577 u35 35) u99 99),(R u10 Z484 10),(R u10 Z484 10)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 (R u27 Z3012 27) 57),Z4432⟩,⟨⟨(R u111 Z760 111),(R (R (R (R Z7006 u35 35) u70 70) u99 99) u118 118),(R u111 Z760 111),(R u111 Z760 111)⟩,Z2160,Z3380,(R Z4712 u56 56)⟩,⟨⟨Z985,(R (R Z7540 u82 82) u104 104),Z985,Z985⟩,Z2379,Z3692,(R Z5084 u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5870 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u94 Z1529 94),Z2824,Z4088⟩,⟨⟨(R u108 Z600 108),(R Z6622 u104 104),(R u108 Z600 108),(R u108 Z600 108)⟩,(R (R Z1844 u44 44) u52 52),(R u57 Z3118 57),Z4512⟩,⟨⟨Z793,(R (R Z7128 u35 35) u99 99),Z793,Z793⟩,(R u108 Z2260 108),Z3462,(R Z4887 u8 8)⟩,⟨⟨(R u85 Z1186 85),(R (R (R Z7740 u35 35) u99 99) u128 128),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2450,Z3760,Z5133⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6072 u70 70) u104 104),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u94 Z1549 94),(R (R (R (R Z2909 u88 88) u104 104) u118 118) u128 128),Z4180⟩,⟨⟨(R Z670 u69 69),(R (R Z6839 u35 35) u99 99),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 Z1898 101),(R (R Z3205 u118 118) u128 128),(R Z4576 u56 56)⟩,⟨⟨Z819,(R (R (R Z7362 u35 35) u99 99) u104 104),Z819,Z819⟩,(R u37 Z2284 37),Z3568,Z4930⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z7806 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2558,Z3823,Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5589,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1395 27),(R u116 Z2685 116),Z3874⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z6458 u35 35) u88 88) u99 99),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,Z1624,(R u121 Z2973 121),Z4308⟩,⟨⟨Z735,(R (R (R Z6937 u35 35) u70 70) u99 99),Z735,Z735⟩,Z2112,Z3322,Z4664⟩,⟨⟨(R Z908 u22 22),(R Z7462 u104 104),(R Z908 u22 22),(R Z908 u22 22)⟩,(R Z2355 u38 38),Z3635,(R Z5052 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5747 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1428 91),(R u101 Z2738 101),(R Z4024 u8 8)⟩,⟨⟨(R u27 Z522 27),(R (R (R Z6589 u35 35) u99 99) u118 118),(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1734 u38 38),(R u121 (R u91 Z3038 91) 121),(R Z4456 u56 56)⟩,⟨⟨(R u111 Z765 111),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u111 Z765 111),(R u111 Z765 111)⟩,(R (R (R Z2195 u35 35) u44 44) u47 47),Z3390,Z4728⟩,⟨⟨Z1000,(R (R (R Z7643 u35 35) u88 88) u99 99),Z1000,Z1000⟩,(R u111 Z2418 111),Z3707,Z5108⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5995 u35 35) u99 99),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u94 (R u86 Z1535 86) 94),(R Z2831 u56 56),Z4112⟩,⟨⟨(R u108 Z611 108),(R (R (R Z6722 u35 35) u70 70) u99 99),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u116 (R u108 Z1864 108) 116),(R u121 Z3142 121),Z4528⟩,⟨⟨(R Z801 u8 8),(R (R (R Z7142 u35 35) u99 99) u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u108 Z2264 108),Z3472,Z4905⟩,⟨⟨(R u85 Z1190 85),(R (R Z7747 u104 104) u128 128),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R (R Z2460 u44 44) u47 47),Z3783,(R Z5144 u56 56)⟩⟩,⟨⟨⟨Z300,(R Z6140 u104 104),Z300,Z300⟩,(R u27 Z1560 27),(R u57 Z2929 57),Z4220⟩,⟨⟨Z675,(R (R Z6854 u35 35) u99 99),Z675,Z675⟩,(R (R (R Z1957 u70 70) u104 104) u118 118),(R u111 Z3251 111),Z4592⟩,⟨⟨Z823,(R Z7371 u104 104),Z823,Z823⟩,(R u101 Z2310 101),Z3574,Z4967⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u116 Z2581 116),Z3833,(R Z5204 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5595,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z1399 27),(R u116 Z2690 116),Z3881⟩,⟨⟨(R u65 Z443 65),(R (R Z6536 u35 35) u99 99),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 Z1635 94),(R u121 Z2977 121),Z4388⟩,⟨⟨Z751,(R (R (R Z6951 u70 70) u82 82) u104 104),Z751,Z751⟩,(R u10 Z2137 10),Z3352,(R Z4680 u56 56)⟩,⟨⟨(R u27 Z941 27),(R (R (R (R Z7503 u35 35) u82 82) u88 88) u99 99),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2367,Z3653,Z5061⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5767,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1469 u21 21) u30 30),(R u101 (R u85 Z2746 85) 101),(R Z4040 u8 8)⟩,⟨⟨(R u91 Z557 91),(R (R Z6594 u35 35) u99 99),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1759,(R Z3074 u52 52),Z4472⟩,⟨⟨Z771,Z7058,Z771,Z771⟩,(R u108 Z2250 108),Z3434,(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R u116 Z1025 116),(R (R (R Z7658 u35 35) u88 88) u99 99),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u111 Z2429 111),Z3719,Z5121⟩⟩,⟨⟨⟨Z189,(R Z6030 u70 70),Z189,Z189⟩,(R u94 Z1539 94),Z2840,Z4140⟩,⟨⟨Z640,(R (R Z6770 u35 35) u99 99),Z640,Z640⟩,(R u37 Z1885 37),Z3158,Z4544⟩,⟨⟨Z811,(R (R Z7149 u104 104) u118 118),Z811,Z811⟩,(R u108 Z2268 108),Z3495,Z4913⟩,⟨⟨Z1206,(R (R (R (R Z7775 u35 35) u99 99) u104 104) u128 128),Z1206,Z1206⟩,(R u108 Z2474 108),Z3792,Z5162⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z6262 u104 104),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u27 Z1570 27),(R u121 Z2945 121),Z4244⟩,⟨⟨(R u10 Z682 10),(R Z6861 u104 104),(R u10 Z682 10),(R u10 Z682 10)⟩,(R u37 Z1974 37),Z3265,(R Z4608 u56 56)⟩,⟨⟨Z827,(R Z7387 u128 128),Z827,Z827⟩,(R u111 (R u101 Z2317 101) 111),Z3579,Z4994⟩,⟨(R (R Z1357 u74 74) u82 82),(R (R Z2618 u35 35) u52 52),Z3841,Z5245⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17698 ok17698)
