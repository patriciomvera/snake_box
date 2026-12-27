import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s37389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 140751448047696) (lf 57349)) (node (lf 125906229469349) (lf 9150449835259330035736) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268019740704) (lf 16577003528) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13503521126143666995246) (lf 7674584201973245181964) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7379454317793297612932) (lf 3309935) (lf 9445804952201567518828) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 9372080982320913285148) (lf 130303739076749) (lf 130303739076749)) (node (lf 184725470445649) (lf 12013797408) (lf 184725470445649) (lf 184725470445649)) (node (lf 8389599349) (lf 7305649321597894688782) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635278472) (lf 123155906297886) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417811) (lf 1080973873275338796) (lf 417811) (lf 417811)) (node (lf 123160135106716) (lf 5903588682303826657288) (lf 123160135106716) (lf 123160135106716)) (node (lf 141304224653501) (lf 140747824168986) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122606352326811) (lf 16107765872) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026797) (lf 9150593972437638709312) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 8191147077034557440008) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 9445732852826087604256) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3227975) (lf 8781541988576371720240) (lf 1204359)) (node (lf 11745419427) (lf 9150593950447406153752) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 806234502648332300) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584211025) (lf 8707655913298387664908) (lf 7584211025) (lf 7584211025))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 11142328850567662002214) (lf 900815594260381736) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 761941) (lf 12617932860) (lf 761941) (lf 761941)) (node (lf 974951) (lf 7305703364793423233038) (lf 974951) (lf 974951))) (node (node (lf 18143888236557) (lf 95669054717996) (lf 18143888236557) (lf 18143888236557)) (node (lf 1098981675319574692) (lf 1117002670428586030) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 140202833862815) (lf 6936615357632695353352) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985951) (lf 9445624763136495632410) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 53328528793625) (lf 138553498501216) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570745373) (lf 1117015866312949856) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108016365720846502) (lf 9445669789237164769288) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260685) (lf 8707655926492527198244) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3227993) (lf 8191291226307494019142) (lf 1351813)) (node (lf 97318121824421) (lf 8412526031313100505116) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302557828) (lf 1112519959240359948) (lf 15302557828) (lf 15302557828)) (node (lf 132507192107217) (lf 9445669791436188024844) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10182981046451145162756) (lf 92369177608216) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 62125695688749) (lf 9150449844055423057960) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 17181335680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 8191291195521168441358) (lf 8523849851) (lf 8523849851))) (node (node (lf 6241361933) (lf 125356003328046) (lf 6241361933) (lf 6241361933)) (node (lf 2023575) (lf 1117002670831239220) (lf 2023575) (lf 2023575)) (node (lf 70925010313297) (lf 6051252706886319079432) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808577) (lf 7674584212968361459744) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123708011454617) (lf 7084252369413516525592) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 8855473099850629562452) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1621361844068073512) (lf 6936615359831718608908) (lf 1621361844068073512) (lf 1621361844068073512)) (node (lf 3195163) (lf 8191345250811324891172) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3539303) (lf 8781641085360360095824) (lf 1122313)) (node (lf 59926672416805) (lf 1117002669220626460) (lf 59926672416805) (lf 59926672416805)) (node (lf 1486246157188874250) (lf 1071955127135223822) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 2023669) (lf 8191048001141289992206) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 92369446043676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 9150666016837537234984) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376104027) (lf 1112511167710609488) (lf 6376104027) (lf 6376104027)) (node (lf 70926889361469) (lf 7305631313796454940698) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 9298167921729048674362) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564942032) (lf 8191093033839028895752) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304359002361) (lf 7305757417884556427296) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 55528894275619) (lf 9150296712871999160344) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 9372063005305799114848) (lf 17114325179) (lf 17114325179)) (node (lf 139104127590573) (lf 9445426597056309575692) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359023) (lf 114361826410556) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3309881) (lf 140752253354076) (lf 90119)) (node (lf 8412526040113757855906) (lf 1035937875659374616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691323553) (lf 936847137911209992) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507192058031) (lf 96766418878476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 122891) (lf 3424627) (lf 122891) (lf 122891)) (node (lf 1062946280693858444) (lf 8855401012569777553438) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948553) (lf 16577232932) (lf 16174948553) (lf 16174948553)) (node (lf 16980582645) (lf 8707601871202370748430) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590831888008332066826) (lf 94569274638376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 8855446056262632734764) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 6936606350433440595976) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 8191147086930162090010) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 87421577519247) (lf 117661971955796) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 9150666030031676768320) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676901) (lf 8117414143935113560072) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 103365099356196) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3162443) (lf 8781587024572645507120) (lf 1089541)) (node (lf 8486285992611741450374) (lf 900806797361922076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 792710503654096908) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129856716849) (lf 8191201122429109239820) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9961448981879698046982) (lf 3473791) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015240155279) (lf 9371729708147047514152) (lf 105015240155279) (lf 105015240155279)) (node (lf 134155184283858) (lf 13959299123) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023655) (lf 8707655914397899292686) (lf 2023655) (lf 2023655))) (node (node (lf 4093878299) (lf 116559775957036) (lf 4093878299) (lf 4093878299)) (node (lf 1564857) (lf 8855473078959908634670) (lf 1564857) (lf 1564857)) (node (lf 53332690051153) (lf 8190993954647226564616) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204578824383) (lf 8781587012478017601562) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10625756950164884652056) (lf 136354743648356) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021045) (lf 1117018065336205412) (lf 139100906021045) (lf 139100906021045)) (node (lf 7584145509) (lf 9445723832432693313544) (lf 7584145509) (lf 7584145509)) (node (lf 3211535) (lf 8707709969688055742500) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543626759) (lf 3244381) (lf 8191345269503022563398) (lf 1543626759)) (node (lf 97318121808009) (lf 9297969746852769595420) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229558381068294) (lf 806232303759261710) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507191877809) (lf 9445723834631716569100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981059645553180676) (lf 102264782405656) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 35737416605737) (lf 1080973873006903336) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967255) (lf 1112497971423395888) (lf 8120967255) (lf 8120967255)) (node (lf 8523833435) (lf 8191345238716696985614) (lf 8523833435) (lf 8523833435))) (node (node (lf 103914654638235) (lf 138550143057966) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120705081) (lf 8855446060660679245876) (lf 8120705081) (lf 8120705081)) (node (lf 6510223393) (lf 7305631303900850290696) (lf 6510223393) (lf 6510223393)) (node (lf 70926889590897) (lf 96767761055776) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1008911880453079196) (lf 8264843990133075312664) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592287) (lf 8486529212276024311894) (lf 4362592287) (lf 4362592287)) (node (lf 13355992209000642732130) (lf 8190993956846249820172) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3490079) (lf 8781650068370359042084) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188972292462395396) (lf 3342697) (lf 9445732879214366670928) (lf 1188972292462395396)) (node (lf 33538124849165) (lf 8486511165991677591580) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712271) (lf 12013748250) (lf 1712271) (lf 1712271)) (node (lf 2007219) (lf 6051252710184853962766) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 117658213859356) (lf 3825475609) (lf 3825475609)) (node (lf 132504104607917) (lf 7084360466799689891884) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586587) (lf 1071971068510322768) (lf 6107586587) (lf 6107586587)) (node (lf 114852675792889672658419804) (lf 7674584209669826576410) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52229017165851) (lf 116561118134336) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751533025091634) (lf 1035937878343729216) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1153045214564843680) (lf 96766150443016) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224686305) (lf 8707755003485306273824) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88253503491431971867082756) (lf 7895981166252251250712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 9150666050922397696102) (lf 1581121) (lf 1581121)) (node (lf 138554371768492) (lf 6936696424625011425292) (lf 138554371768492) (lf 138554371768492)) (node (lf 3178801) (lf 130854501072956) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 130857722298476) (lf 155659)) (node (lf 8412526040113757855876) (lf 8265096191712208519192) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171361) (lf 1153019920025387016) (lf 106115557171361) (lf 106115557171361)) (node (lf 17114718439) (lf 120955675049996) (lf 17114718439) (lf 17114718439))) (node (node (lf 1206988890263601156) (lf 3449251) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1433647) (lf 9372026940224896368670) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 1112497970618089508) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549861) (lf 103363622961166) (lf 16980549861) (lf 16980549861))) (node (node (lf 102814874558611) (lf 105564391079976) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074917) (lf 9150666019036560490540) (lf 4094074917) (lf 4094074917)) (node (lf 69825364451415) (lf 8190984947447971807240) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513899808129212) (lf 8117414153830718210074) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191075032088930599054) (lf 123159664394326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977629) (lf 9372062987713613070400) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927779) (lf 8191246156226359771144) (lf 7449927779) (lf 7449927779)) (node (lf 3211529) (lf 122056797306916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3293515) (lf 8707863098672456384560) (lf 106501)) (node (lf 26940786647049) (lf 6641602571436743295004) (lf 26940786647049) (lf 26940786647049)) (node (lf 811075) (lf 936847138179645452) (lf 811075) (lf 811075)) (node (lf 70926084186193) (lf 8191246158425383026700) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 221203) (lf 10201096216) (lf 221203) (lf 221203)) (node (lf 1071961176731410598) (lf 9297969753449839362088) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376054855) (lf 14765416540) (lf 6376054855) (lf 6376054855)) (node (lf 1056889) (lf 8781496933888400261134) (lf 1056889) (lf 1056889))) (node (node (lf 51131384569883) (lf 126455380754476) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564851) (lf 9297996781644673400884) (lf 1564851) (lf 1564851)) (node (lf 8657838175) (lf 6493947543058389352456) (lf 8657838175) (lf 8657838175)) (node (lf 9445881518900173848766) (lf 8781650062872800903194) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88521357631641) (lf 136355548954736) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 1117024662405972080) (lf 106115557073053) (lf 106115557073053)) (node (lf 7584145449) (lf 8781713103371979554824) (lf 7584145449) (lf 7584145449)) (node (lf 3326223) (lf 8707755005684329529380) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4765048839) (lf 3162463) (lf 8707863110767084290118) (lf 4765048839)) (node (lf 828759099802173604) (lf 7822284264148849655836) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035945575462789254) (lf 891790796242968590) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 141303419117745) (lf 8781713105571002810380) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671562903) (lf 117657945423896) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 8855446054063609479208) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510256153) (lf 1062947930162167856) (lf 6510256153) (lf 6510256153)) (node (lf 17114816699) (lf 8707863079980758712334) (lf 17114816699) (lf 17114816699))) (node (node (lf 121508719730843) (lf 123157382692916) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953526453) (lf 9298194940028278063156) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490653) (lf 8707583853505326350344) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889525313) (lf 120957017227296) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10699552943005363372067) (lf 6346391613663047041048) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341871) (lf 9298239994716249522262) (lf 8523341871) (lf 8523341871)) (node (lf 13429788193594314408036) (lf 84671790792716) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277089) (lf 108863462883376) (lf 3277089) (lf 3277089)))) (node (node (node (lf 110511187370119) (lf 3195245) (lf 8707863122861712195676) (lf 110511187370119)) (node (lf 103915728511141) (lf 9371954881531346681884) (lf 103915728511141) (lf 103915728511141)) (node (lf 1958111) (lf 1112497969947000858) (lf 1958111) (lf 1958111)) (node (lf 2023603) (lf 7305631307199385174030) (lf 2023603) (lf 2023603))) (node (node (lf 2214797321) (lf 138548935098396) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026328744) (lf 7084387488397454164012) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12839492374438441861148) (lf 1071977665580089436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792886373586534460) (lf 96767358402586) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52231030448159) (lf 131954281152576) (lf 52231030448159) (lf 52231030448159)) (node (lf 138001528610971) (lf 7896161332227578953792) (lf 138001528610971) (lf 138001528610971)) (node (lf 106993846205060452603936802) (lf 120955406614536) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 141303956119745) (lf 8707800039481580060704) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88255274414894044026257412) (lf 9371720692151699734552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 9372081028500401651824) (lf 35738221944865) (lf 35738221944865)) (node (lf 69826572574827) (lf 8191075021639542636556) (lf 69826572574827) (lf 69826572574827)) (node (lf 3309873) (lf 122059079008326) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 7674737344151785357360) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 8855401009271242670104) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 1112467182681440268) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084202605) (lf 140746884644876) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10470137988) (lf 3391869) (lf 10470137988) (lf 10470137988)) (node (lf 61027123601455) (lf 8855211866882985787432) (lf 61027123601455) (lf 61027123601455)) (node (lf 117661972979858) (lf 1071955128611618852) (lf 117661972979858) (lf 117661972979858)) (node (lf 16443547829) (lf 122055320911886) (lf 16443547829) (lf 16443547829))) (node (node (lf 102265051635858) (lf 126455112319016) (lf 102265051635858) (lf 102265051635858)) (node (lf 846777897163571364) (lf 9372080991117006307372) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12913288357932669026390) (lf 5903597689503081414664) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 70927023726687) (lf 8117459189826991996954) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8191210140077751713934) (lf 139652339056726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311901) (lf 1117010368754810966) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 8117504215927661133832) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 7305703376888051138596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3260753) (lf 8781541995173441486908) (lf 11074084997)) (node (lf 2751766537) (lf 9297933718055750565916) (lf 2751766537) (lf 2751766537)) (node (lf 15302557896) (lf 1112511163147206668) (lf 15302557896) (lf 15302557896)) (node (lf 8657969201) (lf 8117504218126684389388) (lf 8657969201) (lf 8657969201))) (node (node (lf 945853788618670227) (lf 1117024657037197379) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1071961176664227982) (lf 7822284270745919422504) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951430) (lf 16577822828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 8707754993589701623822) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477261) (lf 102266258800686) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564823) (lf 8855301945472603127860) (lf 1564823) (lf 1564823)) (node (lf 70925010329633) (lf 8191047997842755108872) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841393) (lf 9445804907121590779930) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123708011454623) (lf 139654620758136) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 8855401042256591503444) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8120999977) (lf 5903597691702104670220) (lf 8120999977) (lf 8120999977)) (node (lf 3277077) (lf 8191291207615796346916) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 9445795924111591833670) (lf 13355786375)) (node (lf 828759099802157192) (lf 9150449837458353291292) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027399305) (lf 936847138313863182) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011731607728) (lf 6493947546356924235790) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14429642899) (lf 136349643374616) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 9150611973642008690728) (lf 97318524526761) (lf 97318524526761)) (node (lf 1549291054145634328) (lf 1062958375723958342) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727732019261) (lf 9445795893325266255886) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719730829) (lf 138550545711156) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526441) (lf 8265006138411358617658) (lf 12953526441) (lf 12953526441)) (node (lf 141302345474257) (lf 6936714436824497684488) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926620958785) (lf 140748226822176) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1351717) (lf 900806797093486616) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 9150666047623862812768) (lf 12953575583) (lf 12953575583)) (node (lf 13429788193594314358828) (lf 7674539165976971395084) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227941) (lf 129754184122416) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261243017) (lf 3342701) (lf 9445804943405474496604) (lf 110512261243017)) (node (lf 130304812916909) (lf 9298239962830412316700) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 1112511164086730778) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8781370833098833657870) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635278472) (lf 98966650126366) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466419) (lf 9150449846254446313516) (lf 1466419) (lf 1466419)) (node (lf 123709890928797) (lf 1112519965682810988) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067049149) (lf 120956614574106) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614550798358) (lf 14362935382) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126003273486450842) (lf 9150548936441364922432) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 126459139874978) (lf 140746616209416) (lf 126459139874978) (lf 126459139874978)) (node (lf 9482770506747171569856) (lf 8781641058972081029152) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 125905692565667) (lf 8486313005409049673752) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862469153) (lf 806229004821676040) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826438324327) (lf 90169349013516) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424565) (lf 120960238452816) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 122060555403356) (lf 155653)) (node (lf 125905424130181) (lf 963880281621315608) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228420168508112928) (lf 806241099449761800) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13503584177088541573166) (lf 8191093036038052151308) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 900812294652502150) (lf 3482023) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304812884109) (lf 963880282023968798) (lf 130304812884109) (lf 130304812884109)) (node (lf 184725470445649) (lf 1062947929088426016) (lf 184725470445649) (lf 184725470445649)) (node (lf 8121131061) (lf 7674584203072756809742) (lf 8121131061) (lf 8121131061))) (node (node (lf 101165808427144) (lf 131951999451166) (lf 101165808427144) (lf 101165808427144)) (node (lf 1482931) (lf 8855392013067104190508) (lf 1482931) (lf 1482931)) (node (lf 138553499295900) (lf 6051162634893771505672) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224522429) (lf 6936768489915630878746) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521357582479) (lf 16644636792) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 9298167925027583557696) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676963) (lf 8707655911099364409352) (lf 15906676963) (lf 15906676963)) (node (lf 3195139) (lf 8781713116566119088160) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3260743) (lf 8117504237917893689392) (lf 1335431)) (node (lf 15503515811) (lf 8855464059666025971736) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 9395658764) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584210993) (lf 8781442889593360089100) (lf 7584210993) (lf 7584210993))) (node (node (lf 1215988393071165446) (lf 3383707) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 11142328850567594819598) (lf 8264925063722461151272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852499029) (lf 16577429564) (lf 7852499029) (lf 7852499029)) (node (lf 974935) (lf 7674638246268285353998) (lf 974935) (lf 974935))) (node (node (lf 33537319477275) (lf 98967589650476) (lf 33537319477275) (lf 33537319477275)) (node (lf 516153) (lf 8855446057362144362542) (lf 516153) (lf 516153)) (node (lf 1144037465621446814) (lf 7305550239107557474312) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304358887647) (lf 8117504225823265783834) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187765) (lf 1135030264822464608) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108012517094375590) (lf 8191345235418162102280) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3293453) (lf 8781442902787499622436) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3277145) (lf 8707800060372300988486) (lf 1105927)) (node (lf 92919941079177) (lf 8486313007608072929308) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 1153019920293822476) (lf 1630279) (lf 1630279)) (node (lf 132507192107185) (lf 8191345237617185357836) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981059645553180690) (lf 94568200896536) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 35737416622121) (lf 1008916278968844328) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272597) (lf 17181892736) (lf 6510272597) (lf 6510272597)) (node (lf 8389615723) (lf 8707800029585975410702) (lf 8389615723) (lf 8389615723))) (node (node (lf 6241624093) (lf 126455514972206) (lf 6241624093) (lf 6241624093)) (node (lf 9076653869361316282518) (lf 8486466143189543338036) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555735073) (lf 87970057289736) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023743073) (lf 8191093047033168429088) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 864779649745649816) (lf 900805697581842456) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 8486511197877514797142) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1621361844068057128) (lf 7305550241306580729868) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3244315) (lf 8707854084876131860516) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541666164743) (lf 3211625) (lf 9445723872015111913552) (lf 22541666164743)) (node (lf 33538393350157) (lf 1135017067730141212) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712327) (lf 1112519959374577678) (lf 1712327) (lf 1712327)) (node (lf 2056437) (lf 8707556835206096961550) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 95667980976156) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 9298239969427482083368) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255152219) (lf 1062963873282097232) (lf 8255152219) (lf 8255152219)) (node (lf 68727329366109) (lf 90170288537626) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022454295) (lf 136351925076026) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622809) (lf 9298239979323086733370) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976714698912) (lf 8707601867903835865096) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304359002305) (lf 8117414157129253093408) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528357437477) (lf 9297870665461944008728) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 8855473108646722584676) (lf 12819226783) (lf 12819226783)) (node (lf 138554573168868) (lf 6051252709085342334988) (lf 138554573168868) (lf 138554573168868)) (node (lf 3440943) (lf 120958896275516) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 129757271130206) (lf 155655)) (node (lf 8412490009117514285188) (lf 1080973871933161496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 990890333439754248) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114734831) (lf 103363488743436) (lf 17114734831) (lf 17114734831))) (node (node (lf 221195) (lf 3473779) (lf 221195) (lf 221195)) (node (lf 1062952877965025420) (lf 9371909846634584522782) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16175079633) (lf 806241101328810020) (lf 16175079633) (lf 16175079633)) (node (lf 16712114405) (lf 8781388847497343172622) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957988797898440714) (lf 95668786282536) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482805) (lf 9150593961442522431532) (lf 1482805) (lf 1482805)) (node (lf 69825498701911) (lf 7305541231908302716936) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131228) (lf 8707655920994969059354) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014032031887) (lf 123159530176596) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 9298239982621621616704) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443547813) (lf 8781496930589865377800) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 108862657576996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3195211) (lf 8191345257408394657840) (lf 872488965)) (node (lf 1384489) (lf 6641584557038233780252) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 792710508217499660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8657969261) (lf 8781496932788888633356) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745353871) (lf 3506559) (lf 11745353871) (lf 11745353871)) (node (lf 131404458762415) (lf 6862999535715749363752) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 13960110160) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 8781442890692871716878) (lf 2023639) (lf 2023639))) (node (node (lf 6241361947) (lf 117659287601196) (lf 6241361947) (lf 6241361947)) (node (lf 1515687) (lf 7084387492795500675124) (lf 1515687) (lf 1515687)) (node (lf 70925010329693) (lf 8707502788712033533960) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881521099734106334) (lf 9445669799132769419290) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756967207516225564) (lf 138553766936676) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399599773) (lf 1080990367828803686) (lf 103916399599773) (lf 103916399599773)) (node (lf 8121016421) (lf 8707863076682223829000) (lf 8121016421) (lf 8121016421)) (node (lf 3244303) (lf 7674737337554715590692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3277149) (lf 8707854103567829532742) (lf 2617368583)) (node (lf 101716168319113) (lf 8412553052910864777244) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503794375) (lf 806234502782550030) (lf 15503794375) (lf 15503794375)) (node (lf 141303419347153) (lf 8707863078881247084556) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080579607) (lf 105563317338136) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 1117002670025932840) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510272537) (lf 936845484885434416) (lf 6510272537) (lf 6510272537)) (node (lf 8523833403) (lf 8707854072781503954958) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506840682651) (lf 139649654702126) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825541145) (lf 9150593965840568942644) (lf 3825541145) (lf 3825541145)) (node (lf 8657838113) (lf 7674566185375712411656) (lf 8657838113) (lf 8657838113)) (node (lf 70926889590881) (lf 103364830920736) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1008911880453079192) (lf 8486204919017992585240) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523358271) (lf 8855464093750886432854) (lf 8523358271) (lf 8523358271)) (node (lf 1941613) (lf 8707502790911056789516) (lf 1941613) (lf 1941613)) (node (lf 3178785) (lf 9445732855025110859812) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740061028098481635332) (lf 3391851) (lf 8781713142954398154832) (lf 9740061028098481635332)) (node (lf 59927477723173) (lf 8855446047466539712540) (lf 59927477723173) (lf 59927477723173)) (node (lf 1827015) (lf 846775146571595802) (lf 1827015) (lf 1827015)) (node (lf 2056439) (lf 87970459942926) (lf 2056439) (lf 2056439))) (node (node (lf 270361) (lf 126454307012636) (lf 270361) (lf 270361)) (node (lf 132504104607913) (lf 8264952087519248678956) (lf 132504104607913) (lf 132504104607913)) (node (lf 1810525) (lf 1153035865829670992) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 8191093043734633545754) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18144022421519) (lf 117660629778496) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 1080973874617516096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214430625952) (lf 103363220307976) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304224686273) (lf 8781541979780278698016) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 88255274414894044227608610) (lf 8855211858086892765208) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738356162593) (lf 9298240003512342544486) (lf 35738356162593) (lf 35738356162593)) (node (lf 1135039063399366828) (lf 7305631306099873546252) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3211569) (lf 140750105870396) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 140753327095916) (lf 286739)) (node (lf 3154452519) (lf 8855392002071987912728) (lf 3154452519) (lf 3154452519)) (node (lf 106115557105825) (lf 639588116323221516) (lf 106115557105825) (lf 106115557105825)) (node (lf 1144046262788341934) (lf 122055186694156) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1206988891270258698) (lf 3187075) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26941189316623) (lf 6420241649148895789096) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 936847139790258212) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 108861181181966) (lf 16980549845) (lf 16980549845))) (node (node (lf 837756402579759250) (lf 13423149096) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7852171301) (lf 9298239971626505338924) (lf 7852171301) (lf 7852171301)) (node (lf 52232909938719) (lf 8707493781512778776584) (lf 52232909938719) (lf 52232909938719)) (node (lf 9335178535360133824700) (lf 8191201130125690634266) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 1008923977697722454) (lf 68723839311925) (lf 68723839311925)) (node (lf 6913024071) (lf 8707754990291166740488) (lf 6913024071) (lf 6913024071)) (node (lf 3227913) (lf 129753378816036) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 8781650074967428808752) (lf 2483134469)) (node (lf 3288670245) (lf 7084324429206577840156) (lf 3288670245) (lf 3288670245)) (node (lf 15369674953) (lf 1112503466565697548) (lf 15369674953) (lf 15369674953)) (node (lf 70926084186161) (lf 8707754992490189996044) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 679955) (lf 15033172035) (lf 679955) (lf 679955)) (node (lf 1071953480082833550) (lf 7084387486198430908456) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376054807) (lf 14899634270) (lf 6376054807) (lf 6376054807)) (node (lf 991289) (lf 7674737325460087685134) (lf 991289) (lf 991289))) (node (node (lf 2214830093) (lf 131952938975276) (lf 2214830093) (lf 2214830093)) (node (lf 1466535) (lf 7896071253637961613364) (lf 1466535) (lf 1466535)) (node (lf 6510338081) (lf 6936669400828223897608) (lf 6510338081) (lf 6510338081)) (node (lf 9408965512754617893054) (lf 9445732849527552720922) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863954589) (lf 138554572243056) (lf 123705863954589) (lf 123705863954589)) (node (lf 103915996946589) (lf 1144046260170244208) (lf 103915996946589) (lf 103915996946589)) (node (lf 8121016361) (lf 9445795890026731372552) (lf 8121016361) (lf 8121016361)) (node (lf 3178773) (lf 8781541981979301953572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3211615) (lf 8781650087062056714310) (lf 9597689991)) (node (lf 792726454291169416) (lf 8265006121918684200988) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027399367) (lf 891811142040076302) (lf 14027399367) (lf 14027399367)) (node (lf 1153054011731837136) (lf 9445804899425009385484) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10268893319) (lf 123155503644696) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 9371954888128416448552) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120868889) (lf 936857586157355078) (lf 8120868889) (lf 8120868889)) (node (lf 139654890217658) (lf 8781650056275731136526) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 103914654638221) (lf 125356405981236) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622761) (lf 9150666023434607001652) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212065) (lf 9445453616455050592264) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889394241) (lf 122056528871456) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11208532131) (lf 6641539518842936737816) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 9372026971011221946454) (lf 8523341855) (lf 8523341855)) (node (lf 13429734148749317144620) (lf 6493947545257412608012) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3326241) (lf 114361021104176) (lf 3326241) (lf 3326241)))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 8781650099156684619868) (lf 110512261111943)) (node (lf 97318390243469) (lf 9298185919634883772444) (lf 97318390243469) (lf 97318390243469)) (node (lf 1826959) (lf 936847139119169562) (lf 1826959) (lf 1826959)) (node (lf 2056419) (lf 7674566188674247294990) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 139648446742556) (lf 3825475609) (lf 3825475609)) (node (lf 1080969475564880044) (lf 8855274919476792344620) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12839492372788973043740) (lf 1153042462899437660) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 103364428267546) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 17044242358287) (lf 136352327729216) (lf 17044242358287) (lf 17044242358287)) (node (lf 855787295844221082) (lf 8855392024062220468288) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 122054918258696) (lf 15504023779) (lf 15504023779)) (node (lf 141303419248833) (lf 8781587015776552484896) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88255274414894044227608580) (lf 900818891721572376) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862567473) (lf 9372081032898448162936) (lf 70922862567473) (lf 70922862567473)) (node (lf 69826572574823) (lf 8707583855704349605900) (lf 69826572574823) (lf 69826572574823)) (node (lf 3326257) (lf 129755660517446) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8117459201921619902512) (lf 1106053)) (node (lf 11745435815) (lf 9150548914451132366872) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 806229005090111500) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856946257) (lf 7305703363693911605260) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11543879812) (lf 3416479) (lf 11543879812) (lf 11543879812)) (node (lf 61026184060943) (lf 9150359772062875484200) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1153019921904435236) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 129751902421006) (lf 16443416757) (lf 16443416757))) (node (node (lf 102265185853586) (lf 131952670539816) (lf 102265185853586) (lf 102265185853586)) (node (lf 9002857885867424759972) (lf 8265006131814288850990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12913153249393756520478) (lf 6051171642093026263048) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 115457138711704186634747966) (lf 8191246166121964421146) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 1144031966519083094) (lf 33538661785629) (lf 33538661785629)) (node (lf 108203214782563297027211302) (lf 8191291192222633558024) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178765) (lf 7674638258362913259556) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122437) (lf 3293521) (lf 8707854098070271393852) (lf 1122437)) (node (lf 3825606697) (lf 8855220867485170778140) (lf 3825606697) (lf 3825606697)) (node (lf 14228717700) (lf 1071933684510515212) (lf 14228717700) (lf 14228717700)) (node (lf 7583965233) (lf 8191291194421656813580) (lf 7583965233) (lf 7583965233))) (node (node (lf 5704491033) (lf 1144050653250650179) (lf 5704491033) (lf 5704491033)) (node (lf 1450033) (lf 7896071247040891846696) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 15972810803) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708437688) (lf 8781541969884674048014) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 51129505521677) (lf 105564793733166) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023615) (lf 9298023803242437673012) (lf 2023615) (lf 2023615)) (node (lf 6510321745) (lf 8707556831907562078216) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841345) (lf 90170691190816) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 106113677893785) (lf 139654889193596) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 9150548947436481200212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8121098281) (lf 6051171644292049518604) (lf 8121098281) (lf 8121098281)) (node (lf 3293461) (lf 8707800041680603316260) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3342687) (lf 9445804931310846591046) (lf 11208351879)) (node (lf 1417261) (lf 963880281889751068) (lf 1417261) (lf 1417261)) (node (lf 114362699792520) (lf 936826795805245454) (lf 114362699792520) (lf 114362699792520)) (node (lf 1153054011597390000) (lf 6936669404126758780942) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10671546503) (lf 138548666662936) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783085) (lf 8855473075661373751336) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549304248285167640) (lf 1112519963132674118) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68727731888189) (lf 9445804900524521013262) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 846764701413228684) (lf 105565599039546) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526425) (lf 8855301948771138011194) (lf 12953526425) (lf 12953526425)) (node (lf 123709890896033) (lf 7305649318299359805448) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926084087873) (lf 7305703374689027883040) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 55528088969251) (lf 7822131139562495524888) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114341567) (lf 9298240000213807661152) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091621) (lf 8117261023746805940236) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260709) (lf 130853695766576) (lf 3260709) (lf 3260709)))) (node (node (node (lf 756688309476966532) (lf 3162479) (lf 8781713150650979549278) (lf 756688309476966532)) (node (lf 130304007577741) (lf 9372026939125384740892) (lf 130304007577741) (lf 130304007577741)) (node (lf 184725470445649) (lf 1062947928685772826) (lf 184725470445649) (lf 184725470445649)) (node (lf 1859763) (lf 90169483231246) (lf 1859763) (lf 1859763))) (node (node (lf 87971199107208) (lf 102265185058846) (lf 87971199107208) (lf 87971199107208)) (node (lf 434227) (lf 9298023798844391161900) (lf 434227) (lf 434227)) (node (lf 139103322218653) (lf 1153051258992459884) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 122056126218266) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357615255) (lf 15034024032) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126004372998078618) (lf 9298122889031309770816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (node (lf 9482770506746634698944) (lf 9445723845626832846880) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 99517413531813) (lf 8855247886883911794712) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 806234502379896840) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69826438324271) (lf 6493992581253686394892) (lf 69826438324271) (lf 69826438324271)) (node (lf 3522869) (lf 122059750096976) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 129757136912476) (lf 286725)) (node (lf 125906229502117) (lf 1008916277895102488) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421857) (lf 846775145363636232) (lf 106115691421857) (lf 106115691421857)) (node (lf 13503584177088541540398) (lf 8707601870102859120652) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 900812294652502148) (lf 3359091) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 846773498580074636) (lf 1008916278297755678) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184725470445649) (lf 1153019921635999776) (lf 184725470445649) (lf 184725470445649)) (node (lf 8389566549) (lf 8117306060842591354894) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269787) (lf 138549069316126) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 8855401020266358947884) (lf 1532083) (lf 1532083)) (node (lf 138553297895580) (lf 76974940848136) (lf 138553297895580) (lf 138553297895580)) (node (lf 139104664527069) (lf 7305703371390492999706) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282383) (lf 16913072252) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 9371954901322555981888) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789605) (lf 8781442887394336833544) (lf 15369789605) (lf 15369789605)) (node (lf 3227907) (lf 9445804910420125663264) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3293511) (lf 8191291214212866113584) (lf 1335443)) (node (lf 15503581351) (lf 8855473066865280729112) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 12013633548) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926084202577) (lf 7305757406889440149516) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1215997189164187654) (lf 3408255) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 97318524477583) (lf 8412499016312405999656) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804051) (lf 13289021510) (lf 14832804051) (lf 14832804051)) (node (lf 2040055) (lf 8117360104038119899150) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521691) (lf 105564659515436) (lf 51129505521691) (lf 51129505521691)) (node (lf 93696104730989123072213014) (lf 8486529190285791756334) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1843297) (lf 7674485120582419595272) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 8191291202118238208026) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 53328528777241) (lf 126459138850916) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187757) (lf 1144037464077221984) (lf 106115557187757) (lf 106115557187757)) (node (lf 1108016365720617126) (lf 8707854069482969071624) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326221) (lf 7305757420083579682852) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3178845) (lf 8781587036667273412678) (lf 1006706695)) (node (lf 97318121824393) (lf 8855247889082935050268) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468229559387742274) (lf 806229005224329230) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 141303419363537) (lf 8707854071681992327180) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182981059645284696068) (lf 95667712540696) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 62125695688745) (lf 1026930677478359080) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885333) (lf 846775148047990832) (lf 8120885333) (lf 8120885333)) (node (lf 8389615675) (lf 8781587005880947834894) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 131953073193006) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543157) (lf 8855401024664405458996) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313249) (lf 6493974564656153624584) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023743041) (lf 8707601881097975398432) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1008894837821505688) (lf 7822122132363240767512) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592315) (lf 8855446079352376918102) (lf 4362592315) (lf 4362592315)) (node (lf 7449976939) (lf 7674485122781442850828) (lf 7449976939) (lf 7449976939)) (node (lf 3277083) (lf 8781641061171104284708) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740061028098481635332) (lf 3228009) (lf 8707863116264642429008) (lf 9740061028098481635332)) (node (lf 59927477755949) (lf 8855401011470265925660) (lf 59927477755949) (lf 59927477755949)) (node (lf 1827025) (lf 1153019920428040206) (lf 1827025) (lf 1827025)) (node (lf 2007267) (lf 8781343811501069385742) (lf 2007267) (lf 2007267))) (node (node (lf 204823) (lf 105563585773596) (lf 204823) (lf 204823)) (node (lf 106114751766697) (lf 900815594528817196) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869851) (lf 1071971067906097203) (lf 6241869851) (lf 6241869851)) (node (lf 68727329366077) (lf 6493992588950267789338) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18144022454287) (lf 138550948364346) (lf 18144022454287) (lf 18144022454287)) (node (lf 9150449853405299277976) (lf 963880284305670208) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1153045214564941984) (lf 8781388844198808289288) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358772929) (lf 8191201133424225517600) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 55528894308389) (lf 900812294651707416) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 9150621013826612281444) (lf 17114325167) (lf 17114325167)) (node (lf 131957302001836) (lf 87970325725196) (lf 131957302001836) (lf 131957302001836)) (node (lf 3457327) (lf 122058407919676) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286727) (lf 3391803) (lf 130856782774366) (lf 286727)) (node (lf 8412526037914533249156) (lf 1117002668952191000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744801) (lf 1062947927477813256) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203907735727) (lf 108861046964236) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 9150593953745941037086) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 132506252353737) (lf 846775147242684452) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712114389) (lf 9445471634152094990350) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421711769747) (lf 98967321215016) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094107701) (lf 9371954890327439704108) (lf 4094107701) (lf 4094107701)) (node (lf 53332690001951) (lf 7674476113383164837896) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131196) (lf 8781442897289941483546) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606218076303) (lf 131955623329876) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 9372026958916594040896) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099008066820260004) (lf 7674737322161552801800) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3383707) (lf 114360215797796) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73733) (lf 3244363) (lf 8707854091473201627184) (lf 73733)) (node (lf 22542605918217) (lf 900812294920142876) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 891811141905858572) (lf 581699) (lf 581699)) (node (lf 7584194641) (lf 7674737324360576057356) (lf 7584194641) (lf 7584194641))) (node (node (lf 95668115988614) (lf 3211649) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221903) (lf 7084360464600666636328) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376054867) (lf 13959618640) (lf 6376054867) (lf 6376054867)) (node (lf 2039929) (lf 7305757407988951777294) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 123156845821996) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 8264979113515059462196) (lf 1515671) (lf 1515671)) (node (lf 53332690051105) (lf 6051225685288554807304) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445881521099734106302) (lf 8781641055673546145818) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625756967207516225560) (lf 131956831289446) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138605) (lf 1117019164847833190) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040425) (lf 8781650052977196253192) (lf 6913040425) (lf 6913040425)) (node (lf 3260687) (lf 8117459195324550135844) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764852231) (lf 3293533) (lf 8781641079862801956934) (lf 4764852231)) (node (lf 101716705222793) (lf 8855274910680699322396) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023060679) (lf 12013649934) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419347121) (lf 8781650055176219508748) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5838725143) (lf 13423018008) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446957) (lf 8855392010868080934952) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885273) (lf 936847140595564592) (lf 8120885273) (lf 8120885273)) (node (lf 17114833147) (lf 8781641049076476379150) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386186381) (lf 102266661453876) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639513) (lf 9298167918430513791028) (lf 8120639513) (lf 8120639513)) (node (lf 70925010214945) (lf 8117288043145546956808) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590849) (lf 108862389141536) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1008911880453062808) (lf 8855139800492854706200) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341807) (lf 8855473100950141190230) (lf 4228341807) (lf 4228341807)) (node (lf 68727060930661) (lf 8781289767206029213708) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211553) (lf 9445804912619148918820) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188972293469052932) (lf 3441003) (lf 9445795929609149972560) (lf 1188972293469052932)) (node (lf 59926403915789) (lf 9150593952646429409308) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958087) (lf 1112492472388780058) (lf 1958087) (lf 1958087)) (node (lf 2023651) (lf 6493974567954688507918) (lf 2023651) (lf 2023651))) (node (node (lf 204809) (lf 131951865233436) (lf 204809) (lf 204809)) (node (lf 864788446912544936) (lf 8855247897879028072492) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861204) (lf 1153057308252569680) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 8707601877799440515098) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636831121423) (lf 123158187999296) (lf 34636831121423) (lf 34636831121423)) (node (lf 105016045559963) (lf 1117002671636545600) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181475939) (lf 108860778528776) (lf 7181475939) (lf 7181475939)) (node (lf 141303956250849) (lf 8117504229121800667168) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 88255274378863047984037892) (lf 9150359763266782461976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 9298276037806919712880) (lf 35738222010417) (lf 35738222010417)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999)) (node (lf 3244337) (lf 114362497499206) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 140753461313646) (lf 548883)) (node (lf 6912532515) (lf 9150539907251877609496) (lf 6912532515) (lf 6912532515)) (node (lf 141300197728433) (lf 806222408020246540) (lf 141300197728433) (lf 141300197728433)) (node (lf 1974385) (lf 129751768203276) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060967) (lf 7084324435803647606824) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 990890335318802468) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 114358739402766) (lf 16980549813) (lf 16980549813))) (node (node (lf 86871888846994) (lf 117659019165736) (lf 86871888846994) (lf 86871888846994)) (node (lf 93091568025198314593337380) (lf 9298276000423524368428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364451359) (lf 8781280757807751200776) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872510601273245884) (lf 8781496940485470027802) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627843104910) (lf 131955757547606) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221912093) (lf 1035945575461994582) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449927751) (lf 8781541966586139164680) (lf 7449927751) (lf 7449927751)) (node (lf 3260681) (lf 130852890460196) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3211601) (lf 8781713125362212110384) (lf 303109)) (node (lf 31338833158153) (lf 8264916049926136627228) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295834757) (lf 990890333708189708) (lf 14295834757) (lf 14295834757)) (node (lf 62129722499121) (lf 8781541968785162420236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176731410574) (lf 8855274917277769089064) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5839052823) (lf 16577708126) (lf 5839052823) (lf 5839052823)) (node (lf 140754200477940) (lf 8117459183229922230286) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 4093911069) (lf 136350985551916) (lf 4093911069) (lf 4093911069)) (node (lf 1466519) (lf 8265006135112823734324) (lf 1466519) (lf 1466519)) (node (lf 70925010329681) (lf 7305604282303086018568) (lf 70925010329681) (lf 70925010329681)) (node (lf 2105473) (lf 8781713113267584204826) (lf 2105473) (lf 2105473))) (node (node (lf 106113677910169) (lf 139654083887216) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 1144050658216755320) (lf 139100905971869) (lf 139100905971869)) (node (lf 8121098341) (lf 9445804897225986129928) (lf 8121098341) (lf 8121098341)) (node (lf 3195157) (lf 9445624768634053771300) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3244383) (lf 9445732873716808532038) (lf 10134560903)) (node (lf 828755251310133384) (lf 8486367050803601473564) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512009) (lf 1112497969141694478) (lf 13490512009) (lf 13490512009)) (node (lf 1153054011731837104) (lf 6051225688587089690638) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14429659287) (lf 125354526933016) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333678120) (lf 8486529186987256873000) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120967193) (lf 1112503470458011718) (lf 8120967193) (lf 8120967193)) (node (lf 2072701) (lf 9445732842930482954254) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 131953475846196) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622745) (lf 9298239976024551850036) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 90169080578056) (lf 141302345490641) (lf 141302345490641)) (node (lf 70926621089889) (lf 129753110380576) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15235063971) (lf 6862900447727854010392) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 8855473106447699329120) (lf 12953575611) (lf 12953575611)) (node (lf 13429788193594314407980) (lf 6936669403027247153164) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3457315) (lf 120958090969136) (lf 3457315) (lf 3457315)))) (node (node (node (lf 92919001325701) (lf 3260781) (lf 9445732885811436437596) (lf 92919001325701)) (node (lf 130304007577765) (lf 8855473069064303984668) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958031) (lf 1112503467505221658) (lf 1958031) (lf 1958031)) (node (lf 2056403) (lf 8191075022739054264334) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929289) (lf 94568603549726) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564880040) (lf 9297996777246626889772) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12839492374438441811996) (lf 1112518865231642718) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 108861986488346) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882915343) (lf 138551351017536) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004373065261234) (lf 8486466149786613104704) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15369789603) (lf 129751499767816) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506747171700960) (lf 9445669802431304302624) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 95119098552483) (lf 7896017195049270280216) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567457) (lf 806221308240166920) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129856897071) (lf 8781370831999322030092) (lf 62129856897071) (lf 62129856897071)) (node (lf 3375413) (lf 130855172161606) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8191246178216592326704) (lf 1204357)) (node (lf 11342766215) (lf 9298122867041077215256) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 1112473779751305228) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856946225) (lf 7674638245168773726220) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11544002701) (lf 3441021) (lf 11544002701) (lf 11544002701)) (node (lf 61027123585039) (lf 9371720700947792756776) (lf 61027123585039) (lf 61027123585039)) (node (lf 696403) (lf 11811577904) (lf 696403) (lf 696403)) (node (lf 991351) (lf 130851414065166) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (node (lf 1098981675520925874) (lf 1026930677881012270) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12913288357932669026334) (lf 78074452492296) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 115457138711704186634616894) (lf 8707755000186771390490) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18144022470681) (lf 131956428636256) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570810925) (lf 1035951073020133472) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143526567) (lf 8707800026287440527368) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195149) (lf 8117360116132747804708) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 8781641074365243818044) (lf 11074117765)) (node (lf 3288670217) (lf 900818891990007836) (lf 3288670217) (lf 3288670217)) (node (lf 15302459524) (lf 1071955127001006092) (lf 15302459524) (lf 15302459524)) (node (lf 70926083956785) (lf 8707800028486463782924) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 5704687641) (lf 85772107743256) (lf 5704687641) (lf 5704687641)) (node (lf 26941189365801) (lf 8265006128515753967656) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108003719927611542) (lf 15973376110) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754200477880) (lf 9445624756539425865742) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51131384602653) (lf 13423198254) (lf 51131384602653) (lf 51131384602653)) (node (lf 1368215) (lf 1008916279774150708) (lf 1368215) (lf 1368215)) (node (lf 8657838173) (lf 8781343808202534502408) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808625) (lf 6493992592248802672672) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 123705863938201) (lf 6346382606463792283672) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 8855446078252865290324) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1621361844068073572) (lf 78074720927756) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3326229) (lf 8781587017975575740452) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 8191345275000580702288) (lf 13355835527)) (node (lf 33538393350181) (lf 1008916278163537948) (lf 33538393350181) (lf 33538393350181)) (node (lf 876611) (lf 1062947927880466446) (lf 876611) (lf 876611)) (node (lf 1007733) (lf 7305604285601620901902) (lf 1007733) (lf 1007733))) (node (node (lf 14429708439) (lf 139648178307096) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 9150620980841263448104) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549304248956272664) (lf 990906279244038224) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 70926889492573) (lf 87971265249306) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 990895282853224602) (lf 123157785346106) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16711688377) (lf 9298023806540972556346) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474209) (lf 7674584199774221926408) (lf 141302345474209) (lf 141302345474209)) (node (lf 116061638510497148659695712) (lf 7674638256163890004000) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 29140078338083) (lf 7895918115857467949080) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819325103) (lf 9372026976508780085344) (lf 12819325103) (lf 12819325103)) (node (lf 132507057823917) (lf 8191048000041778364428) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309861) (lf 140749300564016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900803497552822404) (lf 3211631) (lf 9445795937305731367006) (lf 900803497552822404)) (node (lf 103915460010125) (lf 9298275991627431346204) (lf 103915460010125) (lf 103915460010125)) (node (lf 22549364817) (lf 1153057304628690970) (lf 22549364817) (lf 22549364817)) (node (lf 1728691) (lf 6493992582353198022670) (lf 1728691) (lf 1728691))) (node (node (lf 101165808427158) (lf 105563719991326) (lf 101165808427158) (lf 101165808427158)) (node (lf 483379) (lf 9371810775139363586092) (lf 483379) (lf 483379)) (node (lf 139103053717661) (lf 1153057310131617900) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719069) (lf 129752707727386) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521357615247) (lf 15302459492) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 8486511185782886891584) (lf 1548349) (lf 1548349)) (node (lf 7315693667) (lf 7674638242969750470664) (lf 7315693667) (lf 7315693667)) (node (lf 9482770504547611443392) (lf 8707863089876363362336) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 95119098552453) (lf 7896071238244798824472) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241696) (lf 9127223304) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 69826438291503) (lf 6936714439023520940044) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359031) (lf 129756331606096) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3211577) (lf 130856648556636) (lf 548869)) (node (lf 6641602578041397330052) (lf 1026930676404617240) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744829) (lf 891811141637423112) (lf 141300197744829) (lf 141300197744829)) (node (lf 16175194343) (lf 8781388846397831544844) (lf 16175194343) (lf 16175194343))) (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 1062952877965025444) (lf 8486466131094915432478) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15101206729) (lf 12013830180) (lf 15101206729) (lf 15101206729)) (node (lf 8389566517) (lf 8191093037137563779086) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044376608787) (lf 139648580960286) (lf 17044376608787) (lf 17044376608787)) (node (lf 1466531) (lf 8486511174787770613804) (lf 1466531) (lf 1466531)) (node (lf 1135030266232471708) (lf 6493884492663606050824) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664395965) (lf 7674638252865355120666) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122608365609119) (lf 17047289982) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504349) (lf 8855473088855513284672) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443613413) (lf 7305757404690416893960) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 96768029491236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 89070240841860) (lf 3342663) (lf 8707800048277673082928) (lf 89070240841860)) (node (lf 15503515783) (lf 9150666008041444212760) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 16577036300) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 70926084202545) (lf 8117414146134136815628) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1215997190170861578) (lf 3441023) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 131403519221927) (lf 9150368779262130241576) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482325) (lf 16577511494) (lf 16443482325) (lf 16443482325)) (node (lf 2089207) (lf 8191147080333092323342) (lf 2089207) (lf 2089207))) (node (node (lf 1946378253) (lf 13423181868) (lf 1946378253) (lf 1946378253)) (node (lf 1515699) (lf 9150611976940543574062) (lf 1515699) (lf 1515699)) (node (lf 6510338141) (lf 8117206978352254140424) (lf 6510338141) (lf 6510338141)) (node (lf 141304358756543) (lf 8707800036183045177370) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625612834976808796184) (lf 131956697071716) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472891) (lf 1035953272043389028) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870067985174806694) (lf 8781641045777941495816) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162383) (lf 8117414159328276348964) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764803079) (lf 3195229) (lf 9445669823322025230406) (lf 4764803079)) (node (lf 101716705222821) (lf 9150395794262824747036) (lf 101716705222821) (lf 101716705222821)) (node (lf 1468220762288046086) (lf 1112473779885522958) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 141303419363505) (lf 8781641047976964751372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182981059645553131524) (lf 98966247473176) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 62126769446959) (lf 1035937876733116456) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167513) (lf 891811144321777712) (lf 5839167513) (lf 5839167513)) (node (lf 8523833451) (lf 9445669792535699652622) (lf 8523833451) (lf 8523833451))) (node (node (lf 88521223397517) (lf 136351119769646) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543145) (lf 8486511179185817124916) (lf 4362543145) (lf 4362543145)) (node (lf 8657838161) (lf 6936696422425988169736) (lf 8657838161) (lf 8657838161)) (node (lf 70927023611969) (lf 8781388857392947822624) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8265006124671624773784) (lf 7895909108658213191704) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592303) (lf 9150593984532266614870) (lf 4362592303) (lf 4362592303)) (node (lf 8255283307) (lf 8117206980551277395980) (lf 8255283307) (lf 8255283307)) (node (lf 3326235) (lf 8707863092075386617892) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1188963496369373188) (lf 3309929) (lf 8781650092559614853200) (lf 1188963496369373188)) (node (lf 59926672416781) (lf 9150548916650155622428) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958097) (lf 806234503587856410) (lf 1958097) (lf 1958097)) (node (lf 2007251) (lf 9445426598155821203470) (lf 2007251) (lf 2007251))) (node (node (lf 2214797321) (lf 13423050780) (lf 2214797321) (lf 2214797321)) (node (lf 132503030833321) (lf 6862999537914772619308) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 1071971072536854608) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 7305649328194964455450) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 34636831121435) (lf 13423345728) (lf 34636831121435) (lf 34636831121435)) (node (lf 1531963) (lf 1008916280579457088) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005126304) (lf 9445471630853560107016) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224751809) (lf 7674737335355692335136) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 55528894341157) (lf 8855193843688383250456) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 9150666049822886068324) (lf 17114325151) (lf 17114325151)) (node (lf 138554573168812) (lf 6493974566855176880140) (lf 138554573168812) (lf 138554573168812)) (node (lf 3506479) (lf 129754989428796) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 140752387571806) (lf 548871)) (node (lf 8412526040113556504708) (lf 7896161310237346398232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 1071955126732570632) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175194287) (lf 114358605185036) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206980094170578948) (lf 3252619) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8707709976289488437388) (lf 8855473070163815612446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131956429430984) (lf 891811143516471332) (lf 131956429430984) (lf 131956429430984)) (node (lf 16712114357) (lf 96766553096206) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008792731) (lf 102265856147496) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639461) (lf 8855473077860397006892) (lf 3825639461) (lf 3825639461)) (node (lf 69825498701855) (lf 8117197971152999383048) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345000124) (lf 7305757414586021543962) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7010483411371519295630) (lf 136353669906516) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 9298276011418640646208) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892455) (lf 8117459179931387346952) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 120957285662756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 8781641067768174051376) (lf 2483101701)) (node (lf 2751782921) (lf 8855193845887406506012) (lf 2751782921) (lf 2751782921)) (node (lf 680003) (lf 1112497969007476748) (lf 680003) (lf 680003)) (node (lf 7584194609) (lf 8117459182130410602508) (lf 7584194609) (lf 7584194609))) (node (node (lf 1204243) (lf 3309953) (lf 1204243) (lf 1204243)) (node (lf 855780697969049742) (lf 8855247895680004816936) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839151175) (lf 16577593424) (lf 5839151175) (lf 5839151175)) (node (lf 991349) (lf 8117414147233648443406) (lf 991349) (lf 991349))) (node (node (lf 51129237069837) (lf 125355869110316) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023609) (lf 8855274923874838855732) (lf 2023609) (lf 2023609)) (node (lf 6510338129) (lf 84671522357256) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099733975230) (lf 8707863086577828479002) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516209176) (lf 136354877866086) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 1144040762612105318) (lf 139101174472885) (lf 139101174472885)) (node (lf 8121098343) (lf 9445732839631948070920) (lf 8121098343) (lf 8121098343)) (node (lf 3293455) (lf 8191246171619522560036) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4764917767) (lf 3342685) (lf 9445723866517553774662) (lf 4764917767)) (node (lf 6789194545579406164104) (lf 900825489059872796) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118210990497927) (lf 846775145766289422) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057660081) (lf 9445732841830971326476) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446953) (lf 8855401018067335692328) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967253) (lf 936845487502917680) (lf 8120967253) (lf 8120967253)) (node (lf 16980598971) (lf 9445723835731228196878) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 105565196386356) (lf 121506572230797) (lf 121506572230797)) (node (lf 94300641436780481642561560) (lf 8855473082258443518004) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 123710025212113) (lf 8191075019440519381000) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889525345) (lf 114359947362336) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6644080675) (lf 9150287705672744402968) (lf 6644080675) (lf 6644080675)) (node (lf 4228243487) (lf 9150666042126304673878) (lf 4228243487) (lf 4228243487)) (node (lf 68726792429613) (lf 9445372553860781031436) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244321) (lf 103365904662576) (lf 3244321) (lf 3244321)))) (node (node (node (lf 92919001325703) (lf 3178861) (lf 9445804936808404729936) (lf 92919001325703)) (node (lf 59927477723149) (lf 9298167905236374257692) (lf 59927477723149) (lf 59927477723149)) (node (lf 1630351) (lf 891811142845382682) (lf 1630351) (lf 1630351)) (node (lf 2023635) (lf 6936696425724523053070) (lf 2023635) (lf 2023635))) (node (node (lf 466969) (lf 136349911810076) (lf 466969) (lf 466969)) (node (lf 8855301943827497320616) (lf 9297969755648862617644) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839366271999406669852) (lf 1062970470351863900) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672121417788) (lf 8781388854094412939290) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52229017165839) (lf 125357211287616) (lf 52229017165839) (lf 52229017165839)) (node (lf 138001394393243) (lf 1144024269400817728) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913024035) (lf 114358336749576) (lf 6913024035) (lf 6913024035)) (node (lf 141303956250817) (lf 8191291205416773091360) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 88255274414891845003001860) (lf 9297933715856727310360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222010401) (lf 9372063014101892137072) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129856929895) (lf 8117288045344570212364) (lf 62129856929895) (lf 62129856929895)) (node (lf 3260721) (lf 120959567364166) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548899) (lf 3473729) (lf 8707709976285125509168) (lf 548899)) (node (lf 6912598055) (lf 8265105198911463276568) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728417) (lf 639588120886624268) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584211053) (lf 130851279847436) (lf 7584211053) (lf 7584211053))) (node (node (lf 94568470126724) (lf 3375485) (lf 94568470126724) (lf 94568470126724)) (node (lf 34637904994319) (lf 8486276985408123666472) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 1062947929356861476) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 120955809267726) (lf 16443547861) (lf 16443547861))) (node (node (lf 102265185861787) (lf 125355600674856) (lf 102265185861787) (lf 102265185861787)) (node (lf 103916265447589) (lf 9372062976718496792620) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364418591) (lf 9445363544462503018504) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089087) (lf 7674737332057157451802) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 136353804124246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723839311917) (lf 1080981571735781462) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449927719) (lf 9445624753240890982408) (lf 7449927719) (lf 7449927719)) (node (lf 3293449) (lf 6936768495413189017636) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 8117459208518689669180) (lf 9463472261)) (node (lf 3825541157) (lf 8855211860285916020764) (lf 3825541157) (lf 3825541157)) (node (lf 15369576581) (lf 999897532962947084) (lf 15369576581) (lf 15369576581)) (node (lf 8657969233) (lf 9445624755439914237964) (lf 8657969233) (lf 8657969233))) (node (node (lf 14161240211) (lf 810733699330375708) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 9297996775047603634216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641372183) (lf 15839158380) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315284664) (lf 8191246159524894654478) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241394717) (lf 98967723868206) (lf 6241394717) (lf 6241394717)) (node (lf 1564839) (lf 8486367063997741006900) (lf 1564839) (lf 1564839)) (node (lf 53332689952801) (lf 7674539163777948139528) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841401) (lf 9445795899922336022554) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123705863954585) (lf 138555109113976) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 8265105231896812109908) (lf 139100905906333) (lf 139100905906333)) (node (lf 7584129065) (lf 5682236762817187397644) (lf 7584129065) (lf 7584129065)) (node (lf 3227925) (lf 8117504231320823922724) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208302727) (lf 3277151) (lf 8781713137456840015942) (lf 11208302727)) (node (lf 828759099802173576) (lf 8855301932278463594524) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912455614601) (lf 936826793187762190) (lf 114912455614601) (lf 114912455614601)) (node (lf 1085498367919390896) (lf 84671925010446) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671546515) (lf 131951596797976) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333661736) (lf 8855464068462118993960) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1549304248956272724) (lf 1112511167039520838) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 68727732019293) (lf 8781713106670514438158) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719763613) (lf 136351522422836) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622837) (lf 7896071256936496496698) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490593) (lf 6493992579054663139336) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926621089857) (lf 130852622024736) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1017911383462019235) (lf 7084261376612771282968) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575599) (lf 9150621011627589025888) (lf 12953575599) (lf 12953575599)) (node (lf 13429788191944845590572) (lf 7305604284502109274124) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195173) (lf 122057602613296) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187370117) (lf 3309933) (lf 8781713149551467921500) (lf 110511187370117)) (node (lf 103915728511117) (lf 9150666010240467468316) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065127054) (lf 990890334647713818) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056371) (lf 8707583856803861233678) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 95668115193886) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564863656) (lf 8265006130714777223212) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103322218709) (lf 1153043562411065438) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180221) (lf 114359544709146) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882882575) (lf 139650862661696) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227824150620029082) (lf 8855401031261475225664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 130851011411976) (lf 15504007331) (lf 15504007331)) (node (lf 9482770506747171700928) (lf 8191345248612301635616) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 125905424130211) (lf 8412526029114077249560) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862534705) (lf 806222407751811080) (lf 70922862534705) (lf 70922862534705)) (node (lf 69826572574767) (lf 9445453618654073847820) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391797) (lf 140750776959046) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 8707755012281399296048) (lf 1335429)) (node (lf 15503532199) (lf 8855446045267516456984) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 806232303625043980) (lf 141300197630113) (lf 141300197630113)) (node (lf 8657969263) (lf 8191147079233580695564) (lf 8657969263) (lf 8657969263))) (node (node (lf 94568470126724) (lf 3539325) (lf 94568470126724) (lf 94568470126724)) (node (lf 11142112670088899641358) (lf 6641611585233067819048) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6241820755) (lf 12013928496) (lf 6241820755) (lf 6241820755)) (node (lf 1040503) (lf 140747018862606) (lf 1040503) (lf 1040503))) (node (node (lf 2214830107) (lf 138549740404776) (lf 2214830107) (lf 2214830107)) (node (lf 1098979476296319140) (lf 1035937877135769646) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 17114603743) (lf 6493893499862860808200) (lf 17114603743) (lf 17114603743)) (node (lf 141304358985967) (lf 8781541976481743814682) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 53328528793629) (lf 136354475212896) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810909) (lf 1080987069293920352) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108016365720846534) (lf 8781587002582412951560) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244301) (lf 8191147092427720228900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3195219) (lf 8117504250012521594950) (lf 1155205)) (node (lf 3825541129) (lf 7896017197248293535772) (lf 3825541129) (lf 3825541129)) (node (lf 125358554284164) (lf 1071933685114978316) (lf 125358554284164) (lf 125358554284164)) (node (lf 141303419363565) (lf 8781587004781436207116) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182836931263069306884) (lf 86871619387416) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 35737416622125) (lf 8855301938875533361192) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553853078) (lf 16577839214) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 8117504219226196017166) (lf 2056315) (lf 2056315))) (node (node (lf 4093878285) (lf 123156980039726) (lf 4093878285) (lf 4093878285)) (node (lf 2023591) (lf 1035937877538422836) (lf 2023591) (lf 2023591)) (node (lf 6510321697) (lf 9445426594857286320136) (lf 6510321697) (lf 6510321697)) (node (lf 70927023808609) (lf 7305649331493499338784) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123708011454621) (lf 6641530511643681980440) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 9150593983432754987092) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1621357445350457384) (lf 6493893502061884063756) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3162395) (lf 9445669804630327558180) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 8707854109065387671632) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 1035937875927810076) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 1112518859862933518) (lf 876635) (lf 876635)) (node (lf 111830139851395718072385586) (lf 7674539167076483022862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642887) (lf 86871887822876) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783081) (lf 9298194933431208296488) (lf 106114751783081) (lf 106114751783081)) (node (lf 1549304248956256280) (lf 999913472794427443) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 70926889492541) (lf 6936696432321592819738) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 990895282853224588) (lf 125356808634426) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12416524441) (lf 1035937877941076026) (lf 12416524441) (lf 12416524441)) (node (lf 141302345375905) (lf 8117306057544056471560) (lf 141302345375905) (lf 141302345375905)) (node (lf 116061638510494949099438144) (lf 8191147090228696973344) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 55528357404707) (lf 8264852997332330070040) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819325087) (lf 9298276029010826690656) (lf 12819325087) (lf 12819325087)) (node (lf 139104396091565) (lf 8781343810401557757964) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326245) (lf 108864268189756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900812293645844612) (lf 3285391) (lf 9445804944504986124382) (lf 900812293645844612)) (node (lf 130304812884133) (lf 9372062967922403770396) (lf 130304812884133) (lf 130304812884133)) (node (lf 22549495889) (lf 806234503990509600) (lf 22549495889) (lf 22549495889)) (node (lf 9224480056518695862450) (lf 6936714440123032567822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101165338640520) (lf 117658348077086) (lf 101165338640520) (lf 101165338640520)) (node (lf 417827) (lf 1035937877001551916) (lf 417827) (lf 417827)) (node (lf 138553499295956) (lf 5239505895649074839560) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304224653533) (lf 130852219371546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 105014166282395) (lf 15436677222) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026805) (lf 8855446067257749012544) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 8117360100739585015816) (lf 7852630117) (lf 7852630117)) (node (lf 9482761497348356702400) (lf 8781650066171335786528) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 125905692598437) (lf 8855301930079440338968) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288176160) (lf 12013600776) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13503584177088541573222) (lf 7305649320498383061004) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3408183) (lf 130855843250256) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p37389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464631a8ff2a1ef1dec8c8877c8f8322543e047d1a3861f42423d0f7108d212e8e1884aa3df1f340d751ed84ce382a8f5c23d234147a63c891e7912a1e728f2c1ff04a5478e1fc8feaa3c303ec46b51df805a42ba8eec02d23a5476e1338fe6a3b3010421e5089860a42228ebc6e70ba94756015823d012242fc16b47bf87b21efc0cb4377860a0f7c1bb51d381e2019a8e8c97712da1cfc4b947bf865a10823d9c7bf0182224c3d951cf87e20b4a8e6c13f028638e23f9c8110fe5472e07180c0a393124c33f4887910e197a42ec02304151f2642e87c8a38f03c446551c58af6174a8e1c87f0f29470625084eea37f08f407891a0a37b05a429990a2a37713bc8dcd17d106946de2bd849b088121c64388895106946d68b88090a3671e443dac8950f691e4e4478793234146c619c8420a35f03b411e806d805a01b416b8793111e1fb28d6c041088146ae07580c0a35300c40168d0a8f6f223c3db51a784360ac28d2c23d234703b48d0c02d00d90dd61828374a33f069c8cec7bf11261f2a8cdc83d0fa720443e9510d8d5644328ccc6e12095465e1f881aaa32b02c405f5193807203dc1258084a3231a24389518f8d9e0dd28c6c0370131462e29980f1035d2ade073806495632adc1bf8ab0a3130d6c21051878a5613c28c2c4a109e5460e1458932a30320443d2517f90fe1f428bec895108d12f635584bca2f7152424251798a9a12128bbc6930e1945d609e84f0a2e7151c24251718f4a204441e8484a2df055404c516d805602428b5c7f1107545a6199867b0b41459e0ab81cca2cb00ac03447c590fe1f128b1c03b0101431611990c4a2c34554048515f84e20bb28aec6e704de05142ea90950125456e2ea9159a27e21328abc309060e009a8aad0950ba921de42c88770ba9454e29d85491eed390e29d8e42a18700ac11e90c2a2a31b542ea47f190b21fc28a7c83d08f945368a6914f0a5e14ec83a514fa29a418c2939068a29b14c42a3853d20b9027e00e809ea297021c0188133011d452603f807d06be03f28a3c183030a0d0a8a2c03b0879450e2a18484a28300c404a90950ba544fe42c8876a27b0d7c080513b81b212ea877c6a707c243ba397c6a70e5d17de360869f0e7217dc38d513986060d5418e4373860a0dca89bc157095144d603387a78f4e224c3c75133865a0ca40cc51318aa6140a897c045225b0244895c79d112a1e4403351298122449e23e91258f4a204441e437387be0dca891c88f0f25434635290d08d7b1a9435e512186b201ea88fc89510e11ae61b186b8a23b034407e436b85fa0daa88dc32901f9446640988a19146228288bc4e702ea042288ac3390851444e0df8426a2232074437510f821242643cd510d892612f2885c821111e1eaa884c851112620ca40cc8191036227a3fcc8910ff1202e451880aa20f087c2d143618d4a0d8435c46b78d4a1ada882c63d0c66189c83551038d4a1ae20cac6910329440634a831e9bb7050c6ed47fb85da190c15c478b8f161fea87fc6a70d9a1caa87ec303075e0d4434a831c86430c0c19050fb86060d4418e41958bb61c320c8c1910672065287cc1a90f3a43de44a87cca1eb1a5438750f38f162062442c6a50d1e0d5c35b478d8f1a221432f50f18ae6168a3fbc81511361fda877c6d10e5d182611286090b4943b634c831e93ff0c144ff431b86060c6a18fc303063d43ae7ec826d1c1143a61378fcea1171b141b4c2fd06d127fe368908a856b1b3439642b385660cdc15a47b9819e03fa114c1d304511c5643f87b886330c0c18c47118e2a198c38849fb8d56035424984ba939b27fc4fd83911399439e352868b14294396348871321c719cc2c650df860a0dca560c6a521bd1ff6349871288030f1c20083250ffa204a50bc6a5142d2ae635482230aee1682215cac11576131455c41038cc619d425440fb82060cb407d442788560ca421350e18dfe1dfc27f90df86c21a3435d50dd970a2f743ab8be0a1b70ca419b825497db2e245f6873b17dd43660aa8b0d807e026257bcaf70e822c32433c101030e0d0a3c3c78710cd435e140803d013543561ac825721a70cdc21150d186ba1af2867c03f0879433619287e311222002510c6a51441432e01f809a94430d8435e48638b8621c444a8862943709cc04d48a991521f9644187e484b3087c2d2425384a60cac12c4a1586c21aea508ca11142a286c2618a20a1930d8c35e4a1786c61aea508ca0f142e13145084a0f8992133c50750c78d161ad2862c03304be430e04890c185a242fe3ce88950fd542f63d090bb90fe212a85cc02f047201a23eec8590fb942de32085e4a16b0134859c29b0149424e01990930123021c04850b1846242be02380688d731a2435c40a581120292856c35f04a142ae44d8886903b224c40e50a98fae22543c850a78c3a174a3fac3250fea1ff645187fca14b092403f50a381ce06a2850c04d01492bfe2ca8afea13f1e6c84ec8930f4d426e07a8342a133224c3df50978f8222543d4509590ee21643d1509383da42463cf87d9911e1f62847c5810ba542361e282fd07020da2845c3e106f542261f086d106ed080e0fb8203004d420e06a84bd08d6420a843c35b037603f210bc5f5042e0a8256ed08717d216dc56e50878b5216b45705085843e1682841c0d5097507f60fa81fd004d) (ReplayFast.packedGroup 6 0x4bfe0b7853325fb4bbc97dc1a925f345fc3d652f78f1e427497752f581f622f2979c16501454bc605880c0a5df05bc051509f809a059409080a3213e023a40dc3df103549f62c4927ca5db08e485752eb81e24502974c79125cf479c8a552e5a246474a971c52b09d94b86140803d012d4b7e13d809ca5bb1c543d052db8f6e1f0a96cc25f01214b5e0ba886ca5ab12c496352d389624b462ca8b94a59f0d6412852cd82ea029a43dc46d10f54b2e258924f256a4b1a964c55d0a052c3e2ca8b0ea58f165422252c5a3ce024290bc6b1242d4b0e34c8320a58302c40938864a57f193495ec6ff0bcd4aee18580c4a5730fa416b52b78076162413a824908820824105869b004601ec07b831ca56b208442452b38962111a958c5e50bd21bfc32c52af804a082a956c58923b14a8e12f8231254647ca8f4d16d23d245923cec79d22d94aae0069092a5530f7440d5257824e495a953c047225700ac0a080ed2256023a952d1e9011d49f613a927ca54747a48b652a182ea028a408c8530a35172640885c8a53f430404a529d903e4a6e8f38094a4bf00ec92f529980a606c40c28183252f221c03d52958dfe178a949c4550b12451243dc0590076115492f9145087601fc2c182450b4221ea948c23101da01aa947c3530d360c72946c27b21954a2e020858908814a262c78448a50f1dfc3be92858d9a1cca941c3e10da21cca940c5730b4149fe3cf9123234549f632185e4a4f700dc04d52798d3644e2085c4e5021549de27084eea13703dc84d524f89c2493a0eec1dd0f0149d68c0808e90f721ec22852738a3649c642b8822a4df161c2f48693088149b62e081e30b7922ae3e488ab0e3949ae349870ea4d3126c0605267903a1e3a932c5e909fa1102931c03d04e6025a930c4950171497e22a805900f94976058812b0211036e06b80db004d496e84e80a2a4b31f143d680a2a4af02c408452558fae07b2929c6dd0c661762928c02100f9493e29384eea49b10ec925c6970b1946de01a81f3236e031a924c059004d491e05c8026a48b1e3c40e8446a487481403d4789818e07743c45241808a42ca91fc7330eed48f620f81ca902b0ff4406c80d102948ee3cd8092a473107c32382f4a46f175491ac45f09e148ce2c2858b0cfd43ce879865ea4631c8c3bd522f8e4a48b607a8886a45700ec02c845500fd488e84c84e524460422914c1410125489e3ea88a6a44b4264272810b24470054400522189ca487e058810aa43b16542245207889247b6300918f9102209288bc039222d45060228066a22f092403d510f8812481a841c02b011d283e2588882915f139c43648a3808a028a44dc26722d922661338890912b01140524085808a0212449d1e7112300c4048488f81220004052488d8da20f841ba488b82ea2194444c00b0145180e2e2829b0c05221e122824d0685220e026844690570744415486781a2219a43fc087228121ee249908290db00c4887486b84ca47b2432c08b222d20b626a8a0e8b371a842cd471d8d3e1c7238dc69f0e35042e045810a888b10b42224449885a1122084c08b0211029e04480a6862b0bec18a40a9811202a2051c0890145111e2168446811f021c0474093810e024a04ac0870129206e182918e901f206c4074811912220b23eac8910fa91e2640887888fbf20443ef47c790221f1a3dec8110f791ec640887b08ae322542b84491912a1242403c895100d006644a80188faf22543eb41d19106074242fc89b110d20a644d882890b3226c44c480d913620323f0c8a30fc10d3e42c834e90a32164457484390fe210a3c2c88f0f0921064478864907f223c4204821911e2082400c89310011e0644987809063224c43d482f9126214232fc88d0cbd20b6444865e9057222c32f45c990da1722414c86b0b9115c642f8570892320fc2484461905e1182404c82d08c1201e4158460900720c42304801905211821a7c809069d1ffe403834e864b200c19247d590020c923c1c7ff064907463ea81d080331e0c00c47898f1200623c2c78500311e063c08018a2d3051c04c50a18112428235cc6a50d7117de1e885f6a20f1aa4883513b892e44ea15ac6a7056918263548608a1e31aa487850c98d4a4322863c6a5218d28563528a1484b31aa412c472b8d4e1caa1bdc30506f50de618283788e671a9c399472d8d4e1cb235dc6a50d751ad635286b48e631a9c39840b9861202e218ec3030639168e35485a28b4f1aa42d3459f8d52167a842c6a92109168635485a08b4b1aa42d241d7860e075a25cc6ab0971130635584c089771aac25d44bf8d5612fa338c67122d1215e43f8856a21f021c09380b1221e025290dc041094e48662c58440a42f1c645f752158d6226c2909c24d048a05fc0bd8342a42303dc126807aa41f12c423084471056225440f520d854a08a2440c8591101482e22d843ca4131c6430152078832481602a9204a3ef021c8fb520580ae0d0a901c5c50c0548062ca85bca3ff00b404251fd82aa46328fbc02b23ed47ee076883d00ce1e664088798a3f31ac45d051f7811e1e963d28811107a11fa3cec79d112a1e44042c0ed00cd020e041801b010947d637384f0a3e7011c8b251f181e214fc0d750ab808e474a108c3250cbe42ac3ff42098422007c104418983120d0a8e1d1590bad2016192881b1009)) (q (ReplayFast.packedGroup 6 0x272a3dc3f105ad4d46507804d26a2209aa3cc047096249cc223547789ca04940845475827a14b427091f4a8e704e404a5471808e1122a37c267012151b6229843aa4eb49d44274499816e1262a35c693095151562a480f128aa1212a34c7010bd5519e2a89378a7f34fe404954658056514aa31c0310f4a023a0c5c0450315518601f8440a8bf1854240536788fa096c9b3545da2fe516e41c847ca8b3449c0475457808a47fa4dfc311137d51569be91a0a8a701149d4d3a900cd5146314847ea25b0114015912ca89f4edc224544d8a9211f2a25c0250419512629b847ca6034c0403d544780761102a22c12901622192a21c1751145510609f943f84d20252a1ec4f70d261c2a290c52128770f9c398543982b2025aa1bc4bd08d612ea1a6c69d069a032c3ea543580f2116aa19d2332359504ea098acb0b5e2b1aa18c045274201a2a17c52f08f950a660d8c3702ea3052a03c305060650a257ad4071c352bc60ab83be95cf2b9c57d8aef06fe2bd2573cae715e20e245744ae787060e4c57348178fca205a069c0d10331033e06980cf004d44d60229135014950b6625804517f550ae0ab87030a0d50a60ab84170e060ef2445d099213a222a3e2c7c510714b36119831103e54a6e31f85e694234b3450887a900064a6aa13c045009a342aa12c04d2791508e06c8026a84316cc4c1541f841a199418e50178d360c7a7cbc26f04da3e5a7d4cfa9202e09a47d04fa984c6097c7d4492b925a24ac2648934a79f1b049e788598dda21644524a7394e6507c50284c91419507e26684cb174129ce5c98a0309aa2e62200c2c304261002054c04d0151292e5398a410712292aa0ec52f0905506e133826104ca37f2a0cc63f0bc5505e3c5889ea82b202c44b54138b7616c45d65411809a01146bd540f808a01a2a06c12d0125502e02293c8a813017c8ab4bbf816228425ddc0b1025228425dbc2d30fd24282508d2cd105b425c43244d1942220b426884cb098e2efa268cbbb09a22f1a416c4d3105a13345db54078962387aa02c63b08fd500e25093faa803171440053ff8c6a120292dc04524b61e6a9fec2670c3a17529fdc14127b64fe685e84eea7ef138440353f5809a11229f9c53b08f94fc6090826701254f868f3909d27c2023a9f7c07d00fe086c85653ed806e4cfa9f5c15904ee02729f4c35f04a945568aa8094a7cf052c08a53e5a40a01fa92ec4e524b94f8e250924ea7c3000405153df906a4f768f393db8062050404753d9808e111a9ebc7310e560ca433186b6a7ab0f4438d53d38036008c107443fa1ce2b0421f53d18efa1dec3448a14a6db00cc2c0936ca79f1b0438d53cd8e760f2c1fe4ba997522b2c56385ab15892ea65d485b90b662e9a5d4cbad0b5a2ea29e5c63508fd4f2623f938b01494f1e366872ea30f13848c3537780824dda9e2c03304da02429e1c62108fd424e2c09092a70710b49c153c18b2a4eea9dfc047277b487431093b6a77716fc9dcc78710494ede9ba847ea76b1b5427f53b382961402973d2e710694ec62a493a923a54ebe09d808ea75b00b49d5c54921564ea69be847ca74f055496f53a589ca212427753a3a24647fa9d0d25b0f1d1186230939fa17613b29cec27505ed4e6e01881270162023c3cd879f273320743db9396a72b052c9ca5397888e4cb426580c0a66f493c2709336a72b06040e45393894e4e46252867ea3f700b48fd538f81da03029c6c41f05ed4e260b2938908f94e2e3d8883ca71320cc84e88a2a70f150c23e53858fbe21e29bfc62d26fd4e0e90e85c510114e06419847aa6ff00bc976847f26fb1e6441e537b8e46148a9b9d37323ed062e015818aa6f31bfc27f53078b124c1a9bbc58924154dc63d1879b0fba207422485b10b5207b2962c02b26d64b149b85375904220da9b8c0470f22207c9b85373808e023c3cd879f103a448c9b8c4490b6247ca9b7c02b26db174c84a8090a6d700ac9b4c47f26cf4494048536589ca201a972c02d25c94d8e23f8893912620d29b0c2d1014e1fa684e87e8a6bf15d42b9802708a211ac89d535d88d627ea9add09d26a54d6622d90cea15342a40f653578962146a178c22b05e14d561238206900744fc4015353809a028a404c82110114d463d892eea64f03c4993534f8536029a40dc119103604529a6c03726814d2e36e854509e94d2619e82b0a68f03040058066a68b02c498453438da20f843965341829e026299fc27b01354cf64218822a5fb05bc29692fca677160c2c3867ea673011c016921d24ce474a99bd0bb08c14cd688f90a6a66749dc97787b1109d4cc612988c0a65f00b402291d30f1e427497948118f822042996c4c3088d4cae0b288a2a653039c0169134a64f011497f5325829e2c32991c4b1172d4c8641087c2943700fc50d531f8c3a21fa06ec0dd097d429e2e290a6a63b4b9c40f46918d22163298dc12109ce05a428d885310aa1f0441081090016111a98cc7bd109d4c5e1ee8374a62b014c88b5313898e06a2988c03900a64292987c497097949de2969276a61b002c060530b8062023a922d0ab008e12c492252e980564ba4855480f901e197a984c16909ce04220c5c133254a474a0c4c18b03114c1e13a8208a60b13940b28109233b46740d4525989ca059492c8108a60702bc0605301804608328d5c4a12355) (q (ReplayFast.packedGroup 6 0x13345e5534986724d22affd13f0bb157f605a8026abf70c0c183820cabf317147ed55f782b20a1aafac6212ab9076e23f916b05a100660ed8018ab1718f4ac555f3867a0cac07e55f18496090c1a155ef8962576a164c2c9057e2a8aaf6c0d10685473e13291ceabd70f7415855e9804a081aaf3c26523ad579689d802689df13942774847835e211c27a55e38026031a277c12509dd578606880b50229577e0a68286abbb04d40d747b381ce4d1408f80b10f65576e0b484e70a355766aec82d6a2b751d4373915aabb3447c3f555d78e322e32aeac14f022d56be04595aeaba7054408b55d187f20b5aae7c13903554abe00e92aeab9b0c0c183820eab9704e40a28f6cab9309a47c655c788260f0aae2c17d022d570eae1812d028a3cb2ae1cf15025e40f27b1c141027e3d8aae0c62522e50aa6ae08f94830b0aa40c280ac9a7313942708d38ab8309a47f455bf827e3f8aadec2e1228d56ee13c87090bd556e629485411f0156de13c94faab6b04ec93b55b39eb214d47a955b18c4211eaad7c4e7100156b6023921cab37091cacd55ab8a8614dc80155a986120c1408c55a78a6e153483a52dda5ba031aad2c24b00f5120e29b8482ab4720d4a4555a18d62137aacfc695063956768b8808eab370c5c1045599a5ce4f0a1bdc3bb02920deaacbc5690a0556563848157226154ee38c89b4a91354ec41948198e762062966c26f2911100601a92cc868f0d1c200535f8cda4d7a92cc12524b14c160929304a44b022c91252238116488a7b2d0ff1ec94b5e27392d6a6e700ac9b9536d84da4db2301c61d0c054576043915ca93718eca4d5473805651caa06c26f28193e5e1338f96a1d3099c8744571886215c2248c42f0921074617f81d0aa170f2ca8555938d1a1aeaa15c55d285548860959220ab2300fc21d501786aa405a886c0d5221944ee355913a937726e44bb874d1375563e20982f688af016422b90a4ab1b052c281558b87f20b4aac4c8352899561e3849570ab0b138428d42fd82c2046a085c30105fa042aac1c4b12b031ac45cc557f82fe10240e4557da40a01f2abdc573210955e62a98500aaef039c05f557588aa4512ab9c459228955c60a88504aadf05241b6817f022548b6ab7807d245a01faab7c05700aa426c4438082aadb06040a48114aad70a0c04d556982be239aab3c4e127f5559600587cd0f6a03029abc53326ad558e0068446a9df0134a7790b4a14b00e48525561a2864494a72555f906a4fcaaaec5951359556e2a494baaab35124aabc7c52689555614390caaaa714a423e5551808a4bbaaa7c4e109e11e363c688970dd94bde02292f723a54d1608f9344aa9b0a042f4554ba29e1e643de9346a5e3047c978554991a613344c855478d1a1ad2aa2d17d223e13bc22f85d2aa8700340f647ed8fb21fb2aa0c61b08fd0bc614882f0aa7f16544bf553d8f2a01aaa9dc42d2a4554e62bd8438aa6f03ec4605535808e4aca9d1d3a30f3d516e27790bb28b554ce9be91a2a24f14ec89393daaa6300ec22a843aaa5f08e4017949caa5b04cc993552b8ab6123aa94c045298f531c8595527811201349c15525892612e2a91c4e1100154862e286170ba5547e316847eaa3b035407e4f658e6243bc1ed83be90331b0440c93cc9dbf3b7c0ba8f64aa371b1437655198dd650541b4480b9016422aa8bce1904da404a40cc8190dd554563b3835d2205544e1368f8caa23055ca82550f8d121ad2a86c3e50e61542e39d86c10e391fde18a87f707f9542638482790785496e92d9082aa0f1a2c50b5091a12207c20e3c553038d541638185028d1f0d4c34c8201063d0d5e3478356aa07012402587d486af0d5c35d431b86ae1a3c18d55018faa1f8c15050fb8d3643eaa7fc64d0e02179aa7ec3dd21bd4b7696e8094a9f71c242f3444f81be113c88654f98c52121285fc2d3217e0252a7bc14f032153d6358899ea9e71a3450b54f1809a53be885921ca9db260ca75d0c91442020aa74c7b110b5539e0ba8865212e02a2a72c13b0125538e168834705a5538612e91cea9bf0564a6054dd829e025aa6dc263028a024aa6cc53b0901535e1888950a5b300cc96c549b808a08f4a4d54d58122479c41a9450a9a71c1c33f54d18f3e448c8d254cf942e0732a66c13f0129532e12e947aa993490414d87e8a98f4e8c3d547e98fd20b42a60c03d2981531601e827d0135530e1f8813d23e1530613e8096a14704dc85154bfa24620dc8bd54bda6fa1212034c04700d10c661aa8318a97703ac0d454b9809a48720d8c053231a06c405654b789421362a5ad1b909e152ce9738484a96320fc41b54afa5ce11fa0b5c04902d6028a9d0d3a100cd52b60b080e3038d52ae02291dc90bb1d1c5b6401b80362172976c02f25d947b68f69470a9531c645f054a78ae6167aa52c7190d622ed2a51c06b294346cc05f549fa4ce01aaa4ec04500d311fc9be8068a93711fc9be9164a3e711fc9be91f2a93311fc972d2e5106d42be02390af24ce48728a3c053049a09148a380aca7bb4f743d451678826459a51fc4b1147d525e0a98277012d05ee05a817b022952561a98318a927054c04b5491a17a024aa47c24905ed52368b893daa91714a424154898dce17148aa548782de50c2a42c61b0901520e31d8484a90315240789452a8ff229c38e547d8506) (ReplayFast.packedGroup 6 0x21bc4398879213220743ec884123022c3c0568189179258b46eb8e31268a37aa5e4c033012a07b4770800d24392c3e16c82e1161e38348a58f4c8ed300ec2e5805308ea01ec03f84550c2e1604ba180ad2dfe11cc068911d0ca65cdc195832906aa16940c98769178759a489f883b08fd1da62c097451bda38b471d85330b2a12c45e18bc91686158c3b48433062255c47f057458b02185c2e280330ba621bc43c881d230202540998f6f25aa3d9aba1c5810c2e0a44b73966910de44fc418883b2c7e56c42ca85491e995b9e2c086170b8a383c01985d310f24604b738094ae8312c404a96ad258d19d633a870cae7f1604b8341b1a1360a940d8573d806a04d4b9d5557aaae5072b9dc311017d5ce62588bc4ae6f035425f5735a3ce20d48bd571980a6061484d82a52e3107c618881f0ae674b9ca265091827e0c448488094ae6321c4b34572f8b7e5b8e420883690ab12c40b495db09ce048c42988550f822084b718108ae5b00dc19a8341228e0b6404d572b9eae40343168482ae5342ec9f14c1d983a306c1a14c27984e30941a156bf80725afa587c621161d5c9e9698e02ae4b1c543ed57238a3a1c646fb93571c6d5c861ae84d0ae3f18dc729571d8632020ab8dc1271e215a9607184d8a077050481d569d8c6e5a72b3ac17d2d4901de03b9674ae33014c05681b505e95c5e20f855d03995c562588444ae1709e4b855713910217fab54c2790c9a5aa2b88c511258d5c3e31094629f9b188431b8fccae1b014c05681b505d91b3eb13817d03961584b86811b0cc61b3c9418a150eed5c3608d811502920dd2b85c64d2d815c263849656ae0f09b443fc5c50c2e21faa69c7032cad1be637c94d2abc30544af057059fe609b47c55703aa263ff2ad3c5432b4d15162a2905c9dc304cc7704a6f94a629bc39d8a709dc3049c7704a39872628e28bbc50122ee140ab80caf716155bfe02980ad05ea5bf606896fb86b603f2b7cd1330385325663f813b19295bdea098bb1175616cc56456f5827e049c69955a18a8e5682b79d4b920215bc629e95a0ad2b092400d8209222e0c2cb4a56eface603fab42c209255e5a12b76c24704820d0aa3bc17f06da20aa444c165111251dab75c4e509e55ba60ab841304f21c241e195bb0d1e563aae4d5c91fc15b9e0998f4eadcb0c4451e56e380164aca031c1e90016018c05f56e19ad609a46aa56df826604fc6a356d786565b5a493c92705d2259ab6ec553133d40ee09f903aadb70e4c51e56d98d7254540e656d786520ae26a9c5490a8e354a8c3c6e1230d5b560b48e5eada71b8427a41a5ab12023a0cfc19f034a4e82b68c47f0c2a5b3ea0796cd85e22252b65c29104560bbab64c7090bd15b1e0b79352ac130d8c07e55c1ac1221c4ae056c588ea11cc82956c388e63d4a1efc119022a0f7c0cb56bb854e5aeaac4d1e72b115b0620a82f6ad7f0c0c1838206ad7b05849a956bb85560d0ab5cc26f1ad517d685085f527e95ade0998094a207440c35b868d0a095ad63cc9140ad67448c975512f8122479c41a879b213a44bc45181a108f95ac613881512d5f4abc08a56ad903a1e6ab55d2e72a81067641a8833106e479c84e91232106228c0ce9140ad53105417956a78e2e47443a08747133d5a960a481c2ad474a1c9e88a150cc61ccab50c41f0ca20bcab2dd65b0129582636f9608ab3709c4acd569fac7e220441d9540a2bf104c8af569d8a6a11ea880c3bf22020ee2b4dc27105dd57feaff87a2a2731a6489c5699a17613cab4bc05908a15a5607180c8ad27171430c85d0ad23156c281568f8b8a185c2e8568d8dbe1762b45c13f1fc14e8602293a0ad1313842765687824e397ab42c3a902315a0e22f84eca2c318642e29160ad0318c49b4567f84de3a428b0c6df22c1582630c9608acfb0a44176567b906a447cb35565f8826597ab3cc059214959de35286a70ef959d68ab909aace7073406881c8ace31b543bf566f8ca2599ab36c81d141d59ae2e2861b0ba959a62e2861b0ba5599e2af848eaccb1eac4108a0eacc7052c0e65661a136490ab2fc27105ed4b360a292ccacbb09b473d565b823a0722b2cc32b01fd1a7e34f86a10bfd595e0a885028e4f1c9c3be5655824e023ab29c61b26d14c4e2619312aa9f14b4aa75651882e1dea415c14b022d085617f882a83a308540e8564f82965712b26c1410dba4552b25c23d215d592618b8342844b08942d2564780161122860d0c128dd59160ab8506ac87097c7c95493807a524ab1dd63b22d15906076812b018158fe2e28600ac7b45642ec563b803a05f40a38114ac7303fc0e553818c364e02b1bd41d2c6b4dd4959563390e211eab18d01b0b2a40baa49c27d292558be13286e70bb158b62ca85beac571b9c09884f0ac531d8c15a562782fa4f9ab12c8372839569601c80f72b49588e43885d8a32b048c0738311232958862e29522ac3f0fcc7ba561d8dce211a984c7c12611467e0b4919f2689586e09a80c0ac331714403561787e2577607595dc8fdf45fc3f7561587b61cc2b08c49b029e025cb088504ac2709947a5561184b64542b07c0092a45583631a826528f528be0ea85788347068c517560b824606bab00c08b2c0158262e285d4ac0f154427f5237827a48dab02c04323b90a6614c8210ac0703f403d560189ca5002511ca2317ce)))) (q (q (ReplayFast.packedGroup 6 0x4fb42c681d728c2009c254934d01711b3e0c1846f194e060c6448189030618842ca86a50d525b9c4d789ad04da32e432686b1198506262348caf0307014c4348183031211d42378ff4836311bc2349044830711a40c481830d9e22bc029818503611b3e0c486cf108129be9c285d2915f11d470b484188ea11cc80646cf8d9e062442084750a5e12c477f8f570f8f1f1c9a248418d9e060c0c484750a12385c9f68b0d269a404408e90072e5646e49f146cf831229ba0c1cde308ea06247ca847508e6062480681890076014c0c286cf14de11d42398eff0a5e12c4457825b04da0aa480884131022058405682a50306426c03d81cb2b7a2102408c4e71022495a457c1270062014c23a8095115e292c8f38161200e20d4056941d030618b48084de3831211d47ab973314dd2c3e8a591e7106a5122537c4751ffd292e0a0922910db5ca43d0418980a60624434c03b22ad1f7e2df87df10d1130e019943e85bf5d2c7a741b789c22c3a0c4c053031206140db81b1806e0b7c0d8807a85bf014c0c2972d110d06de23481b685b316542588992836f130c0c481b72636188416c846f1bfd0b6698d805308e600c401d846f0d9e3ebc773941d0162049c273883523ce45f43e0809527c60424b828fad02c202b40c1c053030a0a9484d929700f6060c16c82df05c2070cb6181ca836f130c71481b708de38320dbc621006a014c0c4818508e611d4525846f015a451c0b0818302fa00ec94b929901c65c64b8681b704b629bc78d80b1024e21b404a84e50f3e378c8244a6f84b622bca0e883523ce0254914813f1e323c3c28182790e06194a525c03500a606240c28473054a426c01d846f252e01ec0c182d905be0b840e181cb023a1494ad8883523ce45f404a97050bce3fc427d8769a7c63fba261ca4b09860624239805300761b3c53780ad228e058494c807b01c65c340db825b0ed200c4ba58eeb0162049c436809509ca1e7c7e08de38f6e49a42804a6f8c421654221805303120614239847505220a9484d85a5252e01ec0c182df05c22a3c0e585252b6220ec4198881103a181496385171f21292e7c684c380765aa40298189030a1654221847308ea130c05682a52136169403d822b05b20b7c17081cb0a4a292c31095b1144a20ec4198787103a170426692c69497072c49895c92e065ba4420cde30bcd130e01a805303120614367847308ea060c94c8887252e038c84d9719036a06dc152861505da096c52588412e9629bc0588127012a1e6c3cf91e7103a1edc41a92c70182130c23d4a6f9e5e193413c85df0e623ccc7898547027e29ba420c5950b8a16042e9886f10e644fc40e884110764b1c2de84c908f5292e12d86152dfa3ff432682790bbe177486490df06323f8409f8311149628ac2dc8a46adfb17142c085d32e0e21bc093881d25aa3c92b61c4fb0bcd378e38085608bdf11142f7941c8d9f014c0c2847308ea05f405682a521364a5c03d80b505be0b8436741899bc606249f68f931bc611bc7c596c30311378e23481891bc64fb4b7e846f1fe55bf60c48de3219611bc12d8f4d0b02185c2e28e290a92174c43895b09bc7062423996c30b2a110c9f68de30c423ff2b61c4730c2e16542218de3a19600dc02984751bc602b4ba296c300f60b9c4d64de3a196096c23a82a50b4a378ab61cb0d006e4474068832b0652064c9a6810d004e075c33c86650aea12a4220418988d211bc0c496c31c1952a635894a8ad870624b54ce0f10b711ccba58e128f8f576c3e3885aa63711bc7d5418983124c6cacc8f3aa6373e340c4c1891c5256642378f4ca24b44949e14e2988de3fb20c4ce2903113e062b48f810d62151c5eb4e298c4252bc583d74b2d8506260c482691fc23d3cb8880eb2e064b5429984b110464c6c4218ef709ba1364358849b094240047fc86ff2ae10626ba781891bf11da6ba58e0283135d3cba1846f00761da4b7e8473160e38cc6f58e310a6e06223e1d2231089062602984731c6237ac056816101d638a412682450312375c058934509ce1f0c3e087b710a65cf4b9196a91c4938a60298473015a01ecb4f911d2dfe0d541b182790c9a38942b48e3706221ac45a54b07ae861da4ba796fd08de00ec0298473015a11d4ba28b072e9637c2583c4730b2a1524075974b2b62392c41a88330f6a207490e800b2e7a38a4b5482790ad22c1ab7ec46f08ea0a942d28e0d0c425bf2ba7d7432e9b18849b1574b8c425d26b1292d4ae8f562404857439c1e5d0c7c6574584b2169403d832b22395d0e7a7846f1fda00cc09980950f36207496a971188e63feab7ec5951bc726b416e8930979314442ff4b0f89624d5c93892c68ed3171423784690ed22c3c5e4861b2dfa37fc6f1842d0b2a1524ad88835107620cc440881d0bfe4b1c90e80092c3211cc2888e02adfb186ca578f3a9793544c7004b0f84b611bc029826d0c2e16045878bc9015a38342ca8de500765a7c11585bf0f0e20ec8bd569f80f65bf41764bc98c2e09b4148969f1c192c3e2348e0e8ed311bc3b48bc9161e37e2b12c8212c495b9e9b4800108fe4dd490e569f8b2a5a7a5e4ce011e823eac0438031026602543d1879b1102207430b85c5085a1654a0085ff08e65c447dc4b0f8062594a3b4c5c500a611d43b4822b049a0914237825908e6185c2c096e70ba6) (ReplayFast.packedGroup 6 0x306cba795a9023a556c84e80a31146010c4348bf4aab71f2caad5757aeae5d6461a9753aea620cc9c3575986620cd4082818f2eb15d6e01b9248aeb3047c0b2810511be4a640ae575786620cd4082818f2e8a4fac0b2830311f2286c643975586223282994d17f183b047caad41a599025c3464f833306620c9c19a9329183a309c62681212eaa069412d95890125069609096bf190e00cc0d257558242059492d8bfeaea7427484c8888aea30c14184811aae9f058418283090236306aba2c331064e0cd4ba1c333184d3076b868c8126520c141848c1d2b52047408d81612e8630548a597450f415d0e1988333064e0cd4ba18c26ae8b45fcaad5743a296496c3cd909d0146010c4348bfe983b0ccc1988327066a5ccc60e572d84ea5afa9add35b0f355cae18383030b12083ab02c02b29014ca664f8c812e1a4ca263bc16118ed4ca69f68bff189a09ec04e932911464cac0b09605224620dc9c38c77029e31a263bc3050612046c63b5605807e5812994c03f22ae010c99456d180561e6c3cf91e7213a448c41a96d0ad7f0924b5f570dae1a3202b94c23923455c8e11c88c0ae3304cc07390830f3e448cb3d571384d23282b88c58d08815c3664f846f00ee0c9c19a80f917fe039c23c970b88b62332b83c03f004d5c0e07388beadff554c41a917d2dfd5816b029156adff04dc9f1545980625162924c30706124922b7ec14f2b515b9e02392e5a5ca4e1ab62c02d29015b0e0298868ad6f0544ad456a9a3f611f2b4fc0eb118d546e343951aad270a0c04b525981624962b3dc23923415896004800f280156f63e581a8830b04f40c255a38e063f82714c46f1c5227ccb558e0c9c5327cc714549f8b661372a4cc11502a23f82a3cd0630a5a41a29fbc57b26b142f685e84f4a77700acb2953b584b2529c55c820a9a9b1c64503d713104927ce4f98d4d140e432c13d8f54940f353403b8d43115e281c79d8d4d93e6353499c93b4a6374c6c8655297a7ee568a6a6c07713e6353450393bb28f252646b890cb04b609dc94b8d6aa9334fac6b5858104d659a489f883b278551e69dd80771aa94eee30d9268a76b432c03b931b84f635d298ad28d1ac54c469469004a5cf01dc6b8529984ee432a94bc61b0a861b9cb3d847aa4d3011ca4c4d4d80ee35bc7a78a07005a039c16f8f8c940f286c4f9c9f3140e383a505c45b23b1281e4f980771ade4ba47a789f393e6110c2f680771a9a1654310937701f6116c2a480eb140a28245058259294e194c3b689e5140e16e450652578dfe09d42c4864d0bd535366a68077277e3402913c041088215ec9da85d09a9b56646a6520d8a8652328dcc44326ed451e01593aa9a9b4efc8dc41df83be1e024f9c07713e635347a08d5d25d238026a6c077277e3504b998d0293e72f1c4f94d0fac4a54d2684d1ff26fa5502670c55109fe1dec25287210cfd27ce67089f300ee342468091271a9934268a3844300ee03ec6848d0f0a8603ac22d8621140a282c326856a9a1300cc09981a493e7338490680771a02451c22185ed01f603ac4f982790e12116c2ca8a09294e17a24f9c0771a0203ac07d914708863424188845b13e548366709599237301dc6a15147a28e01dc682514780ee3e14888d7331aa13e16019861b1f0709b49b449f393e60c842c3869b08713e0627e85e29ed712c4a9a87191e27208c42b85189bc7063408a4ce180ee35ba661c9230632230a5e3c02f178d32fe87f8bb2996b011c9c14bc7847242ba518c42d09c22024a9a49bd8dba5a4a457c5950c2e08e42c093bb28e1216e13b814d01390b7e0238239293e487216cd21d2222174a0d8c9bd063228c20c4c143030b1b9c27a418389c251e203bc475030a32fc0c28183262211d403b81890362115450d8f6b1c6a4b9ca2496c4836306240c284750361062603b81850306092498a84750886062416f84791436216c6fa8e510a924a2c983910d06ae49e4b8584731ca615a416c8e4c90b70b7c0c180770312061498a847508e6038c12497331efe3e0c258852f25164c1c24d927909b25c2c4218f8510725a7216fc0770312110c0c2818304924c5423a84691ee641ac9459307221a0d5c93c970b08e641bc2b490670a720b6635884b1178d06260c284750306286c70b8189030a11d47ab82a5a5ce547a0c4c18508ea11a47ff4185830a11bc653818908e60614ba58cb48313060c239818508de4c4422c82d8830b062403bc183262a11bc02995a5030a092401c931108ea01dc90682a503a6529c2cf915f283d06260c193110312115450d8e0d0306286c16f818910b521062398e1285bf062423481831436383a0c4c183262211540c488af1e9906260c48183262a092401c8475108222bc16f859508e611e47be928b04ea1624983820b06ae49e455c970b1f0122beacc818890832104583818885bf11e416f4841ad5606260c1931108aa06242348fec8313062442043ef87de489a420c4692e21062623482df0b2a060c234931501c64b542588533104a208c440884309b2126c945818904b6060c124803900a63ff42e286170c020a44b4f80ac83134b5440f91e700625ada0c1c183031211d465f46cf82fa02e216cc6a90d56335416c8ce0831321040c181890d9e22bc2398c38915f11bcba58c2e908300ec02981830cde19b4330833f0682)) (q (ReplayFast.packedGroup 6 0x177448d405d988a01746264869a55a313c227c07310d101760148cb7089e0c1c184802700ba010cb61818f0cd20ccc193867d060a31dc647824f2b124a2cb95825b0952593c8f48c0717f25bd49cd9458991f31dc22783070612009c02196c3189e0f348f48bfe98ef113c1838309004e0174b61822b189e0f3463b92c517f6300e1198c0298ef323c6634c4f860e0c0c2c4820c889f313c2278c77190d113e62783070612009c02e96c3064e0cd45fa8c2d18424a2c956844f01fe03b423988d1096230da627d6c32e8a0c9c19981d9049e55ac64f8bff04620c0cbaa890c989312a4a304c45989a00a41838309004e017403b8475197a31145ff479da51a5d12014cc49189a00a43ce8c4f196d31be20983b8989f010401d8c6f189d320e199832704aa063c13c841305de18543218c0f2a5e3262637c291031e0ccc1938bff190e0954a4d952f193e185413c841305dd313e020803b17fe321c02288950f56448c85c479d807e5d12031c54109e900a601f833306620c9c19a8c2718de3124020803b005250b4646813f2746420a014cc6f189200a4b8980910f461e7c3ee91230f6e1e746278311027e47fc00680628f3b5c4c637804500521e72624cc4918df00ec5ff4c4988de11d465e8c45a77e32921e6cc9f04be321a0cfc5292acd063e1998327066a067c15d83cd031e311464196c3181a31248ab8041192e093c9f04c49879a31140c796c3181a320cb68805d228e3362622c19f2da2099c44993cb033d063e0c7833306620c9c19a8c27079a067c6378c4918ba099c659883523ce024c9f8811d2b523112659c19f079a31bc62e863522f63122637c19f079a32dc31a8c812e6a067c64083cd196e099c04893f1000231bc634488f906a20cc8f3909d111d319e9e4800126d1249660a81652e9d0f360cf96052b165bf41e689250f461fc46338c9505a2251449085dd0ce225042d68942992b32f414d8c4c98cf5bf449291e7106a3204241847319652496b6889252c0a32040cf82bb01264b6464a811d02425adc897827f18cd0f362e5892506fa562cb7e8cf30e6a1c0431f8305060625844aa894513660f3436286872a3133ce492819f05760cc41938305060610a46798709077a047466096052da2024c8f388352dfa45e46404cf399025bf464a91e7106a067cba8914319e55d468f388350a9a520aba1c7330ee901d603a806f004d5c1e0998c80992b5b444929605192a067ab68c331064e0cd40c79742ab172494b028c81031e067c14896fd2da21c24b83958b0fe220ecba8914318695d460cf8c812c0a0a44b83958b0fd6479c49296d10e12325615d809325b2047464a827f225d5c1e49296d10e121c04b7e96051902063c621956119e55b461998925033e0aec19882b10522063c193830506065d4431f8429077609fcb838c9b2da2310ab83c19f2dfa0a44b02970719015d46ba896fd033e24940c7958905760ccc1938251184208cc48d5751924a5814640819f060a0c0cba8809325b2047409083c104fe56a46335751adfa1e92b86c83508fd5c1e2a6958b22d61212b7ec63b033d5b4631d90c4924b067c6408ca107e20aec4928331064e10844ad85df0c7625c2492c19f2c0a320415d8331064e108465083f1124958160c7819f2c0a5d141318ca0ac0b063c1998331064e0cd4613819f04be321cac4c04104fe5caaaadc58905094ca601b956aa4b30974650512f86620c9c182830307720f043808428831f063ca62955b1902302c0298043189a4964ad4912f18d21eb40b29328a4b3302c029818f008605340ac9258aab7556c64353e181f24f82aadcc81066a0c9c07c819f06660aec1278bff27c308c4972c0f1118149666408cb118d24964626528984b6432a92dc02d19df18ec11e8068831f3284677819f19020aec1988327084219dc334833506060fc40c78b0d129e256c38984fd12d203e405e88ca831f067c64083f119de0aec1988327084219dc334818f0e26256e18283030343253c4ad838912e9063e6058053033e0fc41988327066a0c1418196fd031e03f4586894f12b623f44658389034225d427d896ca25f028c0b28c68991f301c1188c8e99df31dc0cf8c8105760cc419384210666321c65083f104a208cc4884c7b87260e0c5974c77807e0a04b9541a588be13ca0cfcc9f2e1a32040d2819e98d74a243094c0b807e455a0cfc19f18990bf61368cb6833f302c0cf81650242513441a93e11065067e60582fd009a067c6358c7718de2fe2635c19f181656246358093023a56a2637c305061256a408e80930f364274bae419f9816096c0cf8cb704b609b45ff96bf190d067e015819d2da211f40cf908285fb302c63782fd2c0a2fe217ecc6f18160bf4ad44c77805644ba17ec11d17fe0c1418482fd24b531be6058c6f0f3631acad4811d011e024c014803304b64924b5f8c8e98d731ec9e28c672d7e09c412d8c6b0272024a637d09d060a0c2497280a302c231bc02c886898175d5c6778c0b18ee4b96021886898df046c6374c77a13a028c0b0975118d1306e13996be981733bc84e955b2eae306c6058c771145306e60d8cef060e0c24972975f00865c1abafd09d060a0c24baec2fd01454b96bab8bf9008a4b92677d55b10664e1ca8f8cee83e300d40f8575984ee0572aadcc1b2eae5bf46344c1baeae) (q (ReplayFast.packedGroup 6 0x50c2a00c873214d1f46092930502ca000c0d487d125d54e06a009380ad6700ac922561b87b2108a408c1751021425e9609097288553c6a9a92b5a56a4f8aa0ac3111fd54ea605884e5005a5e6a942d4f128192bbeb98948495d304dcaa546f1808e4ea2377c02d2d66212232ec16f2975100e05881290181046624a8118873f1e7c1ccd1230f6e4d1a1cac39507320e841cd8b3a87330e5457d839f15d10e561ca839907222bba1b5c6c50dd650541b543ff8dde197437843e587ca4a12191c40306460ffa595c39d071a2caa875c0e72c352cc68758f8687030e041cb838f16615e9602c84550076497c03f89fb2af65a5aa24d44927164bbaab3c03b2acd42c601790b0af4700ec22a8059010146760b4919ca2031d048804869808221a2a8dc3892a354fc612f93f0acab00c4b2a572b833627caadcc42d2b5d1ece01687b2a817150cadc530f8c5a502a227c153089d15be020972a83a315bc0e840d981b24c3a671c02919c54386b3b90e0a94700b4a515347805a4d1abd0c7a923ce4b62bcfc7870f2d1e4e11e8792af3b03ac97f53f98a7e4fe2a76c6b129d90b7e01782deaf3712848e093192c81470629d91c0af3300ec1399566af2f051c5865795961a5e4e08e954aaf2300b429d80ed28a55e3e419942eaf1b05d4273852f24e55e2e4468522af1314bc7f25787808e4d5e2979356a96f149ca5b578581124274400800f25dd46769a28537023e039c8ce563f8c3658fa2aac5551fc95e0e21694009e073c0c03b8e5aaabf479caaf57818902126c8dd56e38c5208cc23f85812dc658b2444c835111220cabbfc7250ef55df629d847d2a8a20d2948c02f25215dde11e9776aef70a6c9e4577988fe4df48a050a9805e42a4a0757778c765152aa5c02d0a7603b4aa557758b8a200c8535773a31a49ecab9869708b200ec03f807d03fe06f4bb584a92ee319e42c6576f85021792bb6c26103d95dae24785dd219d4ff62e293fcaed3188c862c29b21895d9e33c86650951590e3588595175956d6ada95aca3d71e9c8f546918bb61a42a8cc1c52a320722928d0511496412a5f6c01d24a12e3e133964296df2e3c5f68b6eaecb1ac45d844c3828a130abb1c2671fa15d86258862f17895d7ea5c918f2ebb185c2ca963e8c1b18341f2872c9f530074010807e9f2f3e5c7d4401f8046007c03f4bf382825cfa5f8c3d707c6072a5dacbf1176a2ec43a28b6c97e32fc43a0875717652fc65b7873d16d52fb65f88bf317d95d5e5c789ba97e72fc45f94b8f971e2fb45f89756971f1cf43a28739171d2fce3a88bf297e31d5c3a08bf0aeaf1cf439b8b8a97e31d345f851018e6e1cfc5c14405865210141ee91008fd31fa405254bb8a6652ea97ec13725f949760ba925d212e4d4a436d3db028221b2baac0472a6a56d6413879923fd4cceada813b2666213c0009181275d5d46270852f2805559eaba845500b24d7cab35635824e51629abd63508f949c6959927126ad5d3e24288372246515ab9ac14f25bd5c4e297847d26ea283a964c6ff25915bf62bd9460ada3518404e85e10a095ade0008137001646aab3cc2832871552e250954a91131f0484e8888acb3171430e95e6ac8b03ec45f560583024f9aac5ca170ef148c62ab9230ab130a0c94dc7012535559eaba924b2a6154661ad80fea85b00ac04a4577829a5302111c2230aee168aa06c16526a548d691a85d6a4e712c49398882a80f1ad435e8665065616825c8c5892ae52e165c28b9117021d145f053f184d23f3a5c8c7430eb62e425c2c7570eaa1cf45c24dd59c4e04ac6ea53e1ad4e268a9dbc33d2cb1035e06b810d24c1492631b8feaa2f31624020820aa25f1bfc94d412f825e023a7c1c12d04c60252663c49701b202e2659c91b12220b1c4854c99a76e51c2634c4552cf11e7664c8cc71f0631a43ce8c8698d311fc41a91e700523284a068c6919653e0e316802899e700c48aa479d8052172c0c786770cd20c1418184130f3a09c40ab870b0775331e0c78029194a20d48f38cb3280e31a4a068ca098d3063c6218c689967479c9ed8cb0994b547c0144c998052323e31680331f0504263e0810899071c24b224c038472300a63bc23d293931be0a9947c989f0c445574c4586222552621c14b2b511e761828303082609c41dc444f860a0c0c13b8c6e80bb051c8c64029996e00a402e844f188a310c0ec8bff008a42e411c878f2246427441b80a505221e748f493c319065c4a3cec79d188b310c5ff8c9f0c7654ba621cc8710d30ccc193972b189e09d412b47fb84660b42227c029089e21a4643444f805231142278333064e07641288c9f0466115433e8335097a19a419386bb060e0c2448a891d004e01c426688c0889f311422a8669064e1aec33d83330b464a343fd8c2d089e323c3588c77188619344d685b31235323e4d7891d0b2a16c461e864313611fee0c78669064e311435d867b066611542d1805d014200cc22787fb26d231dc4d785b1123931de2d785bb12311fee199833104b65c4cac784130ff5313615c82ec988b00a433d866906660c9c1828303228a311462680332492168c4bf86bb130616bc2d993691302244c12d971305d6176c1dd4c4da51a19ec3348333064e49242d18c2d12fe165461e8643130216bc35d8982988b0764199832704a2327c119891297f3) (ReplayFast.packedGroup 6 0x26ae334867b0b1a122421e49a98c8a19ec3348333066a302c02f8a1b12de114c867864f0b1925be4ad8caa92bf30243278c0c92b7256c48b8029031e191430a879d12be15ec5e1495f92be30844b1c0412bf60b9cae6495fa1b231224adc6450f3a07644a9c0290b96063c33d8669184a4364bec4917850e32f2322c64508d2245a49ec02b2c95247607f84d0922f327c1438645122e32541998331056e116449e491792a6245c1998331050e0adc32286770cd20c9c4ad895f18ba2fdc325823d0e5a1adc632891f15522474553848d0e7e2a8a4afc91706660cc414382b712be08f448f890a92bf256c4a9833306620a1c15b86450cee19a41938c0f181a0a6c325872d0d6e304448e848d129724fc4a3873f1295256e48b82870c2a256c4af8963181e2fec5fa85c50ba621bc43c909d230242cc000809092c708f4022890f187a3254861495f98c22fdc6258c1522da4254853495b850e245c1998331056e191430a8335123e302c021805f08a6256c5fb823d1541256e5ff823d0fd1254e1438670925f0a6c49e491f992a327a48ecb1f15ca2c842ee85ab1639245e14383270666094419882b7122e327c0ff8287192a248248bc645064e0cccab98256921f0a6c3f4476b906e11fa322c287195600a42e586568797171443788310d3e21e43f9909d0536180c85980a705a6538c1e596250a2a540c364947e889f0c141818aad07122aca211c30506062ac4182830307060e4c5554287af9e306c3348333064e0a1c67197cb0c92191412b86b719f6334411e86b112390a1e14386492efa0c9c33482870c8e1adc60d8ca50cf619dc199844f14361c3412a858d0ed616042118c9b191a1b7c48f476b860a0c0c4a9895f125e26ac4d482e9071233344b74423860a0c0c2dc858112c6255c4db838919190a1e60d8bff194a306c2118c9f0cb60c9c1998257060a0c0c11e8909121a243c143891704fa3f841bf838912221dac48f49178cf619a42c6895b19250a1e11e867b0cd2063c0cd8c030b1a245c63f828698070c144878303121a19dc334803d292645bc389891f07123282211cc1b194a1914193833304ae19ec3348c05084653142c68c8b1806256e2c0891688473f7433b866906620c9c182830308461c3466286df12ca256a602c3270cd21adc19982570cee0cc41818cb1298a108c3868c05047a24744868911123e0e4c666c74d1fd532c633d866906665f242c689190b46114c4894c0598225f146024c1b88ce32c465297d12fba32c4be88ce30cf60ccc652975b0b4619a41938ccd0c8e306c35b858d19261604bed57ddafba306c64f57dd831e19ec334858d2fb95f6ebed89a4afbb47f462457db925e26a417385b3123132c6652861508ce32c4be6c5cb2f995df60c78caa9963432cbed97dd2fbe15ec586811d19c632ac0c791fd19621284bbe57df9816433c03995faafbb0aec14357db8cf619a458694c502b25f662c68c48994b119c655974511263292bebc58d2ae55f562bd9572afa716046104bfb8af61604afd8bfa989715ec2c095fb18955f462e5864300523332be7c5cb0c825f360148caaabf70104afd4919923a24642d58916989319a433e8c48af9700a46048641181931fe2c097c118fd5f2611e823317f55f1e076977892cb25641bf8964af8b0fcc4ad57c390e24ffabe0c15316195efe4cf89a10e6e268abdec05700fd5eee19b82508e731ce453f57b984ce3f52bdbc66f0951090e01c824296632cc41308df8af6b0f641eb8a60925324d42678928a79f1cdc9e74b8f971e2cc2121c24317c95ece68382391bf5392609581271c915c6e29e85271c9d298602980ac91e723c4479873711dd28b65168a6091d313244744dd19ba2048c0968de49ba3374409c8edca2a714bc8a9499982863f82483c13f1f9d23fe09f8eae8a2f145c4cc89070a1623fa6edcfeb1fca14d47f049998a1a143c4cc4dd5855e11d41584be787b2064a53dca7d0e921cdc53d4be583a6082a56ecadd17ca0504b8d4be595ba375228bc9a31322145c4804a81ad2e11b455c46a58d4a1a9c3ba4a7d94f229f439e8a80945b28b42d98a5e95bb04fc0948dda95ab260c2dc89128b6b16d456e8be715aa2f92562d7b3158a16c45d34ac5958a5ece2d485b7158d11361ea837480b7016c056421d889a12f210cc21d04310fee1e383faac8300b42509640af6311fc9ba8882af5f110c2ca84b10b4a5cdc5ca55bd82ca222cade57ad88d65e920cec02b03395eae0b7852d09c249ca851c16f0a5a55443d6917f21455ea60199128af4f011c8fd5699a3f6547aab2c16f25fe5594a5d55efae263f92a5bd39b2c6950ce2588823108652da9e8c16f27414c2602693bca4e31ad486386890bc5027e0a7827b0c86027c40d85e6a11b05bc9a7480da6a6220c286847c8433086401343fb857e423440683faa20715d401350e3896214c426b50cda46650cc33f869b041d0d76866829e83e70d7488141eb805e0192002c1f3000a07aa429c8531f3a08f46af4853846608e46bf41698a66139c0b495ef24e2214c00593088cc7198c87152358aea075a5f1cb4d06fe2e0a56dd17d223e48d256cd69910e92b5e9e882f495ab16c456c45b58b6a2b5456b85ab15b52b562dc85b317c516d62dd85af0b6a2b5276fcedf1cdd04060308100af37194435e573182ea))))) (q (q (q (ReplayFast.packedGroup 6 0x12de2e284b6923f099c853886f10f242748c090b3000251ba48ed7691f9d245e294948c90d34d4c9c5951e8feb040ca304109a88605d427380b102121ea2396c2670e5a3d523d3c59513351cb6396825f0b123cea396c26304b61cb47a887a7224e3d3a3d3d0b71eae118c2348f4d29de39aa399c23d12151cb6b648f4a8e1b188c11e94c88d6f2c048f28ac88cfb12ac9bd467ba37611ea33bd53308fd19c6258852f0a3519a6022940f0f4e42ca324d39f10e9191606780fc8bf304fca2c45f3a3f611fa2f7c0451a11169e316952e8adf190cadb44bda1965d6458642d98b8a185c16c44b78c2e4db2227c2391e890f2617d83c90fea0c520d1c1a313cd10de1f195ec862b1a1c1c98314843300ec10c9162886b0ed487a40df81be508a212c493286d044624a81110171108e9708589251613f4aa643cd89365bf21dcd0cb2bee2c321a3c15928f90cd62f687350c3e1c6465f43338962117c297833310ae14642f885f9283a4dd422243338962208c41c85ee866314c47b54309883e48c2183c0b12609078e64f81e3060b0c1c1828caa860f00ec0c184672ae6116421d846522ae010c33b83310e6603e424780770cf619a4193867d066a1aec254855b0ab213e427b80fd010609242c695b7084a0c1c5b78c64860f5c1c07c88ef14f63214bce8cf6860b1e740c14255816259020f3c0e70622231a0f1cc9f03c609540c781e71955095612a81e786660cd4231805f03ce455a12ac25503061e746048cdd18b20c0e022912a84ab060c621879d18123164639802b01da049c952914083c711d40f1846f08d2116a0f1c46f0ce203e423481e310d2338c12a8cd319ce165430b8baa84ab03e417e41e38ce203e43348333064e09540f142fd8c5a26020f3c67b0666168c33483270d7603e402082552dee079c22d42878b5e2e620c1c28705fa30c4234828705fa30c40c181e708a60cd422c83332811079e22c8333064e010421b825503cd060e14382fd01f230c4234818308ca30dc33d867706660cc433e833508c6119c2478c2d098230f42d387330ab6307c0cb8925060d060e14382fd18620c14184818302c2119408d942883070a1c17e8c31060610ec01d8bf5186a03e4231848f185a11942928183186d0c1e2588a89151617cc54343038cfa19a425442fd8cd219f401f8c0b05fa32ac9468a1b01320c0c18384f909510c1e07c8333066a123c22c846900bd0c0e33d86692e210bf62318caa85f31e448ff428792a6286c61241e781f219ec3348333064e114c35d85a30b69078e35d96f681f30a1c12d81e701f2078c2b783cc83cf03e464f81e3050e099c65b41e386660cc4193833503c6309c14380f904b60ccc193927b04ae0c1c64341e385f2172c01481e703c632aa0f3c0f9050e496464f41e385f25d14637832705f2192c198864101f20a1c12d8333056219c40ec8251060a0c0c21483bb0bb6078c234891e83c70c0c25e81e303ce2a7a17cccb701f20a1c1308c9e81f3108c612828705f2193c17e82f90c9e32dc17c86510c9e19dc33484350e1610d4143825b190e5afc18382eb05f21c34143825b0c9e19441a3830506060ee427d82f90c9219dc19386690ca21adc198872d066a03e45ff8cc11902039cb5388dc886b108c143825b060a0c0c643830705d60eec612826f19410c1e18383030082081a211d289050d0be6be6828725120be4643828719c609b4612434788260d1a17cccab06660cc4193833514361e7461342878c8a10d403b82f9123a338c434891d05f200a43228ce30c9a33ac19386690d6e0cc433b82870e5a19c42118fe104f210d403b895f122e0ccc12a8c9304722a5c54e8a9b0bfa1d0454982e31529108e32282f90846193c65b44238846191417c843500ee21a4671442386fa191417c8029086a01dc4af8917050e19ec1998327124e169c25b896f0c9e1c3412a8c97047216542118a9715be0ba4227492788de10d2386c6770cd2193c328870c896f0be4014864519a6193c66c43478cee19a4182830307760ee40ab870a85f310d4234843508de0be44938cd285f3172c14386530e6a10d4322895b05ba11bc17382e90ce201dc48b847312c62a944d585950cfa0cd4260818f03360be4182830313522da45638b95163e2cfc5af82710d460d1c1bf84b71fc926a62e586690cf616344d489ab0b2a2e9a552c645086a01dc550c46f08b526ae4d58c2c93532fec9dd97d292c719ec3348273007e1634905495b886a256c2378645219601dc48b89a917ea30b4ad688af103e308488f89630af659a24d4c2870ce2191421a8077122e26a457f89aba776301a4d4c91d0c8a10d403b845a92b710d448e892708de334a493c645086a01dc60489170b8a1854ad688af103e324c88f91c512c5247623484358c8a19ec334843512de193c48e96bf2fad24764b786450c9e32dc322896f086a19a4327867b2fae19144b784350cd21944327867704e21c3422c8cc119421b7c4c244bd864e19a435b8aa5164e16cc592443592b632ac4d4974517fe191421a89630af6245c25e85c50c2a4dba25ec4350082191419386690ca21adc1988677050e1cb43278cfb097a0ccc19a8453281112f649389830e82261a21ac3330c8a0c9c12a864f0cd219ec2c686510d6e0a1c33889ab17520c9c33e8335091a114c21a84bd1239) (ReplayFast.packedGroup 6 0x4be48cb48558a6621525c7c6371fb92d7e5c7813516bd2fd67f582631fb92fa602c82270b452f0ea9a96b5104d2ea630e8267121e0a6c00090c0974f1364a58847c886f0d7c21b4b9989fa49aa5cac3e90c2a0b3c65943cb8c3a0f2cb354b8f9ec62d7c0a18dee96df092c01c8083003e0d541034b5f96be04cc09b8e2696bf3d8c6f44b3180aa57f2593c4550b4507961a281e506292c96ac88b21aece492a58fc35f019e01d407f4b1d83f6525258cc1bb23112c561ac82e508410eb61a883ad08412bee3d280929557140c0814a9f8b121792549c03328812a261118026950f221c5c78e14910f2e3c598476b807610ea383ca89150d1b2e19e82508d731504be192528a0f1394098826b2c7a13c221bc21b086d101613f85ea87f709fcb6440d397b22f6c3a68b7e815702ac09380d31a5d0f8e2ae950486ef1a34a6740d381a6049c54f8ef6830f1ac487180bb09b9034e09981271dba2aac1bb925f023a04fc0188a930576078c3b580d3030e01dc77984130e0e459c0e184f70d6a05841f186b11e6e399c4348f2087c7263c05d88d886ef04fc0938ef301a604fc09381331dba2a4c555811d0576078c018876b030e1ae403b841306ee1a9c63e8c470a8e4f842a984f718f254c4b898c7086ef2aac09981271dba104c15d81e306ee034c09f8a93023a00c43b581870d7203d401d8077110e48b422a8e571dea2a4c09981271dba00c402683e31e6e151cb8986b12dba3cba1f1c62d26d24f2412d967c86ef04fc0938ef30266049c76e8a9f1556047409f8a930576078c3b5803101a6061c1bb84090d720f8c79b85470d6244a44c1825b00f2101417643e387c602448f388350c5a12042a38f0086ef1024124827106ed0f8e204825b04da3b8c1248377acbe0bb41558652830f1cd42ae97170e06107c37e86f303923f9c1bb81610a0e061c1f183e71fca2b5c2978a170c2a267c4b6893f12ba268c9b486b30d960fea283c03b05763c0c636922d08aa21a478740d3823a04fc09381331dba2a4c55582bb03c62c6457d855d0392141cb8b8077094e44c406983e72b152bee08e812702663b745498aab00ee2bec73391311e665c4c79095312aea11b4bd24afb823a04fc09381331dba2a4c55582bb03c62c640188b1515f52c6615d8413081231b4781803b226248b47f284552e263c3a58ac11d027e049c0998edd155600c42a38b150c6e46d258ac88504b6571c7794afb962e151c58a855315f52c564d0899f0e9a25b257dc54721de18dc242883523ce024412d8af11de51dae57d87092b2a5ba420982790ed60f0c578864d25060d5c58b8c7d1e723cccba58b14962f1ac44dd89b70e7625ca58ac87b1e412bee15d8c6d1e0621ec7879713009a3f949de84711e292ace8b892d895572aac559812700622bec57ec09123ce20d4a024afb84ce3bf257cc63504ce4da2572d0c72a8e1102559c127027e3bcc08e812702663b74549803115662aaa563d1e7106a50ba559d5951566096c04891e7106a50bc77d4ab3ad922acc04891e7106a1c24281852528be53ea559c58904be3b8a555c1271de12a7e0a08a9f024e02ac5558d2e955b42742e28801001e42ca555c133024e3b742318aad0ab604fc2328ac70bda2aac55982bb00ee3c0c7308e5d22ce12c42ca957308b25cdc56fd4a717292acebea846508c62acc2348e611cb24b541339335103d2aae08e812702663b745568465158e17b42ad813f2ae611642bd848f123e5a445558aa91f9d2aae09381331dba11942ad845908c600ec21d84a5097259bca758a7301c604cc0938edd0ab62aaa563c133024e3b7409f811d158e118c2ad84671e2a3c7c79891670962116407b97372cde1af45cc86b11e712b1e22c855b091e119cb488aa91e292ab609981271dba04fc08e8aad158e2b7c7f38ae508ce3cd2572c4631e3a156c2f694ef1e16459cab9846508b2529c797973725a52b7e231855b08ce5a4438486ff2db23c3c78a8feb0d6253bc30f8fcf0c9e11945ec85311fc92b1e09981271dba02ac08e96f5154e34ea559c4691cb92ab609f812702663b74556811d08d22a9c7314ab18d62438a556c4691cb5281e2ca8a072b5902ae05581271dee118c77a84652eaa3bea555c8cd12f659bc2329737219225e4264898289bb1ac429884dc95531c243818654954f1c24b484aa58936137a54fc1271df12a7602392b30b2a3532545c25f26d102ae09380ab15152a5ea5680a28ed7190c2f340ab824e2a5c77f8aa5027e049c0998edd152e2a7c08e8ef11de6096c0768413154e1c24ae3876b153a0bb4b6485050156162480b81c2953b03b401893c30c4220d441b97790f6a448c8ff967b00162a7472a4aa781da00c45538aa91cc61884bbc4aa98bde395a553cefd1a12011c2378ef48ed708ac34791a12b76448c30a876a954b049c54b974d1dfd2a7e77f80ed28a21e4c41b4a9da516162424d92bb04112a5e0768127152e2a6e23a8e56952f51942978a9588e23bea549c1271517050477c4197865a0ca40cb4a8995122bec39b8af895131d0439d8b14950f2c6457e874d162d26ae2218595294e2fa24d4c45f0ba125be27086dd25c5258e118802f0cd1257e19b832904ad0f661ec819692b7589c0be8021015911862708460812f09ec04b4953805e4eaa493c52909c2516a492c49b2a71)) (q (ReplayFast.packedGroup 6 0x3bf477995e708be4702a82c49f08f2110c14092ad24f6116aa81c1432a95127e24f9501a1a63bc254ac62d0c4240d224fc49f21a63b8c22194ad160e2a5477e8e572dc611d477f4a95809a53bca248a951dfd17262a18b06893f127c8698ee3006e501441a87d70f6a08cc2519495006e53dc779449fa4b6127c69744a3806a050c12e8311181a53fa24fd25b1aaa501441a87c10256042c21680b1007e172c92d883b0f0e1f5c3da917d0c76110c11994ff2a022c1c2a184ef0936127c25194610af6312c2e185bf0d3a164c2e45501a9ee35aaa7fc25d062246daa7bc1532d251a6634c9460a99f0c4484a8790a1a7434c9f954c9847a244aa58d0d308fd52b6be09554a92b00dcab5815d013120b6026882ca60b503431d9304a9134bbc29b909d1066520aa3fc63b046651fca3d8fe2a2d745aca65547f8fe220eca02547d8a8618b44d4545f8c7e3f72a2dc62d0c7640b2a21d0051f1e51069bf8d70a86f42e47e25429a912554aa11c6e72d06579a8b5d16b22f54e7e023802d01ce4e7c8ee4b1b857a2c6aa0bd2691a5d50262389002a7cb1524b0b53ab80ee3a5a9d4c10308694e7e8d992f0935326a49c5c3cd03094e0e86b9004a2eb01dc6d349a98dce26a48ba4ba78a922e9c6e4537ba6a2380a9b6c54d0a6e393a5d3c4b101d62e9a61ed1b318794d962a48aeea5834b04a26534381d65cf299ac5cb05760ee2990c07707714c3e3da973ca60b4e2c8bd52e3960e11e407d80f12e154b069c5940ca57718a48d8c3f1236212121fac6c31fba0fd47e752a58f221ed4061525faf6a2c5292cc0af18b1494e08e87bca49b01dc8c695df24f548de0a6918ca4631b9c2a19143106a45f488f9236a41f04dc3de42af855e184a905c835107a45f43da87d309ea030c1c981ae98170fc4a658c0b035d1ef618887bca3eb004c0f851c38dce00fcac8843d093615ec8e18184a29f053458647bd8a861284075914f0f7a030a8f1c2bb161a577c86551758dce45d28e4c6a10d4611128e2c0fb01d6235a8ddc3f12c1517d68ee85f50f1d46c641e87d32bb9467e18884a1233d46ae18880c2a33f03ac06146c387e2478a2e4d17d024a13948cb84f10d8617228cbc08b26c9465629d948ca2e300ec12481d4a2c310cc94a451f8a3e1b4e1b786d2a2af09c4b6041d584ea4a2c2c484a50bd21bd40ea48178a5e44a2151c3fd102e0a8a391c7230ac54506a058f7aa26b5254b8e508f8c5a423a7b5c58105b12c1e5838f4d1cd644d42388f6aa26b01349de8f56a25718a4bbd5115816220b641692a0a2171b9c87550f5852218549e450eb8c5a547c2c0962294df425441a445daece110200bc01708ba29bc0f650d3906a43068be8bfe960f11d45834cfb8b0208cc67d50b78b02141a583cf4d160e3d5a84ac7b50fae46da848c8490f6e030a6f4c26d04d637a27b5d7131ea53c8613b94389e0714349ec423fa61e21a41e78c990b32011c9de847f106e448c41d87870d423304150823f0fc646841a685c29ccf116cac84e63827e420a714c5890bd517ce02385f29c4f4df4aa94def828a47d2658c6e72c66175211ac0ed0a5e514a116c045005e5274bbc847f279208b411a8833213a028c0658cb09a9b1884a974cfd88b6244a67dc5d9000a0e4c16b4063a2fa018a67bc62d2f8d33864f98f4c83ab082c10481d50d3619fa180d7551c750bfe17f83010f010d4e34d8352843f087c87847218a4a172c014864d0dfe160c2c386a509fe129499d87210bce096c281811d0a92024c2978f5323ce20d420f877b0e3e4f0c80647218d4a338420d87210d761dd2675c7b72bc5339e926914496db1a5c8e445078dce141a5b3c56313392d9681f8527208103265b68b6709922d92061c0c90006030a671d34308e243ba66ec5812e5e547a66cc03101560252668c42d09c2483a590d57316421daa666c16b26a642840b69500998b30a4660c62d10d25ec4a1280cd196132fe1489424997b447ca90435d87a20d7265bc4e1270532c61e79500995708f411c8f9e8dd70e4c3754ca5882e1dfa650c1150155326eb898e4a992f0cb48d846eb8d0e0c54a0b86ea992b0534b494c93a9ee158a646c359162a07fcbdd4c8b865e567a154c2a91c2d205680c859520510f1650b807a86d30f1440a836886d70f141b54c879fa60a6c74a4c85a98a0572640c32d067a095a1b4c6c5078a0e0c1b44c7f805a43aa636c03518d90f8e0ab83e28613191c1844c7d84f253fa63cc5512a2131ce03b8d6a96570e5c5954c7182564ea2621c03118851dae22c876a98df0f6cb144c6d84d24242632c0312c99318613d979898bb5dac8654c59826e46aa625c6212c5931260169576988f066c7144c4384de458261ec02f232930de08f919e986b10b4b0c440184ba1002618c1751db90d4e1a9831e87af0f5c15742b587ce0ad2613c32b21a50c561a28314984b551c35a868909fd308627297828beb427440e85f4983f442c44a4c1b805644d260ac69b0641304641b91232955303e4449142981b004c0f44c0b8456038c03d4669847a19a2604c2912eb929260a980988df333f437c4a39a5824c845074707865a44521caca47148a1d2452441b18e0e3fac1ca8a33147206c2603c49509513016af893e49807479c54946758cce19d25ffc4e5025647025fdc5412da52fde026816f0146) (q (ReplayFast.packedGroup 6 0x4ce4a5580e7047240f43c883110f6a1f5ca5180c30026126cb7e81ee9f83110c54d8b0701d2254c7ce90051df201349de902f0c76496ca0282331b4e20ec99487f1299640f27cec95324d13be64a980e908862a6c5838fc31df23f042388fc529de4ce47ce93ed1abd3be60748fc308862a6c583804d2d8e52243d58f9d22464fb48ee8d5e92a703a42218a9b160e0134068938728924ef477c8953206a216c8f1920f1fce4fb46c551e390b6110c5838ef9241e3bba81ac443160e20ec77c87f1009a4ef401f91e326864cd481a5343809a4ef401f863b0466532c8088c951fd1478e2218b0710763be43f8803f23c64c8499ad20f192a3f3a990c4712061478e01f8443160e18ec11994cb23c611c464a8fe4a583453c7f34ef9809a4ef47ca84711f2103a62218a9b009a18b4a2785992f62547c41d8787106a1f5c3da8b0710664ef4a248ef9258203a49908fc481d30aec074532188e23f02960c0d110b60aec026862d289e1664a8f883b0f0e20d43eb87b5223e45f4bd88833277a51f40748f889df32a6c02693bd1df2401c934c44315360134583944928113be6a8f8835223e45f402693bd08862c1ca24862d01a251f42a18b0d023a05347e78eef1f2a09842c08eea9ddf11c47f24eeb8942551254dd79701a1255e9de8d848f8b08cc25140d192ae3bac96087c501a22a6c0238d091dfd034618487c51dd603449608eef1a5e01dc72b4eef8b96110c72c90d9160e3bcc9908d309dd73bac4abca1b12ad3bae960830908863bac31692691ccd3bae02692c10f8a034418484431dd64364583951f0c5a4ef441a883b10665ec4a278eef0f6a1f5c3c3859901d13bae02692c10f8a034418484430bda3be458394492a3e18b441a883b10665ec4a2787b50fae1e1c2cc80e908e23baa074c6a3213a0134044842d006a160417f8ccd01d20c3c11b81ef0b86004c26280c4a583255c3e2928d1df9255e06887c51de120e635889568f8b1f149d688389de718b4934483986124b049f592c11de61f1441c8a1b2a3e20d43da933500ee02c473d93431d214cd60cd84791a3a11d44f98d76a58303443e295591de64b02982c29114c14b0674784731fad46ee8cd8c1c9de74b043e24e67a1b22c1a41cc7c510723bcc058811f1cce01dc74d940d105a1eac41094b92022442e238900a9ccf1f147798479088635d49cf849b1ccd3bce946883981a23f6401f87c501a20c2486b96791f9e4b0441c847508e63bcc31095571fad3bceaac9032907302c473e80eb2ab21524b9e8ea70e2a11c441c95b11d551f16221910b160d0346184933529be46ec779830922161f1431a847f08862c1c8dd93352796537c01f883b0fe2172c15d847907e258348e7822b05224c14a2e8053231a11d4530807b0cae03448438970a60b1f1431a844322162c1c18491bb266a537c98253cb8c6a110ca0b8b06a66b0c2499a87c4a3771f1431a844322162c1c23f883d0fa620d43e085cb05760c249a2933529be46ec7f2811f08f203ac2a481af07ea154423893838cae26728ddc443160e18d49c147c58f8a442c2219777160d2fe65fc90ca8f8b110c8858b0706121f14a6f90d71fce1fb631d91b08f8b1f14221910b160e0c2431d87ed1a763bb4119917b10761fc4a658fe7225705648c647eda216110c31d803f160e0c24b3c87ed27965174029918d08e604748dd853722563bcaa2ed1b11cb54f2e31d844322162c1c982c04d29de52248dd847123623c528ddcfe5236315248d847ed8c7611e49ac8d2d1a6615ec11984010fda532a895c63b290620ec41e87f10fa6302c77147c5a216110c58383090f8a435ca6f8fe701d61524a2e91ba8f8b110c8858b0705760c2498283b922160c248958443160e1f1408f80b1007e59e49e5927b04b611cc7f2863b1f2245ec119831114dd4f2e2398d72a257110c8858b07061200fcb3c912aa70703ac2a4917b233646ea895c11f016218ec73d8e91046609741888a6f22f51f1629b87c52689442e86c83089df347f46974309893e0c2425e8ef91fa9202ea8d880b112d3c46380865886133be4865849f061209cc7ea4309893e0c247c74ef9893e3be424f8b0d023a02c478890099d2e11cc23a90032e96401a788c04d225620b4378d409200d0c2624f8ef9190a1bc4865825b161a054c08e849f01623c448858fe300ee3a5c058804d105a400c87593bd0daa1b7c80383092011442e01a90cb04b63f3c188951f0b0220d441987b50fae207406380bf03e2131cab14f1183b232142e582bb2959321624f8c851e211f163e294829e234e0c7c74c85893e3be4378849f190a4fb48024c85893e3f54058849f2196096c5868153023a00fc7f18311046642543d48835290614bc80184731d2e42d423890068de300fc24f8c85292e286c7c78b0d023a127c01a8d71008e442c788831123fe03b43c8878f0de21ed440e932d0185442e02380b1006a2c3408e8fe3062247fc07694a0990b127c64290b19faa35c4bd393ca990b00fc24f8c85267e4012642c49f1df2127c01f8fd51ae2401405894f71fc604a464290d71f1d321611890b104ba533a24fc49f097a00fc642849f2196525c12d90d31dfa286c771910b1de554066398d20990b4a3424fd501093e5414869925b2a2234bc642918caa23524ca028835223e45f431d8b0d023a) (ReplayFast.packedGroup 6 0xd2464ec133160d0d2685880aa8027323c8029175191e110c1a486150c6e004c7e0804d1aea32745839449221532766478029006601a464e825b04d23f9c0ab84132b1e0bcc12282ab1972545c84d9716993b00a4048912908e21e6c292909d103a42849a993f511060a440b0850d0b1e41f467a8c9d0c25004e3108c8f088636c403b8ed7009a5c4c83d89530c4218dc6479081006631e47f38269152604fc89493710f361e7c0099398869345d45458033191e021c23c842d088611fc9b488351066096c13491e7213a20747f3808f023a330c2f68fc1009a5094bd8935327ea0bfc14883cf0d460584066859905421f8c3ea834912cf452c583434988260bcc17681c30c8e2884a1a89830692259a7e0cc8f1f8235d2661c03308fe323c9b48833103a20ec3c396f304d23f9c66191e30d6249b42ca8db100ee3b5a8f1d1e300ee11cc6d8974b1b55478e76b8ed92e9631e476851759516323c7ec503584b609a481a50b18aba5c2284ac63f28d140d689795b71fd53f0e8ba8ecc9f8301dc74d4a8b806618ec5454f9d815e5812781d09d103a3c0c9a94ef98ac22672779c0771b79362605793e69a5705147c74d21803a206a677c4731f211c9e2ab864d08161c9a661c44312a51c863909294993b48e4917923c99330c4409f80c2990b09a47484c7381565672605c0b110592d9e893902e96a30c44661436987060da20d2c6e7034a45725a3c55d0dfe2644a9284fe966f12c44ca4333866614ec23e8833085a583c9ab495da23e45f437395e7028606924abc0691b79254eb998b06924f18d4133936290a7052c96447c588e21e9e0348e128de301a46fc454184be00cc31e85412369127e0348d0486d7002cb9e423f9da25d5469540d1ac6e3f5a034c069264a03420f8d755206503a6b0285530302045c06c978a80d303a486b81f100d240120f8c0e9143608fc22181f100d2172ca2d8b071d2e11cc2e5847908ea158cad59382847f07c411f430988e240aa11fc4432a3e20cc40e80692972427458396c70de107c6184805d216201a60748a1b088601a40f8823f160e150c23e883d0fa603a424f836b21ae150c23c87a70cae3a6c2398b670c762a523d3c5771fce150c23a96171d510dae86b854308fa20cc40e94b90aee3f9c808854308fa20cc84e96c7107a1f4cb0b9320847f017464241f181d2286c03480e90886127c0f88b0721ae5b9c6ba41f1828e4b847ec925b1ae901a622180e900d207c4a8f883522fa2c1c88f947d1066207424f85770c5a10b411f836b0b8a48740048e91252e11cc7f2436baa3e20d48be844303e22c1c88f947d0aee0dac23a8fe886d7110c0f88b072a3e20d48be911f28fa15dc748423f81d215dc221951f1066207484e8b072d8e52e47f284711fd107c602e80d080d3110c034951f106a45f4583911f28fa03a424f85772dce35aa034c0e9143603a4a49849f2c7601a468e951f1066207431694b91ad6050c37381051aee11c46b940698c5a496c64c802d00d216b47478c9d047d04162708529296a522a074c0e9020a07c49d581f1020a00fc99f944283e303a40828e9706d611cc23a81f1205e1a16ba5902a83e349ec12d80d1231a0534221963b160e07c4082947e86d700fc22180d101d204140f88e972c762c1c42994410d0a35fc6d2863b006a32541b58d888d0b0344082844301d23a5cb1d8b072eee3f521b5c25d0622532c09a87eb0fae303484a41f19f1e0416068844312a61e9c082885b2f2e2c1c0f893ed231a494c7f341f188860344bcb8b07270e20dc89192ed263504163d38953007e03a4068844303e201745839387106a20ec41e917d0f6a1f5c3f887d30f8a32544ab847324f6463412d811d020a1ef47e74105823a014c2a1810508f218ec1198c0b05ae0b447f283f90522249caa7856314c21a141b5810f12b9255e068803f192a110c02e8b0712ae483c7e7495781a200fc64a844300ba2c1c9c3883b0fe218ec11994cb1d211f16926803f1d5208cc25192c083e31e9c4a9803f01d2034423c844318e62c1c2a19387106a20ec41b87b50fae1fc489192ed0f8a35d464a8cef1f9e04f4188803508ea36144ab86210b2a003400580c7093651842bd94a70b0e07c41908b4f168e19642ed877316a20e5c59b4cef807e325431d8233299635aa3e2c03f229e347c3e28d2098e71e9c07480d12c7634749df802f18e633bc775c4711fb531ce976802f224633bc41b95531d4d1e9e4a9803f01d203442218c73160e1e9c77593ed00ee3a22775d33f2dce358a3d3c44301a203a44a98c73160e4e1c41a917d0a8600fc23c8eeb1de639ec239927b231a047477c87a70c7618847d147a78886158c4ce85dd0882126cbb392770b3e1e9c7e44ef988f23e8432b863b16cd3bce23a813708e24f8c7434eeb888603446398b072dce3552639d63b00ba3a2468d928d24b639f24a9c0e901a2110ca8f862d106a45f488f9797160e150c4d4895326fe2a6c775885b18e63a42775d37f0b9635a49268e8e953716042a1951f106a18b413081371dd5254e07485cb01a2254c926951f106a447c22180d12f2e2c1c2a1862d22fa26a48a78e7e92a7110c0689797160e3bcc6aa41ef805a4f42074c0e908862a6c583804d01a200fc4a98ef91f3a40147e0885b27da025c08e81ef277a369a0f7c035009a)))) (q (q (ReplayFast.packedGroup 6 0x8dc23884430d062c1c9a8878d80261e9a341c683046e1e3431b85cb0052004c034971308e200ec3218c391c9e1bfc3e2841f0aba5dfc916478d8f1a08da3e2c6ff09234a542ae8490846f1a0c0098069088608dc30a86210c6e394c3e28b070a924d44726855128ce129c63e92951c560c84219831116791f1637f92bd083e157413c877b0efe38ac4468357062225344ac8383129d08de34182bb009a004c03484432c6e00ec3e287e1160e1524242883b106620dc3c3909d103a20fca5c93f5197630fc2cc80eb0faa394cad0849b088215ec11b8ccc8fc30134b1b803b0f8a004c03485530faa2b943f093091ca51f862a394f48fab1934a33916113011f16026801300d24ef47264683802601a422186830c4218ec31b8e231fba11c470f93512f1a2c1c4298dd28d071a0c3c6c04d2c6e004c3e246b988e2384a341c01300d2110c01d8683160e15242428833103a1a8ea5c8e168d070134b1b801300d211e4341865915ca1a8c2a386b1090a2f644198553213a387c8598e4c8d47394ca778fdc8d070134b1b801300d2385c2ae86ff297253bc40f8e1f0f6a5654a3385031f9e126c08e814b006a0c4406380b11ba5124621984fe85f71a84009806905f6188431d8dbf08ea388a17dc2fb08ea004c0348841002601a4ba48e1687fb14bc338910909090d76572921485f7004c4ab42a38c4218ec71140b38166124214fcc59160d02ce059801300d218b4a8f8581107620cc3c3881d046e0a8c15d829f0f190a8ea8f883b0f0e18b42c08237016620cc40e801300d20d7415197b127ea1a8c2cc8cc52a3e20cc40e93f50b2618b4bd884af0d4601349e48869079e20ec3c38581046e1fc441a87d7223e08cc1308a9b0d7233ec2e190eb05ae001435786d707fa0bec87942a3aa3e20ec3c3862d0b0208dc059801300d20d74704862d0b02547c41a911f10761fc43eb823304c22a6c35c8cfb19ba0b4416b8599078e0a8a14fd51f1066207441d8881106a447c3168595297217149de849d2d1e26f4bae85ff00a21b5c1e8871d11520a7a1aec01300d25b8c6148c2b06b902ce009806901661a0c68980771b961f543108e5108e2326a3eac01300d201dc6e587d51ca201a4009804d2c6e11c472547d580d2004c03b87c9a612372a341c6830c5a1604a8f883b0f0e08dc419881d0576004c034878d8f1a5ec49fa86a30b32308c660478d802601a468286a1802601a47794237846e1acc2e14683aa3e20ec3c38881106a447c41985810c5a1654ba485c5277a5484b47975d240217fcb12826b0d621abc36483d110b21c7224ed51f1066207441d88810c5a16542e293bd258e17fc28896248167004c03480b31c110d7631685812a3e20cc40e883b0f0e22042ca94b90b8a4ef4625975d0bfe0144027823706b902ce0598491802601a470a40b3846618eca8f858104c243ac66e883510761a842c9911f0fae1fc43c38cfb0ba600142e1845f0b8e0bec34186b10f1a12bc24e80b309210d3e31b921486935654074c14b01d1085e3d4881f106a20320efc26315f5041e24d94468027041cb89930900263e5423880131f2107763169362820f041c23a80131cf5041e0098e7b1f2a5d2c67740cda3ce2262009c01325da448c41b93f3002608e48f992ed0f1e2074a3885af0b321a84891883708fa4f6431b8047010e00cc21682ff213a1e5c9b992c504d22a2c8a39787096a132c066943121420f3c10b87e30fce1f843ea87c9102605e4191810703ba0d3a066c4430026323c962823925da1e3c8f98637224620dc23e847900c2116c40e93d928e2163c06697870c2a0d240ef8475206a3a5a0efc443277e08e497691f30c6e448c41b847d228e2c1cbc3861526e6047480392c903be11cc83f43499d3611cc80540cd84a6504c562868b142e132c4f24013a24e004c066834919ea11c4b89900299eb4b9c74b434986924c2480343499f865d2c74b807708e6368a066c01315163f52009c0130692033467a86432b6e5c4c74f82691ddd3a7eb89803326d244a4238863712a6403a67ac0cd0c8656dc0198cf504d211d47484cf5a6d244a431b895308ea3a7a4a9c6430e4103362218953019a1854310863719ea5c4c7e0825b04d24af4924959520fd3f0601991290e42405267ac0cd0c6e188430a803323c609a47e08cf502ae4b228f1d129102e077c03b917588e636b20efc7211db503360cd8a8b0066021c216847f26d220d441d883304d2479c3c3909d103a023c08e9175009a4c2465d94252f624d4c9fa9713079e1a8c066859905421f8c3f387d50f9208dc35981790b86041c0ef517584b64b2423f883b0f0e33d4358926d0b2a3f04384959508263d94ae38357162d3f066c580771d6133d67f5959519ea01dc6da974b1b5d33d676a974b1db50d260098a8b0066110c1a48cf5160e3f0431b8fdd225e096cba34fc1951611c4019847908fe4da441a825b04d2479c8978fcf011e15a4384811d0a0533d66478029151633d430a86371fba1bfc94a855d0b0e1a9427f871f894a4cec38f87750ef6107435d4cf5951600cc23f9369106e096c134883f1f9e055caca8709225e3f743588fd721c6126c282434980262a2c1a48cc38c423f6a65cc44308e640cc5a3c52f09622d1a1a4ca8b006611e4221847f26d220d412d826923ce3f3c04794fb0cb2) (q (ReplayFast.packedGroup 6 0x18ec23f8837107e077c09f8feb0d6211c48718fe483bf18ec00481df00123fac24ec63728c50146004805116ce002423a91271d49014600980090886014424e80690ae22c1c031811d2b8616f476681451d6116f6945817d14c2571408193168ae3018c09d81392079127602880130b1211e4027c27f009e1792151d733001103ce30a946280a303cc23a80510012449c47f405180261624079800905461b54945849b00a210d654f825b00c718ec57d40518012185431f847f15f620d4028806317e90a8e00485e30bd2185412d9362853f178c2f4861504b62bea079c00900264ab413f8589212a4a2c01c926f08f2110c254849301e611c40c7c561229a0fda079c58904fe17a437b909508f2082421a84712d0a4534055945880d3098c7f4405184c63f8a027cf110bd10026004804d277a0a7a004c0690d060a8c6e6818f2a8220dc41f8833103a20ec3c38881106a00242a485c50c36304c60b801300821654bae93bd258e17fc1e8800d00a2013cb1284af0d9212742bd857d0afe110410880f2893b16f42b88210854701a40c7829f093a210214fc683053d063e2e080130d0600240cd818f00d211e422182a3183237346e5858907f6370435c85991b7d1ae62a492ba8547004c3418009033601a423c8443054627cc03b93771ca10a8e341806905461ae4239800900d2384c29b84851066207496a46b98b82004c341800900d23944711858907f646c471544058e121012341c00900d21a0c02686b88f07010413881512d62045408b8585004a02dc1b790cc8e37549494546f18e1209fc363c5890bd117062e0804d00d21b1c9de8e168d8f00242e0804d00d21ae6a2486b88b83002403486c71b8e4e1c41a87b50de217046e646f180d21b1c6e3800900d212842388ba68d8f01a470884750d8d1b3e22d89808d8f00249c388350f6a01a42e08e16893f052c899400980d2002435c800900d25c4c24f46af8c7e4a52351d21b0082110451793908cbf197c16b83ed10091a8631f87c48d0701a424f46718a525a2224fc4751b790cce272962a801301a470b800908862c1c199849f0ce2004c03485950c421a0c12486a12a3e171424e93bd106a20ec41980430002002c026911f0f6a220440e91171b925d742ff92c701c6154c14887170956489c8af8523093637040c080c1025236da350c0690f911a0e03493bd277e013467f467180ee19c224fc49f00d24ef40268dbc893f11e432b801308864efc24f803900a657d4112859f0b4a2a245308679067a1b3a338c069277e344c239849d1a210cce984895700d211cc70983331c210026004829e8b3345c49bb43fd802609d495b82492b1e457c30a8cbe80130024221801308f24ddc221801300720ff413a93b50492162498383570b2a24644d285b9135d0ff61fe806929de36f21fec069261236fa1a6c01d28950026004806105f7004c16ac479237100262218b07002601a423c800905f60d34239807700a60b5472695a52bea165432c855d1336486c94586bb2a4a26bc2648992869b01a42398d1085f700242218b07002601a423c82fb00ee014c16a82a32b4a0d342ca83fd0cb2394c35e921487fb14242218b46869b2c1c23c89ad0cb21574297899a85f701a4ba58d14801301a44208069093e01dc15180092e92391a004c06900ee0a8c28484790a52002432c8ef88013554c41b883f106620bc40e84e10a52004c034807705461cd4b8a85950b3230ec9ab84b107fa002428c83d328521b1c945871b0936229c26b834d09b10b5602995a50072529c9da859f1572096413f941e820f1bfc2ae841f0ef61c9401d87c52459004e05980130de102ce083801300d21ae400980b3178e0a7e0348e16820f02cc976878f020e448c41b8f0308f9041e05992ed0f1e20740098069020e54d423a84711b9108de31b9172820f02cc976878f103a2f1c00980691b9a54d42398e4c816702cc16a81070d420bea059c2370a7611f4419881d016652e403480131c2d03ce42f849b0f0603cc26f42118d661abc10840b385f6041c03b82370a7611f441a87b509d602cc0098069088637342ca862106664ef46e480430002002c14f803b00ee48443388dcf0d7a1ac44d794a70b3e5d9ca2346718c9a155c4ce43f7a86a2884aa4899e820f0fdc08382d588e25c4c3c6410787ee004c034810708ea36fa083c471016608cc31d85ed05f608dc29d847d106e20fc419882f103a20ec3c387f10b96004c03484751826305c6e484e109624d5c1fe84450a320024028804f0b1e164c38b83d328520b5414886130c7e373c35885c321c615ec08343f7846e14ec23e8833103a004c03486a307ee110c583801300d2385c11b853b08fa20d43da85c1ad6e4ef21fbc3f705f608dc29d847d10761e1c275801300d2110c3388dcd1b7e37242ca86210466312c2e0857b0d62511c6e7855713365d9c2cf467187ee004c034884087ef0bec11b853b08fa20cc417881d10761fc405985cb002601a427084b106665c4c9ab8671088a146461d8c3f1c4637340048051009e05842c983d30c7608cca14930505ab1b1c16a8829114a1e0c1fb871a85f708dc009806905f6345434184711a211a0e00980692e2611d467f42fb8a7611f4419881d002601a419994b91a2211cc67f4237846e004c24f423781660bec00980691c22) (ReplayFast.packedGroup 6 0x14f40a090bd27b50d2e0048ff885ff04ec9fc421388ea084a17dc25f1f190b560048f8c855b085c935928a85431ed43eb84a28427002474a41df9fc20fd4b0f8f5c81e7083411185b480c7018c6b740e9807649bc190892281a3002470740cb84ba3e32031c23d04723e6a028c4750012119c74a40138472244a004c0090c5a0d2a004c0d105f6002407480630426032c23e852508fe420c01480130082014423c84430c6e116c21e843b0b0a129409f80ab1fce0bfcb2b40d181e60bec802406383be03a4004844305f64ba4583834b01a2018c09f8fe707c603a49df823f8c6e42020efc2a101d20144004801308860b549748b0726e602ac0ef80d108e208fc156895a869717cc07440d181e603a40688eca85ff1c0c37c42a1a4b603a210bc27f153d018e03180e985fe0ff410b82a1009a01440048443069611fcaa086311b6a5c4cb9994b71b5a2c1c69e8c7901d10d2e17f83fd054200241a5879d079e004a10bc4372a3e004c10b843706960a84004879d079f014422188351066479c84e935302c2452c4489655160e5ae46978c0127ce51dc3c180b52dd9085e0288009086a0f3c150805123ce11c410b93f31b4510de009834b24fa01446ba4435a7b635c2150c0511a3a10d417f8051054211f4aa0852f22e90a8602883fd05fe10d441a91e7054220ec44080090062023c055895b181235da21ac05108ea34721fec2ff2a3e0f3e0288d71106a479c9ed800886970d2c8f388352a3e0d2c8f3883500a20beca028d8286970bfc004889100a200241338d68845308a46b442ff80a235d417dc05105f50a86004844312cd084e00480470f361e7c8f3881d224620d4a3891650b6211fa065c00922da00ac0238087085a20cc41b909d103a0bfc89190a126a647248b28067057a084c06583cf06960c949df87e5054108a61318d6a81a34efc23a907680d307240e6843705e5018e9b9800880a30ff402680d100d2018c00980510012110c316951f284a513c41a82910b1e479c0998b0711220aec0f182490072096c13782ed083210246519243240a08a484d43fd8012018c06880512a3e20d48f3889100ee59fa068c01300c60924221827101a201341fe8069026600221fecb072b1e43d4184c24922bd0346009806300d20144004951f1076220413880770492110c0998b072b1e457c148975d0c1e3a72031c06300a20c24316804d01a24c2477543098026018c00480690282110c0998b07027e3f3c055811d00a23a3c64f85cb08f2014c23a817d015a195c3168225022a045c4d680b706de57acb18833f24661a8a034c05100d2479c41a951e80d34c2c004406380a2249c0044051886a01dc009824900d201440048063061200a4004801308861884984973318be2c1c055813f2e923f9c1fe8ed086134c24184443580d201442f684790cae10d431093092e923aa42399030886b014400980390bda00240098443277a57d400093b5080b096ca6a430982823b2a151c1451f9d01a602885ed005200240098479088601a4151824900ee09d498385890b32486c121832f06760ae418e84050c2a518c099915f160d0a8e03480510bda00240098479088616241518063027e04cc0558fcf160e42c432c84048547002401880130b1201442f6847929aa096c958406980d20144004814126124022034c05100c75c3c0044051854600240288077005201a400982490886018c1848ed719f25c4c09f8133015641ec7f38b0707fb06043c1430980260024028802900d20a8c124844306122c1c09f8fe72cbe183c8af4309801204cc1514063854600a402880690012018c0a0907680c7110c004802900a201a41518133160e004c81d824922be0a44138958f0c2a11fc419909d2142018a151c05100ee00a403482a31dae013400484430062023c3cd879f23ce20743db883527e641dcb89944d296e51649cb907b160e3e7479a42a380a200a4034807700123a6c018808f23ce11c410b900a81e7449c004406980ee00240098479088649f403480f30b32318c1fe8c9c81e701a40098249260e4a2c34d82750b12006c12192af00720024221813309522c1c33792b700f6426cab780aa80d3004c13a8249088600241518b07256e03ccac7405180a2404403480512e26442a0efc4751d5101a60348051202101a602884751d35018e0a084751d950146004844300a20134031806903be5cccb8994b7160e40cc1a48f0c83bf0c240ef8009027e3fa20efc1df00110c26378801280d30144031806883bf18eca3140698012449c803406380261624004806300d21abc0ef8fcf1fba04fc24e800883bf004c2c486af0012077c09f84712bdd01a6031800900d23f3c21a81452e260c2221ac06300d23f3c7ea8013001210d430a8a9f04b6557c049443580264a2c24d800908fe2bec41a825b22fa2a7c5fd945e80d3018c009928b020601a400481412b7d01a6009928b0b12002414f86930e1e18fc21a40638026162401c827f07f62a7c937861508fe20cc84e935302c2004c945800909521254031811d1941018ea31800880a3004c00480510de2018c4838013001201442c4928b0ae21bc4034803115f9018e2218013001201442c4928b0ae21bc4b998b0700c63aac65c8b8f28c5018e03480628ae3126c00480130d5e0fec2b88fdd1f9e151c2fc45718012))) (q (ReplayFast.packedGroup 6 0x41c07486af00a23e2c02881230e3e1e34706471f8246014438f87c59516383238fcb0700a2152438f970908e215a4ac497a91c351c7e2a4871f203620d48f394e51c36048e01d8c9481d301447f680511f16041c58386af00a21f1402886af01d2041c58384710a92048c31d8233290620ec3f894cb1fbd048e7e7901d02463c123e4d01b2ea63c1237bcf8b1fbe09747e840e980a23e2c07481070ded1f167508ead0c7608cc8b546f788e20dac9a68b072b56158c37b472984660a8441a471fa7e6520c80d46f780a2535c7ef40e9820e2c1c35780512e6603a2091c12311165e3a357c6af020e01447f6856f27da014458384710dee3fbc4368ff08def38bcb7f8e308d931b247c546af80a24fb408386f70d921aba37bcdff1f565ccc79f46c98f8a3832357d3ed020e01443578dff1f563cfc01897468d5f041c028836b08e21abc2b486c91fc2411c7b383110a962542364c1070d5e15a41b58643160e15244ce89510c6e5052357c10700a23fb49f686c9160e1abc09981351c491abe7f78e0d12a65162083c46d00a23fb4028810700ba47f47f790d31de9139e31d8b8e869f4fc47cc82631f490346188813f01a1041e23686f700a2041c7f68e0d069e32445458cc8869f38342e5802900760d3c7c586af00661e3427346af95163f72350c0310b3b098c9b444e78c6e4da21a7c6af0c7e1a842ae86ff0b0e1c7c21d40e99c3637fc712825d06220a1407441078dee00ec0288643060a56dc1b5834f1f5633547f081070622411c5728838869f139c23886432b6e0d3c6488cd700661f1440b434f8c8600ec0838ae50b3a0d3c7da459d8076190c0838ae52b6e00cc3e287c9094e1294a9287290bc61bd45cc84f7225219fc2ce80ab11d223ba2cec17b2afe206c0108025242215e42ce83428e53190c01d8433267648b419b82ab0e5243c430947c98066511c894852509fe178449447c584d23f7a273c6432b6e0dac01d8c2f1bfe3894083831115ca139c71b47a793f65e8c128832d09751e760288fec833f067c80e478d84be3f42392c0511c191bde02886f70df311b47f646f780a211b47f7846d0d93449c70646b982d23c1a205c2ab0e4a102c56b4671906a45f4338468389c2050c33d437b86f6571a2c7d1330395139e31b86b116a510f67fc8a4b1ff50dae190869b0b0e511a1b3c311152631b4675879e83c300d418884012e4a031a068cc0d018d01460f080d108ea4fb4321800900a24e9cadb8471013e3a5400484e681a3078493e81e10c860344adb805081a30144068847508e200247f083672b925a2c21e8ec11ce63a0c01980950f361e7c40e87b7096203ac1b58446887b48ec0268009213a3fec9778f4e887310f421c801d09fa206a1b3c36708ea11c40048fe103c2190cae48683027e0024760814b259205ec22184bf24e2163c2588a668d0704fc91d804d02964b240f08643213a20749a990a102c20a444158ce318d50d9e238847500123a540048e0f001257241b345bda6a237122d4c75514b1127625f8a3e84270c8434d87050a0907860f08212886b45fca5d41e183c2002421a8471093a3fec00497551add127623880091ff616a424e800926a237b22d4c00900ba383a273c4e71b363c949978f6e886b11c40048ffb069610d2273c04d001210d495087ab104254d46b744a3884e23f221ac0091ded0ff60b78c3083c30024221805107fa11d423881e1086a052c96484e71d8212c425144e780124a2c24d8ffb009a0024959882310862ac4800443588ea002421a8e9489474a2c2c495250d5e551c2c78996886b078416a8051001210d413186f11fc110d6238800906cf3fec96b8ef683c311c423a83fd05aa128c0288009088607847608e83096200ec1b3814b02f64b2425f858f15ca265a1b3c0090466097c0198e5f2d0e02c427380950f461e6c3cf87f10fba426440e87b7243e111c22294ff236e0d9c0068fe1061607b40ab8709077a16a495c41e180a20b541fe8471086a07840a592c900120bec5078823103a210c3418fe12002561c2de849b21c5078600482d505f6128c02883fd08e202340f0912f07c60a12341c79b0cdf00c4a66434b809a0d2a0f0c04d010e0024216866f1f723c94834803304661ac40588127007618e404a87a30f361e7c3ee87870f021edc8db81e10b8519beb36879b19b117ce77492a11f7117062bd86ae87fb11c402883fd0012110c94585892a4a1abc1fd95470ad2077c213897312d613244b643fd80123d3c23a800908e217047dc83fd1d051706238847505aa002474a804d086a5e8497745bd80121ac4800458f8d623b1a05dc0bb14cd128e25181d90012110c129806319f9128e00484a31add15c606f84be8947002422193772eaa11c47dc443782a63f8221ac0091ff50d2eb3292a080a301441a543fda6a23d02180d3511eb9014621a800900a20ff49468d0d08e20c021fec00927da383a1e7d2b5141d014602882d580123f4a028c0091ff210dc01f83cf00a20aec00482d507fa1276004805d08e23d3c9a88ffa85ab018c16a956b1fc200246b782a10f224bb21fec47107f910de0688435801221b41fa43cfa1ae0f3a1fec0091dee49747fd43cf80a2002406883cf1fc2098c0a280930f36207450783f588e23fea1e7c0d10b12002413f929b0bd21b54945849b2002) (q (ReplayFast.packedGroup 6 0xabe2f697ae855b0224556429f8bda26aa111c509066908662e58886842f0d141e441fd80ae08620ccc6ad14f5063e8fe97728233292c81f40f3837a020a04fc2c5127501ce06d819880a3027c14f80510c7e03cc3a686fb0dfe4a2c9568a9f00e6301c0fe40f3831e027c028863f0e3e11b414f87010dfe046494592ad007216d407997672b3e0cac593418f88ea027c38f8119007211b414f80510ec218fc1a886fb06ae1aec106832b0652088c157411988da014431f871f08b60d32028c09f21ae11d4238809f255a1624020928b24fa11b414f81192a2a01449bb870909fa13dc87e818f0412177c079418f884e0d6403c885e80a30144236809f24fa4a2c08c829f031e177c2b0914d2a4a085c2a6892c842f177c9568589075e0fdc104418fa4fa0ab410b86730d9a309c2d183d6823311c42e5805108da217414f811906c21c7c04f928b031e1bd427b8ff70a721a9c30886a2831f027c08c846d255a4a2ca92818e82331c7c2e5805108da217414f809f0b52177c104928b22f2088c164811927524b82164c6f50e12322c3514119813e0144236829f0b52177c38f8209110a190c08c854d0982182c2b0914d2e010466028846d0c86027c14f85a90bbe4a2c24d871f0412221434a83b50752067c2b0914d09520464305860f059228d45858af711d90b261648b1b157916a638f805108da0a7c04f82171fee5dbc94595470d26010438784fd09ee16a4079959f06524f1c2b78ddb027e1d3a387c70f0ac24534366856e8c87027c321939c91e326044c185af12fd21760148cd2853f11c414f4757960e3d9a14fc29f0e3e50622dbd0df03410d364be89130b6e260214fc09f21ae027c3ab827f0e9a00e41a8846d00a23fdc478858915ca0a7c028846d013e09fc2f1834d22263f7c42e860b11e523c604f85890bc61d3401c8ae50c162c5a14fcddb0e9e04fc14f8531208123be4458f1690bb04fc7064107a0323a840838f5a869b182cbdf4113869a044a151ce1b0546406a3abc71f0bd11d460558e2f0256375a0cfd0191c36067c80d454d9fbe15347e843d787ae184a2a6c2631c19130671b8bf50a99125e24b84c08227044c56e474f9c6214d4716454da08e413c71b8feb09ce15323a6c46d08b61d3a2a6c14515f515164c38545220221722a2cba517461cdc5d044c181be1302295d36d1be214c46fb4347868e153429585451edd0d961fe96d51ce50c5e07e84d08497092c18b841101ee0d923a4c74d0e921d443ab89b68e9325cc3a489748eb722145108208868f0d1ca3c8f748a734744b5393e10eb226e2295c5390a563db22a6c54d281614d47bb45a991de16a453b875914ad16a63ad85a891df29b4535875714a523b672480ab1bc11cee47888ef0e9223b2368c3570eed0f864d889b50e6e26ca1ddcbdd17b61cec5bf437b88260eec1f086d106f5241e3aa874313710dee209837a91c35e247f047238efe1c8c3bb438392e225841c189b28fcf0074af447458fce23843ab8745137123a68e68fe091c326c43a089b48e9b26cc4d8874d12e122a664b96fa914f1e745ad8b3907122e2a3a7d2ad013d034e069874f17be1d5c5c1474f8ea21d3c3a48b80914b298cb6d8a4e90d30b0c470485f838a586c0e6485995aa25f2429c1a11fd65a9c4dd484193d62c442668b04905320a45f18b60905320a41c9838916b120a6596838316691f9e4b889730e7a25da3cecc7b16aa0dfc5b141a1834225941c1839312991c7e2c4809e8adf2e1486e8bd90e822dfa1eaca6d0e7a29c21c0c38115ce2cac59d838516b90f0640d85ea87030fa41c08ae686a349f404f4347ab4e450204fc09f0f3909ee13d832907aa43b41e1427b87820efc1a890ec813f0144236809f1f1503a69978ee6813f15bc3f3834708da03a40288d6d01d201442b787e708da027c1298471005e11d413d82390e3e18ec5fc93588e3f407478297311d4109ee028846d0ade1f9c2388475005e03a404f8253029e08e413d863b26b2432cb6885dd08662b2213dd01d1d42521ca078b0722464b2441b969d1fb9027e23893a708ea027c13d8b07225e1c7c6b6802f047220a4a43919d1cb91f9e02887e708da3e2a40bc02d102d20e60738f7690570a0c86547e788da1f9c02880e91ad91f9e238847508da01443f346718ce2554a3f3c7e71fdd20a675b93891e351f9e74987e71fe115be2b7879d88da1e723f1c7350ac11c9600692908b831e7c891940e8adf01442e0846d1bfe03a46ad87e30ade3e64a4d84751d0115be6ff802b0ade1b248b691e7106a4da423e863712a63ed22e0c0e90b8201442368d6c8b8317042368724902f18ec63b481381da44b22e0c46d0fc60144409881708ea1704545825b1d4244bc273952e902f00bc2b786c9102d204e2368051102611d42388eb729364072409c46d005e1f8c028856f0d9245b43cf912308ea08e4a078e928b8308e40179369102617042734813a55647a23f1c46d0fc5203689197288fc711d40288fef01d2014489387e28fcf01143f047e5808a42e23f1cd0b1b865e4471747e19c4e42e23eac25f149503a623a80e88f8b03ac26c40e988da03a23c6c13529751c7e2a6853720a91abe1f895ce820f406c6078f0481d301447f680511f16041c35780e90e3e1e3402893290f891e3658380511e0a11c4aac901c8e3f) (ReplayFast.packedGroup 6 0xec21f83650cf212e41c6875486cb00ec673417f82fe0db434942ff97d2441c8b140bd959a02f455742d78c5e033417f83650b46352c11e85bd073a129425380fb01da279c129895f19022854a6f84bb144e3f8450c84c92c26287c4f584f905ad0e766a5823d21960e7407d80ed13cd16f66a5823d0ac63db42938ad1190244f40768a1e8b4747141b2c62f0d9e0d92285c85f172d0eb6bda8b1886cb0bfc01f80cd06ca549458690cb0b7a265427e84f902b24d044ce8fe10a1a142c48189b513fe0f9c2d183ad07050d9601f9461161a432c4c6825b0b7a4d040ac8fe106ca25c41f8875709621f1c4ca436586c2325c5f39087120601ec02983648b7b158c2de899c85ff0bfc31780fb11ae03ac0768d4a85ff0bfc367c455228a54c423697ac8b7b14cc2938f6c85ff18bc17f86ce873b094c8f291ac85ff033417f839d2a4a16f46f68e2d0c5e12c40758b97143210cca79807917962f3c2dc8ace8b7b18bca92826709362cdc3ab8533112200c409980eb0f361e7c3d090990f6e45fc9a280c12976585c78b80af02c252621cec03b019a0e7431788411bda16f4716484184ce11044c687c7132a131c26288d72a0e26c23e3c4b90cce19e4420858c873b0bfc066839d1bda00ec22085331c5a12c431780eb0f8e37644ca97370972037489d8a130cce19e408a858d02a221ac4204953a7824b521cec62f05fe03347f6826700a600ec22084b1073a486c406899510835cdc25f832d01be1aec0fc8b1109a627aa406cb03177207e4af2439d806251bc3cd881d256600344068f8c85ff03341ce85632a4a210429382ff2ec238b217fd5251082149c24d856304ce18bc5e282ff09621d5a420c62f10810e760668563073a149c31784a117790e762b18f6d0c5e0e7429980eb2e6e287a10fd0f1043e5ef24a6c4f9161924b6078892981f6234a276c4e10a4e1b9c2764923826a26fa21bc25b04ca10dc04e491984ce246217fc4e105fd24665258d98920f1b54ac648f38aba055c20b87032ce607343bf889386c603fa443c19106ca240243dc1972239217e2588eb290bb12c47d548418ac60e723f7ca4b1ff10d9e09f83668fdb53a4ac2407d80a601f23aac28910811ade1338e0e873b3db481f85332e710d4e80b835301010d460128350871b09841338e00819b03347eb420189364d1a0d1d0e926c503360668ffb0012068c6b988171d31044635b90ce819b3fec08880cd219600241008ff1245607fcaba420180ba47f400495672092434c78d40cd9ff6402ca8f8835019a384a0d1c46f1fe104463f78ffb03463df442e8f7d0c7600248289567022241c4a6f87ed1fc90446004905108de3b44a98849b2aea016401b8543181e450c7978835107620f42bb917d0fe21f4c7f283f1027a13d40d780e32f4608ac0ff820103ee080ca3d809d16620e341ce8111165d068e7fd87ef10be068c31a875485af07ec58a89cc8347217c2a481a30c6a121441e87d30e9a537cb0b8fe48347094c43d8549007e18d4242883b0fe258345688fe50ac650e40ac825b05ae03ec0d1487b995608cc6b0485f8e9e1d8622a876090bb5ddc6d547ef9ff61fbc31d8e4b295e3df23f7cffb0fde217c42e887b1cea526c6a7487b90f6526c6b9487baeee34a242fcdf12eee344242ec63508de1b3a3f7c7ef1ff52036133823321251fbe31a87ef08aa26023f7c63500122c1ca578e308fc70f8c147941b160100169c280048ec318d44c0475b801240723acd4e10fde585a3aacd4f01f603b446b474f80123fc23a6c6350e93158c8a9899c8c0318742e2829b123e2ea42d686008e8f0acc591433386664cb42794743818e4c642794741a9a2226a39bc7130ffa486238fc7190e6d189602886250e321c7c39bc53101a51c7e30f8625846e1a5229acfb3062240e21f0d5752f5a54c211bc5350e6a0f8411b874d0fc514d611b871e87c3014411b87350c4a1a9c1f043bb8e6a2f6c06983bb0e6e43445ec4237846e1cd40288496846f08dc38c85348c4b1cd493840d38e6a2f74b0a90ff01a514d6312873500a214d487f89b48a6b014431287350a6a26d4353d6150e9114d69eb89b487771cd41dd42378e8209d412d80090c6e4a3429a80510d4e31047038e35046e21ec41b880d1a290eee1dd80d3a7ae034a3a0c637251a1d0439a80510e861d1c3a6c7050d6a48523a3c0510a6a1d0494686370e6a2a7c2b082a916111d0e2f58589055224ca3a0d5b70c6e1cd429a8ef88e7b053c04e471f8a6a2672387c13921051bee2b497088d571cd477c46a79126120234ac0511ffd0e6e1598944871735a402e8ef0870f0cac19482b905e90e161c28a3715da0e1c5794385870a0e6c1c58b2e870b29341c28a448adf2e142b786950eb21d1c5f746958ade2e145c6873f1711125e27384968d27052408b464396d62ec43a08bb28c7f09d454f43d587aa1d543a18a7e8c1f0b547e842c380123f7a04fccb305862e5404f42c392e20b0c4a2460b89fe06fc28245a98b2a2ca22d1c96113660e244aa44c184ea38a224bc61f0c7240a21fbc3c913650f5eaa3928a879325c41c98954876b0ed448389b10e7e26d21dac9a3133e1cf44ce43af84d234aa1d4d72d22e10d861728c8c86a3007424b434da18e1d6a19ac6ab16d9063e0c7876a858b04cc7b140b383b202ca0d8c3c30361)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e76bc88e8e8e831b3c6b445f9aeaa40620cfc0230e82067c2fc8de70f3a341c078862d23c11e7600486cf1c3517e60cf80cd0e82008c5878f48833f008c704819f0bf2008c7ee88f3033e1d0406680232ea235fc015852f2f7244a23b4c0091fa1067e3a085f90046067c7ee47618012386a0cfc1fb033d1d560a091c0833f067c22a82fc833f002480d84a1033d1d3643690228e83008c7e945f9804603347e985f91c11114635484508bf33f3c29785f8838b15740a5817d2c4e07140e4841d0f711cde25086828e5f185c966410580123f3c80d82a30dce0412349c8810c01199e0a5817d2b8a2984954958c8ccb024c3d0917f0a66585a330c0091b8518d621a87ac8c2703acb2245cf81d622fa2dec11d013114de317857287b70a6c3a343cd8efe0f6c3ba407380e6072a156c3cd055912ae7198a8b1f610d96563916c82ab0024825402386ca0554011848380123fca1e4c0ed01d635421b2c02302aa18ec237846d056640444a2829b1d35055601180cd079205541b284ab225647f45838635090620f43e980090a6e10da2d1d6171d5912ae1b283c9019a12ac011457384ca33ea255c4ab1619142e81e974b206d141e33097b689570474004852f27fe20d48be876887931b3c0aac365004603340aa83c921b22c1c31a8483107a1f4c29b83b9160e0024a6f8437ac2e3f7a1e4c0cd00460d940aa83c90c6a10dc5838483106a1f5c0048d6d001208f49ac857b1f163fbc13087e1005e550a21bc023019a0d940aa94ad07930f245838635090620dc8918009237e35b21fed78128c10f2694480090c6a14bc9ff8835223e524c58690cb133a4d640df857b040a17641e48fde879b180c28a934e878f1604742415582aa0f1a1e5c5811a350f1e0118253078e18d448d43c7847a08cc6aa415586ca00fc0118635019a11bc0aa8b0d0e9a4d0407d819111ae240c1fe852f283a267441984f9105e26342638e6b2bb6395a0aac46f06ca008c0669493078e055404e825b0a5e4ffc41b91230c6a10dc8d28d7917fa34742ae8a6b025234bcac686d508da0f2c6bb43c786ca11bc01180cd0a5e4ffc41a911f22fa524c2838635078e12ac1e694228a0f3f8c6b597911d2112ae31a83c72c5e10de6b588171d210f1e74b88171ae10e0e11985812ed90d9601183650ec20e0a1cec4a128450e462978ab2871b08c4a994383924e0dde0048e0c86cb008c493863508fe20dc89191a51a090b5e02c849509262a0401341fb8aba055c20b850b06ee50aa088c14127c5008e0118ffc817b08f493f942c804718bc16b838d21b2008c05e8d6e80bf017c01340bd85ae0e3405e8023086e08f422d8110837b1b3439b40bd804635bc1b282d7071a524c7f08437004602f483187110dce08f45718b1312be07ec86a8b5517160e443ce8a79028e437a05ec39d047a10dc088838308662c3486581bd040a07fc05e89e68707524c7f080410fea1cdc28387f529262c341c1814706f10e761e3823d086e141c23684ab073a2a621e3d493008251843fa8737047a3f8428390f70efe22341ab8ac1078d141e21b83e9235d0f1e5578ab506fe2afa1cec1ff12350e3616b8023071a0f1c1ce44ab92be5a8a1e3c3c70e820f8c6d043c787c639021c6c0cd05ae008c1b2838d073b3f841329182871b1adc1c6823d06fa07640cd8933123607ec8f28955134e15fc70791d521860d141e387f6871b246468643658c5e008c129806312350bfe1888fb6804718bc0114119828a0bfa011c6cf00760b5c0668023161a01748fe81532196046406f8b371fd9037ea9284bf28c207e406f41199fc201bc1b2946102061ff408c885d096240fc5b290b71e2d0d967f0857b21ca046442e84b1207e2d942838f1682333f845e886e71f6e08cc1888acf163a2d1203ec03b2b225d9c673406faa4a12e402d946080470b5c066802300de01f408c8365288e0e341ce84b1208e38b42ae8267161213242658b1129e627aa1cecbcb160a173c133826517a2568c720438d85ae0d941c6839d208d0e36066806f00fa2cda1b2c0cd00de01f41b2838d1c5a099c07a438d89621adc582436586ca383a17fd4911bdd046608c82ff04ce099472083e31fc10bfe219857b166e411c716855d276613fc36a95ff19b1046608c86b71265046612d8b3701eb0464716407d8076549425f80550882549425586b70f8e2032037c023019a0e3403780f505fe01f2285c55d0e06329217fc07905fe2b0459b8fab0b02288a17fc38d05122c0c4f584c7160903d6a92944680df008c066805b097201bc03c80f480df033402d84b900de03d61c6807d85122a64582823310b901be1c690e70ea9016e33397708047451406682d700b603d4011858b142e00ec10f96f68047161401d808105fe008c03796f706ae431c103839d06ca01f21cec3e305150d9612d843c81eb00ec8a281ff00de01f41338b0080fb4c8c716406faa4a10ea02dd14506ca19942b9805b00de285cb7b406f80b603d41b28679097215cc2bd803b05ae033403e80812dee142c02190c70b46157403740f59c0208cc564406f871a00c4a3787a30f3644fc84e85d925421b54ac68b371e2d016e1b285730aea19e4331803b05ae16f41ce80f500de42b458f93ef066e02e402d84770c261f8c397405b82fa016a2dec3650b4700ecbb3843a873b) (ReplayFast.packedGroup 6 0x96c13180ab257a05ac81b429985320364112846b0ed10a6606c822505320024199846b1c650cce23583258012416431d8031001246548258c79061b16747f3429981b2089414c846b06ed0a6649380d8847714ec4ce41c78536319a06ccfd301b2071c86b803729ee3f8402891fd0d9e18120e3c0d923fa08947fc8ffd2f823f84586811d00ba1b9c0e394610af63bdc27284a109e6213489f862f2c5d071e7f086e7023a126c77b84e509e6213489f965908e23ffa06ccfd301b2383a072c77b0efe42241ab88a681b3036411281c701ca5654b4540e5838e0894072814120c503964748557082e039405541c781b208940e390012b2a3f842a9805108e6519c37f958d07c201440b980311f0602c4018849b0f361e7c84e87b7018e0c4411d8fed216a3a5211dc0511f7a162494a41c7a002071c06c8051044a11cc0cd85570e02105c3bf816b0a1e0d5c0b980510076143c22e823b1d7e0a561e69060847701440e88ec51d664f6c31185950f362e1c5a78beb21320d141b4922083a301440e893dd030107462729045009a12849cd93fa838f40047f080d9044a11cc2ab80510076143c22e82630d2a00c4337879b0f3e427440e87b703023afc75984a10c4616545ea8445243a132c9864181a16a3fb20b9cf1707a23ca206cc0d91fa505ae20b855701c903be373842d09ca465c400881f108a0cca06cce0f20023ff4112873708d60362072c1810292072206cc60f01b23f841f18ff881b311cc06c8ebf027e155c2398c5718b63acc7628267010e024c3d1879b0f3e44fc44097830f6e4ff485386d50db21b942bd958d1cbe13a4a23849b006202c406380c12eba15f418680e5052a0a6206cc13f04ce021c04987a30f361e7c8f3913f0fe21f7484e881d0f6e1804216804d02d642d4850906105260a5c06c8f2902e600c4058878519d23394317857327ea074419286b3061a0fb411d80ef0ffd03662ab8181006258140a580af01b2148c28185010ec6126c8e581c68c031e8c44086008c1f183c0a0855708e619ec31787408cf7099c04984170cf63ffa3a0c14905663ffc6438a3a8c031804822460f88e63f840a282670c1e024a39bc4710449183e3078ffe8cf71e8c440913f0f36021c9fe86d50ef61c5c3018eb31842397a307c79b213a1e8c89f96591d8642d482142258d9e183c0258051044a3f6c7e88667ae963f5a112c04b00a2183c112918d02a647f486b836b0cf6199c3148009206e31147d6467ba31a054c08e805d0d7219ec161471b9fe21b2e29d87368cf718a425086830a7619ec2728efa8d0714a434146b980123fd2333c0092099183e7e986cf00960144112918d02a63f8401b91fd21ae18161b5845d1ffe3fb43118595169e16be1888f8c844b012c02883e10449101627f9161173d08961128377080914360048e34880b383c112c04b044a14342028fdd03f6181495e440580a20f8400480510b5e414c82a92bd006210122d7c009285e20d48f3889104b64af47fb450d844a012c028850d0a1e1d6c2d79751203516beba5902f0a5e12c425084e10eaa050442288490cf6207441f84450b5e135a286c0090a1a143c824863b23291436004850f10da3fba112c04b0a1a08947ee80310aba1bfc0fd92bd09fe56347f0825b09363c1c0559295016216247cd831125b90896025850d044a41a42ae86ff03f613fcac68fe1093602ac7929295016215ec2c481e11f710896025805107c208922fcc7e905a2003492a87ea844b012c286860f044a411c2ae86ff03f613fc3338fe1093602ac78b9295016215ec2c481e11f55089602985f90c4600ec02884b1200216542ae86ff044a563406e80ab09fe2f3453280d71511183e286804b0bf2183c75990470536157437f92bd2b1a096c0558a111e2d183e2fc94ef1d291816aad92948bf30144837855d0dfe07ec27f958d1fc2126c0558f29252a02c42bd858903c23ef2286c04b00a2143481490252046143c0a084a125964062286c04b00760144287845d0a1a419c82086232ab9143602580510076143c22e86950a1a014c30286230bf118162878fec8bf312c42ca8bcd0a3b5cdc25f871b00f60cb4365450d90da1432287c03b08aa54c4aba858705ae12a222ed4a708ba167a286c3cd1d7d0fbe19e87a687a353bc72f43cda9de40fa180c0091fed08960568291044a2f54547850f0a1a18148c792c683570f34ba1419f904e1ec4054416ba6b6024a025c04b00463f62066d02700df002480f404b80960334011819f0c1e01bc06f816b08de17e46be416b9eba11bc8c6934d2032047435c406f8096008c03780df88de1da2037c04b033e183c01180cd1eba408c296856300de3d744968d7c80df00fc237927b203212c44c880df00dd012e0cf803f0c1e008c066804b02d606ac73693412ab239620d5c16b007e06ac0b783012682064430943018d9e1da20d5c52f007e11f45869341106604744458edc82d73d747518533060240643678d7d01e22c3408e814f2b7a3c1a025c60f009618b43a4404b8c1e067c01180cd199e332c7ae90231d4614b40258fe10ac6453c443404b8a5a1384a3a804b108a1714bc2404b82de1384a3a813d108a213c84e882f2f0a1f4c977816b014e14742e381ab00964f541e883ee8c1f067c011860f21b23f52307c0230c1e1d047e9860f08de)) (q (ReplayFast.packedGroup 6 0x195c06681a31fca0604893850a83471854350850d034604120d2c03b0a39068e35081a32516126c3418e1283471a8401d86cb1c06390c39495b0830338acba58e24820b002471740cd80de11cc7f08e0f04c610f2065c47500dd0246287865680df1b3c06591fd00de0244014861507a2195c2ae86ff2b1a3f4c0668e1b038e3c12066c09105a9032e03780910052185403086571fa6032c58690cb023a1774004901b0a760ff4272838a819702447e980290c2a002470d82a30a9a2bea037c0cb23fa01440488029019a01bc06686150012068c70d40cd80a23f3c7519019204e387402690e90cde11c42a0879a819701440488fcf005218540658b0d00ba04740668105205a52c47854105a19603347ea825b07390336751902320323c1c92e84712049032e0288471012203340148615019600a4048861500120412065cfcf2046409c8128e1d0a4e43a40654105820a4072048c6cf0121046622a9697084a54c2065d15d08be0462048c0290c2a024432b80cb030247f41e8855d0dfe563400481a51c4a3c3c0e3c7a52ca9069635083768303032c01480910cae06040d280091d59069601480910cae032c0c08615034a3ad49f988352962479c72e94db00ba370a0d2c0090195060630a8009030240dca5891951e1e01747124181801218540c0805d21ae432c1b585dd0bbe0acc1129461126e2524081838906f224e20c0c3770012098c0e391952099032e01480910cae0f447f080cb23fa1bfc2ae958d1d2a383c7f68263006202ac04a879b213a42d47ff40cb9d2a3f8401480910cae18540c081a500ba435c865836b0bba177ca30810306f23fb40658fff03420a6c1f48bb6834b38b4a778e3e83030a547f08263028a024c3cd909d03023ffa048c02907a2014404881a5061a47f43308009185e389471984712a3e38c441a87c10fae03646ff8215288a375a186c0290c2a014404881a500120c34586805d219604742238401206e52c47874447a09652c478e440184b600247f7839d8dce14ec199430d801238bc7128e3327e614ec41a917d223e0e720d2c09100a200a41e88fe1034a47f47168c331b8a38f42388e3b141e207c3eb80d91c0208546ec8129181508562ae80f92766563425286f32466181c35141a5812201440d28e3d1d86410c02e8f27069611c483241a59fc208547f681a51d29085608e8b0d2399069601486151fc20f447fc83cf094225743d4881f26a63fec44181610aae19f2048c0290c2a014404880310619024601483d10122069206cc581080102467f080510a6a02442388ec3208641940268031027e4a7495940919fc2014429a8615012204fc74a80930f3607642ae847101b21b5437286d92b1a08544779040842b00c440e909d010e10b402690a12566111c224829323923c942578593016208543c040d98f4644fc30a85d90baa15b42e38fed0f36207484e87a30fe2428450791c927ea220c14b829319be16b425784b50afe197a048cfe100a214d401880910f46167401880910f36207484e87a30fba1fc489f855d00a211c42be85f30bb21b54ac6853701b117ce50785811f5506967fc80511fc214d40148615028a024c3cd87a1103a42ec2f984a1034917ce0288ec3208611c4507906486bb0d7444c459d8fba1fc489f8ec30a6e3a0a2becfb90a6e41922b9c6671fb5150640e92b3204914d613191da861b2be418645238d6e3ff2274ce951f1a43147ff44e78466254a222c311027e02fa20ec6e70c92579a206c26706ba02421f6c0a707b70a6c70b421980a208621e8c65b00a219621aec6930f4508666438ffe81b303647414029843201440148735092e00ec1ae43cd84c600c409f90be847753bc7f6422585363fd210cc0290432089481383cd08aa1cd411d84e72ec90f3610c80cd044b00ec0148735044a11541e68ae50c7a5d9211dc4550475089601d80290e6a0f3431e83d1044a47f401483cd0c7a08641ed8e331f62151c55943db80120f32112c22500520f3431e803b0e6a0f461a29214844b00a41e6863d04320f44be0822487a300a41e68219001238cc7d8854120950f3610c8ffc86030a6cbaf421980521cd401d8219068a0c04318921486030c047e9436980123fba11dd0c904765e8a180c0290e6a00ec10c8301068b43244428a21218e4c0210cd4ad04310cce658845f296a11ea10cc3331c1200a41a2803104325a021a2cfd3066700ec014873515ca0c063199214847700ec21f42258e6a1c447f38009233226ca06cc5f3009a3eaa014c0d90d9e0c0401480d9044a11cc3678298805308942ab802923fa0364199834500a23f54661823a868b00a419991fd1faa089401480d9066601741a28f0b296211c454a434581b218b411280d90aae08ea199c22501b200a4be086cf08e60024199805121ae0acc31d836b128a255414d8534866700242ab91fd2322267429d8fee85330024749402981b20894014800908d63fda014c0d90532014401483e10ec20364112829900a20f84014800920424f0c41a91e7224e406caca92bd1f9e096c3374029853201441f0822501b20a6402880090b9600a401d855708e618ec1998c2f068a14ec717959528ce1bfc9648e252b1a03942f1840d083a06ec219957c868b38d41ed8dc28667036414c80090c76089423f883523ce00c49ed8891011e) (q (ReplayFast.packedGroup 6 0xc44a51450b805646d4ace82a9027e35347c44449805656742409129023a20cc12d909d075e23fc2c4802b008a5274051822b02c25aba1d7c3af089108eea2b823a89e314bcbe38ed089d314bc725445f8a5e41c2224ceaf207a35347d34447ae9e372a16ac485106e448c10ad1ff008a0b52062c0c51ad2031422382150892002422f8c711e09117eb1d8294889300248938e1a8007000c00593b0888f11bc10a43f587ea1212220d13b0229109623c86150c62012a10ac79d018b031410a8401801235b21cec86d1b210c361369228842b03142378214831b063492c8114842b08542128d1d073a35dc220840104ee453c04e811d0c5a14ec240883d0fa620dc41f883522fa13ac23c830d181e03ac25081af09be568427a83e90d5a34fc36a844888030e746bb84410c5a100427584790a76120441a8837107a45f488f883f0fa6111c6a384a101d64d2c27a81af09be3fac36a83e90d5a11263238722888f26a46a1439d9aee110401f97972f82432c12d8099023a18b41ce94b11a65110623c80511ae910c62e684f4884b085421284410862111c316886d08e236aa223c4250c5a36c2220d1951a0910f68f38cd8886318b4689442f84de2bea212c47900a235da186cbff1db9085610a846b061910060a181371a8d0c3601f8099023a35cc2948621090220d48be93e31ae508568938d04834b09e4380864d0da20f0a07ac0fb01d622f2062c0c501ea11bc186821504ee069210ac30d2f22085457495031cdd0ff61a58e86842b5e5c10a43f590e21742186d12706190eb673f8621190a4daa1c5cf91255a402a1a5c0f103010cce30d9194861b5e446de42d5ae5236ea11dcdcf01da568207ac47905aa08ec865825b07160c3411d8a1b05aa0ccc23980f5115e3e42199c23b2f2e432c12d8a1b05aa186c7c5802f069621bc77a85810472005cb00423b861a08ec706847306650e2e2e493f715dd0d2e30d85c508f24fdc2e9432588b60d2a16ac32505a90cce70980f58a5203d216ac23b05a90c36199830c86972c948674333801217bc749430d84760c32192c53b01e90c3600482d59fe60a8e9468e0c847744949ed40c5818a11bc062823b052b2ba4583423b88ea449c70b979718e23bfa11bce35251a415a062d7910189086623c8feb046e3f92062c2192f2a031411d847900a2449c6e540c58476449c31694d9106a1ed441b9123005a552c8ff91a301da128408e8143001608e40628dc11b760c2c13895c708e21b543388dc88477449c6e64219af225e5410c422584de36f210cd54b028204dc6dc421598e2395a0e8c4ef26324bc20c2c137212206120d2d793013905ce2e284e5290a4e0441a8833086210bc8be922509e2422c371817283034f0c9be967a82e71b5c407416b84d648c207cc12b021103d6ad693752b61033631683328197171430d915c812308acb4d406f80a6497c1d6807a809f1874b2c829b10f21fcc8e7402980de00a41e883e30052013c287846d0cad013e03797c101220ddc027409180de00a41e883e30052032c0488657009e18542878009232a406a065c02907a201bc1f180290122195c287804f001200a41e8806f0c2a032c0b580cc8197013c00480290122195c1e8806f01f2185406581a5019b11fc41a91e72caa3bd2065c009019614bc5458fae81970024a468ab31f590246027802907a201bc30a83e3012246547ea409188da013c028802907a21cd4048892706490246014804f00a2002430a80912096245c8284091924e013e0b980cb00de00a41e897c1012211bc80c80cd009e3eac1f1825f08e603d482040cd88ea0246065802907a201bc066901907c6024406680cb08da4062066c0cb0052060432b80cd2526411411d8eb28303032c37c417380de5f0470740cb80de5f047078fd300de00a41e883e302e6032c027c0290cae01bc2c4804e8197032c23982fb087905ce23a80cb9fa6060403780290196195c0b995951d8253bc83341739d2a00a40658657042a110c0b981d10529032e0c0802907a201bc0658c791ff508560c0802907a201bc07c816b07c6409406580cd034a195a0c0c181042a3c1c1a58ea2842b00a410a86570302110c10c8173015602c4a738e94842b01bc01483d107c6032a0c0c02907a201bc07c83e30302069432b80cb0e9906961f18149082e1c04945858904fe141c12183c302fe05ecb24418180de00a41e883e30e9a0336037802907a20f8c30a84e901970fd4028808d0a461fba037c06f08de032c0c080cd034a3f420e3d4a70b4a2a24220833d24c106962398572819b0604066802907a2157406586570dfe5634037846f08e647f40d280091c4a3c3c4709634834b0604066802900de11bc8fe8615034a1a8470641a5801206067e98fe1019a00a41e8855d0196195c37f958d00de11bc8fe8e0f1fda02ac2398ffb0062098cba08ffe819b01bc239846f0052185406580cd030206947e786cb2066199c80e41a5a05e1a1480d418188de014c23980290cae06948118815203240a481284e10a4e12c496a882310ae146c0b08a610c12264a066c06f08de014c23980290196195c0d2803b0c2a033458690d724f6047422e836b0bba06040e38fe503463f8a0e3c36900121c6a0d1c52909c20ff20c0cfe11fda3fec2588fff0b2a16bc5a140cd80de11bc23980290196) (ReplayFast.packedGroup 6 0x8606281e300420bbc1b4822b033a2c1c11b847926ee0024acc97191f6508de58380092b320a9482b419d88f208dc9bb800908e606748298fb3047254cca17419d88e600240ce942f106a479c8b6908304b61b2408e87090826571c11d83be833b00240ce8fae846f00247fa847908e6002422d823700821d3ca17883523ce420c05581c50ca62b9417e9059047e5d9211bc009046e3ec4b8293ba846f11cc00482372e0a0d9211bc0091f0a4142115c36905e208ac23c9377160e00246ff834b1c69075631081d4845708ac23c93771c0e172c11b84731c9a54d4413879925d908ae004822a875f2f1c701422b88f24ddc6ff82390c42116c07684731c6214bc1158e370d621c641d793d7130d0ebe5658a0d276e4fa21d6ce33178e3812178ce1705e2002471942f188e6383430d8d0f1c250bbe237802085ab1c240ab850484571bfc326855d08090896a5f967a8433311c70b42158af616e48d6849b09b50756a5e967a8043008414c800903aa3fd40048479042a4ddc7f94215801235347c541d5801217bc7fa419d81da0602010c46b004102de07688cc812300ac31097c6810b154c02082750b12075431f926505d6090412381c910ce0732010c02100123a4c3a7852f06ee0674ba74021818a078c0108091016e021474c821504325ccc73c4219842a186c29794b31cd5085674e9541106e20fc891883b110220cc7c28215082639ec68480ed2c4a46841f1822b0a5e186c2e584790ca65a6c14892032c7e1444a4f4215805659fcb294085812202142f7900c810b02140cec615005650bc297819c812311e405b85cb043208946e68dc90c3614bc04882151b9e15a438c82ee842b105430d941d106e448c6dc80f1234208ac41d8881030236ec138915705da03ec16a876d052223642d9963e812337246e6861b0b8a172c20983ad1b9a507441d88811b9e48241488837224611e432982150122468a112ce130c5a0bc210cc2191b9a37246e0861b0a5e507441b9123107e08946e783ad1b7203c48d083a10af606046dd85b9154a46b21d0c61b283a20f43e9852f0b8a2bbc1fa83a1072e462a112c2252b810eb62ae82d58c3650744198d092c4a03b441b883f224620ec4408835223e14bc2e282d52346489c24d84df09b216cc5e44219808a086430d8e4d06f714bcb54421984320bc602291fb28390bbe32980d2843317bc72640b78c5a3a5c708808580565f1a010c021016e0864042423f8c4208fa10cc6152b6e0bbc015861506360ebc894825b05e1021630a808504310bc6178847c8433391401590711d96117ca17819da252096c178408584f218540ce808508f9067613c84790a4a454c8a684130e021dfc3bd835706f502161d680850c2a0bc205bc021016e067410c83c087af4e8c28e43c18c4240421d7c6210a5e41ea18dc6211dad0bc641b91231066427401596ce8433185431f82f10636185410c8fcd15261e7c89187e48637188431b8eda85e300ac1649367257906760ce82ef8c4239420cec615033a1bfc26082ef1c160c6c2ae82f12b1a146a18dc6211c0e39346fa802f25ed0bc620f855d0ef61dfc941831b10510bbe3108dcc833b1884b8f40b7a00a38441d680b722a611f40ce8f50816f0eb4708861508f20bc48a6841f05de420c8b6825b016d0bbe022802b0c2a1e6c3cf909d22462254a07829104560bbc13a8621286d0eb63108ecc85e300ac23e9129106a096c8f39083016f2a7c1d740858c42391a010c021016e02142b684470ada00ac07694532e6639da05bc085200a02dc01584790a6e51dc1f187310ca613c4015936904b60bc476b8ed12a763b6205bc4e9088d02160428479016e0aa408e91f704f20eb416a80410b1249921d6cc7d0a550aa63848c7d2b2d02de38482790826055cae38af1016e00ac28185252b3a1b1c11dc0ab034b561c1b784a7094a0c7c197933b2d9102de0ab8709016e1bc416a40b78a4a140a042ce1104f211e423f88351066479c84e9083023a02142b191530e9219347b289a3016e03ec46988390e3204cc7bc40b7a0ea3decaa88ece810b09e423c8413016e06948a68561010a148c1eb8ecd1d9252a476740b7a5063d9438083be810b104c0d285288043008470a802b08fe20dc89180851d35008611d80b70552008423c85410592376c23f883523ce374484142a9804211e415482c91bb611fc41a91e70e1e56ca154c02b2b3a120408e82a8804311e401085410592376c23f883523ce398a164c64d0e410086015847902964b240bd82c90a4a376c9d9958d094e129437a881b09760074010802508a210e42b99369065e096c134831d041e3222164c14b0056567424082a9906a479c8b6825b0552010495685890bd2206c012820f08960b22154c50b055204fc1d640b7847614dc23c8449229a1934015847f26d220d412d91e7210604741d7928b0b1213041e080b728d508ee708823b0a5e384a11dc4850af2126c11d925705a915e694582d48ae71294253867f089615e2228d33b0866114211dc837224620fc11d456d8a5e15247be4541805631ca29bc47f106a479c28e42f1890220cc84e802b008a0294178949c8a5311e42b085231d0a3b347648ecf04721ac438c8be114422b4a291c045152e519228ec0ab2105146e2978dc91c06377411c804501da3f94286c0b10252)))) (q (q (ReplayFast.packedGroup 6 0x4134177847900a20a5400497c12a0640e218dc31b21ae0bba18dc1db000600247c5838d27850bbe0ed80091c1a00248938fee845300247068a8b1f15079615986571289076e1e0846f05fa076c23c80511aee435c6aa80031a3a0a6c23c805100060aec15982330635076e0ed847900a211bc17e81e50b120d946bb8d1d1a0a000c14d82bb08fe223c1fd822883cb0bf4235800308f201440f28d151aca36b496c91e7106a0d94a0e41e585fa11bc0ed847900060aec27580510c520bbc14d82b306f6251449085dd050a177c4a0837d1292094c32c890b0e6a0ffc44e87f90b72251c1ab876f126e079449d42ef88d6000c68d8d29072233fa0edc2ef21ae076a1e3c0b103c1076e23782fd05de11e4028803f2ad60d946bb80031a3a0a6c0018d551ad608cc12e81da85df0bf46b8847900a235dc68282ef00050f0617e8d74874324242d6893086f7341412f8d5486cb18ec001434b85760acc490829b20210c6e00182bb21ae094c48542fd800618ec11e867685e325044a385ab12850bbe9ef94508553537466342a5857608f4129891a847f479c44d42358dfe394a117c15704f21c24ae39167202e320a116c05104f2313210bc7b125e5085615c833901fe2fc20eac14f2682348428140dfad7648e205fc24117c902465f882b88007000c6b480910006037a048c003012202fc7478479042a3a3c0048fd103aa085c11641d5807e11ac1298217045e55ac7e7800503aa3e8c11c8311121907567eb8f870a5e03b40ea422f88f22a5432b8fa100961ac411c873515ca2b82116d0d71fb1085e2f78fda8123000c0488e8f08f208560288009054a11b480f409180063a3c0018e0901223f6a062c1572af102fe0628fd50007000c200846d017e03140018d711436085c10a803f1e42001486c80fb045a362c1128d64845b00fc790800521b203ec1168225262908b601f8f212a023f9cb9a86210a9234cc242816523750896188969e842f085401f8f211aaa16046bb8d551ad615241784215a1b2350a0c0c165183902fe23680be821309bc33740bf83c6000c0628d71017e0424682911108f208542358180842b51641648d528303047415496de821335dc682846b1aea188401881090b1211fc41a91e7011e04fc1fd8d6a821300c46b9852f2b3a46d408e80ab04b65b842098709077e0694ae340bf800603146b880bf1a0a18b4a578d42817f078c6828d770c5a172c23c84b7180200c46aa951f106a4da48f3825b2d72595420981571a5e05ec1f194770ca65bb417b409784de3562010c13f1ab1000e06280210006025c05f800908ea3a4a05fc10906d1025e0018021018a00fc04b8181042a4d0486c847900a211bc10b9263023a3a6c23c805101da01147aa80bf25fe11c479740bf8a9202fa10bce891e8a4cbc7764215807e3c8486c846f08f201449a08e9b005e07640768045274206a40b28efc835306a476e418188f201448024097812e060423782a5143639ea0c0c03f1e42436423785a71cd603c49a0967b1d2230f472b4097a19611bc139802d012e33dc74240978b4e3a5a001c021018a000c1b490d925c5001619084a70d31000e2378021018a001401f847906d243647908b070012000c04b905720723aec9bb973501e201147d982011e3d025e86c8b07001211e404b8eb926ee152407881d51d01025e00480972e6a3fca04bd0d9160e002423c932f01ce3c749bb854903aa3b9a001d0d9160e002401f8f2102123aec756854901e2000ca268835107a00b409a911f0f6a1f4c04b4109a1b25b1458340058042031400240bf82ca4bec9954097817e0bbc0d74005800a4c440848a1b007e45bc7908181012e5cd408e821501e208942a48216844b3ac47458e65187a59ea10bc1d51cf508567378e691dba00b4076831101625284b3d4181863639dc07682251d110426084803f042a5cd40788181005a4e840b28efe842b03b401693a102ca06049a08f34830300b42a4804523a6448c41b95b0821300fc8b781090301080611c850c821300fc8b7814f023a3c8450d8edd08d608040848f4284033b74022802f01da47fc05893a10f223b7c3da973a83533f9c076844f0a1a3d120c0c0971ea9058e100928a800b00fc235822d1e4200140b1818104e65374b628e65233a3b4a0c0c2351d163ac411c826b062204d40018a6f2899058e01f8f21030209cc93194dd023a08fc30d85c52a8220ec440869f107a1f4c41b883f224620d43da911f106607642a480f1000646840d481af02c646f472d91dd07425894289821482c739847f2822f02c631241c782170ba906062f783fd2a8220d43da911f0c36171479080f1000655640c08f891caa584463f4235808a5204a24802f1f91001601f916f000a08d473c4005807e45bc79085c5000a09cca6e8edd2a8220cc41b912328ae39d4ad7800f1a1108d601682351efd0bc61358aee800b00142f785a71e8d00167348e6f062209ac847858104720012177c393071e59aa11fcc112a8108b631690cb04b609cc11f8cbb1d9a33c41168fc4847f550441a911f2cd217bc1e34021804211d4010823f08da002474984790012014415280ed28ca14bc2389050854b0114b4c423f804208fc2378376847f11b42388661008a00241bd8e308477107c56b42378e2e281a115c23904d247a20ced6d70d75) (ReplayFast.packedGroup 6 0x9240538b0704f75ccc71a41798012000c01d800f03463c840bc814c8347000c06580090346076c7fa41a38346032c0048003029a09240538b0720ae38d481c81390c5a10ba053d5312aea5e8c2c280a6829b032c00195670299068e00181a318d2003c8fe80cb0012415c71a90390c5a0a8a0d1c00f000647f406595670012053682b8e35191e3eca065c009019504be13c870908262bc40ab83c3034a01dc16a84a702990396ac680e482174b0c19084a7288d041e055973e8197032c17e81070c42003c13d810b21ae11e40018029160e15242428835107a479c3e981a32e66585c712410b8006003c06582fd020e042c13d836b08f200a4583862100761524097918d24f601bc15685dd0bc20fdc7ef42ad85fa000c007944709fa13e44a889a112da0e4c7ef412f88f2000c0148b070a92188423c800300522c1c242883b107a1fc43e982ad025e3e2a156c5a31d4109ee001803b2cf2042a083c00301964fb403b82fd001e041c1d4921b04920cbc19d833f185e4c1c15c9733063a0c2458341198a8e38da083c0cb001e0bf408386210231041e083800300ee11e43848279055a2c1c0ab84132b8e09ec876868f065608b2156c6210a92000c9f68077090a20dc41e883f0fa65ccc6e182ad0302561c6eb42ad8936000c9f680eb18fa568471b41078c42041c08cc00327da5c3436491e711223832083c70904f217a206ac46b014e5e8cabd969707de0462053c4550076029c083951d01aa0cac2d08118820f5a5c15692808197003c083831f29be000c23c80cb00520bf4583862108fe20f43e98fd10a9210da18fc0cb05fa042e23c80030052042c58341a388f2000c0148b072296386a083c0cb001e0ee406582fd020e12ac80f410788f2000c0148b072b32041c2c08dfe820f11e40018029160e5aac6ff8e1b04c24d92065c003001e0bf40838b0723fa032c719862108fe20d48f381a31f6205e47f3813f2615068e8fe837a81970bf40838b07001e032c0bc81a30c360c6e7ef82a384de4d8a0d1c2fd020e2c1c007800323fa38320bcc0030492003c23c965f07c6194a0a6c41302ae571c89890172df20c7a065c00323fa032caa0410785fa3fcc17e800f020e286c085d5991c19041e0018077020e4d34865825b0c3611fc41a883d223e1f4c1fe8e8103023b9a083d44d01970c6c41a40a7a6ba2a02007c00905fa3fbc00482fd1fea002405382fd08f2000c007807700522c1c31080cb020e3832065c00301960bf400780770c42029c23c8029007611cc8658b0d00de2c3408e8479000600a42b190cb0b922c1c3a4896d0bba068c7f283f12039032e17e8003001e01dc31084790052172423c800300ee195c2398364814f002417e800f0006029c03b862108f200a42e4948c814f0bf40538e0d298a3e2a053c0030076029cab582fd1c19029e17e800f0c4211e400180770052172470690cb04b611ec41a911f07fa3fca007c2fd06d20f040048621014e003c17e919508f2000c1518028814f003c17e80a701960a62083c54d2ac1032e58386212286032c2e481371066427407584a10216482c0008106825f3f447ef829b29c1042e09b8833213a20d43da80eb09423164905800b020f42cc7e740cb8b922c1c06580090c4248340018ea11b8653e4091883521823972065cb070c420e3458380090c42450c419909d106a1ed400184790246053408340a785fa003c583800327da0ddc310920c801f0bf40048ff500120bf47f9800905fa042c583800308f200a40078b0d00ba5f0450d8f8b023a01267ef8ef50dce0c442728035016212843a1400f80120bf400783331b85003e29d82fd02162c1c0018479005200eca428835107620cc440839104b604bc18d800f00123f7c0658e0c801f000c124909d0112186c2e284790612563c1488653240602940538735001e0124b1283d3252e05e427188aa825f5214419909d106a479c30d800908f21394b009625000e22d445992a1025e194c2ab8e308723521441a911f0012000c577966b0dce0c6c7ef824904e24ed41d0431ba3ce00241bd8f8a82170bf40048ff500120e442a182fd0216407c75c94f9106a20cc3da909d029b5adc859410b80120e442a182fd290a171430d8835107620cc8be911f0f82220434f83f5135205347508ead06363a04a608577023a042c72e414d8c36150ca428835223e45f44d4800911120534200cfdf0aee3bd20a6c543290a20d488f888900123e2c1fe825b029a02721fec5c5211d053637b814d1de90fd61c8861b00120bf41bb97632ac10e461c883c185fa1ae21c8c3910c360bf4241439185fa0e4400490cb04ee096c50d8ff30a86120441a911f22fa00244d48aef0b023e921c8c2fd071b150ca46837686f73fcc9e28e0c85fb0f8400142ad865619120edc455219e5eb4ac8416786ba34a2001c00300120bf46b6400388de11ac23680030576076c2e5847902ce151c0b9c6570095059e0b382fd0006076c9ff883b1066220484e8d77055a35ca0b3c2fd1a39042e2e2808b021605cc0b3922286cb1aac025431b84c2423a177c72503d90a56118890e845300249f2903883b7002411481db1ad908a600481db1fe600240ed847900a23fd40018229052a00240ed90d71f1618a411894551ccd08a600181db08f24ddc11442958012076c23c80510636)) (q (ReplayFast.packedGroup 6 0x3fea23cc0032001117e0018e9488a3000c7ff444f800632b2225c003208911260019040888f000c6c6443980063eaa21bc0031c5910be001903e884b000c80c441580063352207c003208d10160018d988803000c6d043fd800635f21fbc0031f710fd60018f9a87df000c7df43d3800635721e0c0031e810ea60018f8c8743000c7db4391800638021c6c0031f790dee0018e1c86ef000c74142a98006349211bc0031d8508060018ea2835306a47a881a9055208dc7088463040208d46c78eb52a52406a11ac23529de0c146934235860a35fa100ca1b2f824a34bcb82351b1e3eb481b8f1901da08040228eb4846b08d41828da4846f0aa411b81a9231a04742f6846300ba11940c783670086165478c8eb5222a41221b3d57308b2529c4bf42378552118c0d482a90bda38bc2ca803b08b211744bf41a9855208dc0d442c38e56214a0d4c46306ce37941bb81a905850dde73883051a310b0e1618d492a523d6a161d4ef060a35120d4c03f14363c8499f9341035239c41148e7683533b740d48d491ec20b0c79f436981da08020d4c229009a06a46a843679bca463423183338ed613e417e4237a1b208dc1998dbd1c1254a4682433f867e33fc1828dc2867f0cfc1b2ce1b2a52342a19fd4ef060a341a199c2a9063f118c18dc55b05fb1dac23284592a4a25ec4bc84cb09922334a798982846f0aa417e8236860b011cada423788c608da146d4a704b2501c42c42379c1a156c11b864f051a123a11bc465046d0bf615484630bda55cc01d8459294e59bc4bf8ae50b2a260c3588e3685530ab417e82aa8407016401b957508aa029c2c281ff04064214154969685fb43640ee42d1800635ba0b5c90f05a200340b587ea8593187c90b42c381da011410042ad80063fe2155c0031e9d0a9e8c6876b08b213e462e42998ed61164ab9952515bd0a36327863f08b237e45e38d0484f716549008bc1099e2f5203ec45900f9092e11c858100d65e7c2e1423ba1b65a8a11bc55b1c2a171430b82371a0a384c54e8e18846f185c2e28595046e33fc50391ed0e2e0a4411d42378c2e1714baf82911a0a08dc11dc651047508d66b888af1f1d08b6076850c8453350c4578f3a83bb000c70741a38ee60f420c4c64d271901a620f938d2cee01a20c0c13d233d05e60148f4882d71f5c1c141558aba07220a6c4a10311034618884e501621d0a024c14f0a05003e138824900ee0cac194840f189900262a99394800705340018475001d000e14c814d000611e4004800f00a23fca001c0492e66000a024c14d00060024024854902aa0df406883770aee537c0b593ff106a45f42008bff1fdd0346001854908f2003c028804901a210942408833213a20d43eb800902f23e2c7f892ef001a00041c1417980923f420aad51f0092034441e87d3000600240aa80030a9220f43e98009086d05ae00487c882ab3f3c80e816f0f190346238800e800711e400180490052053458340cb8942031a024c00f08f201442368483029a032c58397330091032e00480cb00060c1400781550076092418480d105560a9c1a2824b194e59820aac04908f2003c02880092e0a0772065c0cb029b11b400740cd9fca04cc32e40cb8c5a0124004831a8093003c2368048816712843e2404980924a641bb40498092286c007846d06ed012602480cb0166000c8c6811d219611e4007805118c22c1c0668fe702aa00243de8fb0819b000c8658c6106d2172416186e70006432c12d918d023a0332059c479001e014470a80cb0092003c23680b2820b128418880eb030902ce5838105016600246ff862d02d502ce6fe80b31c490126007846d001211e400780511fe6002400183770196017450d918d023a3fbc0248f8a8197000c0658c690196286c1bb4119849200ec18483e305560a9c572824b2cc10346323915681771ac426e80bb21c5032e23c800f00a2000cab380030076032c79083768197000c03b8479001e01440658b07001238349a68ff30c5a3a4c2a48481107a1f4c0c08ef48197000c007810b0012000c8fe847900a238cc6ff8e2504d61604316831101a238c4297941d019620d40a68e3681a3000c8fe8dff1c4a0c4423c80511c6609ac0688119051a191c576414da23e5a32068c553051a0c44575826b1c29032e323855d1691003e23c800301a200a4065800f00120bf458390210c7652ba007c2fd029a000c065800f001244ac71a414d85fa0024001847901a200a40658b07204218ec114919b22f503460658003001e053417e93ed01a205e4583800904f505e60018479060a01dc209812f0752092419d833f04590346001814d27da0bf4065800f01a22c1c004903919b638d41d4944d1f66300c41a40d18006053417e80cb001e4adc0bc800920723ecc01882692252151c164905a818f2a4c3cf87b70f3620743d187dd027e0c44134803306ce034406385ad2c8d05e6001800f029a4adc1b593ed05fa11e403b80cb007638ac703831102f208d41518e5315ca068a151c6ff0aba13fa11ac5250a8e08d427f4179800611e4182814d02f2161c9f680cb18820bf403b803b086648b419486bb08ee1c9c5a086b11ca505e6001814d27da032c00782fd08f201dc01d81791ca62b942a381a38d622d2c2a9847682f3193494a414d800600ec00781a31e42032c0bc8009029a) (q (ReplayFast.packedGroup 6 0x19b491642038406104c0ab82ff0ab608bc8b3967308c600ec22c95732cde339c10f805b218e15d405c807506ef02ac51642ff89d2104c2f683e1087204bca5c8a390b46207c1fb975f23ce31e466c82910ca6096c17942d7878200ec22c95730ed6118c232821f1e7e3d0c153d52525a509ae0a5826a8407080c135c3a9032b156c22c9573091e59bcb4881950ce61a42101c2030751085eb5694b88407118c2ad85ed00761164ab9876b08ca123cb3794eb094a13f425c864f14e6339c33181bb0cda1cac9168545066e3f2c1578fb48403119c02841e58352015417e40e981d6248a064c16f09b5015607480550192286c0b581e508c6347411e80f123421e3c40e95ad1d25032650d816b03ca118c75093391a3d015650d816b03ca118ca6f803d231a49ec23284590ed655cc17f952503fe01fc041805529e6421c06482a707e23a420f2c5ed0402188c30781e482d705ac2f6820305760a6c31181e508c653bc3148d6c83cb435c0f2420382d6080c2318a1b1ad24ce47e8420382d6066c2f6820307fa03c4159860f01f62312101c16b24c6053c32f41e78b2a18845ce84d5141105ae2f6819b040605ac337820304d505aea6f8a1b1f9e066c01e847f231a49ec9a684590ed655cc10284fd03fe07e403f808300aa191484383290b6d03a60f380e9042e05ac23182d71a3a2f1c74942d7842e0ddc68d8e7d08c603c411e8e812342499cad64217842e00fc15386230466117c8c6934d08c6119422c876b2ae604740ac8005093615ec10f82d71d5a0f1c72e42d78b2a254c59f83111fc90a9e100918d269a118c232811d1cb23a840b48ea6842f0ddc8c6934d08c6119408e8e551d0205a474340e983ce016206ad4ef1f15016602c80d502d6118c074821729de258c6b6421781d200fcb3c819b1f9e0a9c6bd80f101f6085c002814f124505ae12985ed00c60acc307890a81ab016406a846301d20b5c0b594ef12c6364a16bc0e9007e4d0410b42a7978e35a210bd411042e35ec9978f04842f2f1ca5c8d31042e209a074c03f01d2537412d82a705533e641828d56854f53bc3868d5a81d30a9ca7780e91ab50a9e772932f1aad0356129803f0bda018c32b891b2682185c324405987720a9c1dc82a9007e066c2f682d7029e5b44252867b00b2115406a95748cf711fc337d4ef08f90b5e01f819b0bda19bc02c84552aea54c416b80d5a6be0352337c03f2cf21764337829b0c4608cc12e94ef26c219c60b284848cdf109494284828c7b10940b585a085530aa4153803f2cf20fd411b85d908d604d41fb816f0c6a4232154d567046e09ae199918c846f0fd4a77843883cf4a340f3422581d60c444e941e783ce00fc7908e7b0c7a066c11b846301f6001411280f105be3a4a112c2252a0108de73d863d055203c411b803f1e42176413582390b02468465e87908c7b117c2f682c283cf18f433393eb033603ec2318005219619bc3388fe703ce35d2338c6170cee19c46b5467781e208e446b82e7118119c62c085ed1ada03ac188859513ee529c4fc466f9aaa4ce47c54667807e4d0432fc2d1265e142a324c5a7265e140a31ec03726823c842f6863d058700dc04d93411e42463423284590ed655cc08582ff09fa198c24783790ca20ba486382c28c7b17b42ec81db075211f428594b901d602c4987881e833f067ca5c42fd9c2206a40ee863d08c60bf2318c6311c610bf617e8d05060a383231dc55929a50bf66de846305fa18ec2f684650cbe192470d8e310536188c84685330f5e21443a385591c6e0fe435887190ebd197e30a864b0c92386c7188e37211a14cc1fc86b10e321ebc428875e85fb118c17e863b08b2119432f8e1b1c6618744c042fd8c7617b432a855905f9197ea7793511c3d0a7e30f86b1053d18ee22b863b1c1918f60ee81a90c7a197a330cdff29de37ea32fcdbd08c6341407884650cbe00bc9e882df1c61037650180dd13b1197e9bd8dfe8cb712c429989908cb32e5c2458b9282d708cc311826102d60004487416b84660a6c311826102d51926a778e088c7b18f431d81dc8c7b17b41f08e0c8c77165422185ed08ca0a642588e128c6f11643b584f7091d18c6baf8e4a8c5b066c2ec83f1026a238c49d8c97210d18a692080f123d5188690093b929710bfe4a69590856b156cb4882b518de0722094c0b10252100c96d88648007000c17f461b800623a2031c00300c5077e00181de85f7000c17d460f8006321a304c0031331181e00195c88c0b000cb4546018006544a2f9c0032b9517be001906a8bbf000c63a45d980063f822e6c0031c7d17260018e3c8b8f000c7b945c3800634322dcc0031bd916be0018dd88b5b000c72045ab800633b22d3c0031b39168e0018fba8b43000c821459d80063ff22c2c00320c915fe001906c8afb000c7b845798006409a2b9c003205115b600190228ac3000c71c45578006417a2a6c00320c51526001905c8a8f000c71d4543800641a22a0c0031edd14ee0018d9a8a6f000c833452f8006367a295c00320c114a6001906e8a47000c812451d80063d7228dc0031ee914460018cae8a17000c77b450380063c9a278c0031e5113a60018ee889b7000c79244d980063c8a25dc0031e5512ae0018d36890b000c78b448380063c1a240c003195111fe0018fd288fb000c7f6447b8006) (ReplayFast.packedGroup 6 0x10346858e25005e08e4076814306224a94035440da97212c4939882302c2210cb5281ca875f34441d78e3087bf031c1a780090576078c327846308ca17b422c95730ed600ecb37845d0af6431c28381032a4a48b4395840907a6187c35897570c42088c71843d39c6e4b4c72743c78c3e190a1a7c009069e031a1e1c4e106610ee671b8a311c9d0d3e17e82d71642118c1a743958d621b7438c88bb08c10d3ea13834f1a1638cc8d482390b02185c076806b04961e4435686b1223e38dcb47855f083e1944b38434fa84e0224a5c88270f324bb468985c519a2119468842d788ca380c1a48d0301da0b5c1a5d43329710d2670185ed08c637fc2ca84b105310b5e2318dfe85ab45644b742a3add612aa147c089085a2024a5c427b8b8a00bc04485810c2e08e42eb80171005031e06382aa84d700a416841a586060b42063c00903ba0ea40d282ad060600c406382ac84d3089c04a40c7818e143c1684245844e48a2063c47d09420504044842d009a52e41e780c7103e209c2ec91e70f6a48a43c480af016211ecab6850a844f187c358926c834b0ea40d2814104075cfc2ce41a5896e155a0cac61b23561762096cd7b081a364a072d4ef1b25034e6ab94ef1ab502e66d995271b2d01d601593a0803309a454987a30f3e1f743db8c99124a47d403a40098012006412984eb035202e406980e5008a03b4a9491ff0f22479c7c3823915263f3c0ca953681cb13ac0d48009003202e406980e51a8604b40cac157154d04b648e93f115261e8c3f88d690536188c3fd40e59aae350414d86230ab60394aca97091ac202ac5df8d2c81cb156c6ac83cd07d20fcc6b386ff0c960392069c0d32a523e1c25b8fd881a700c40698129896e35d2069cd57081a358a05cc2d1012f03b4010c60f183500660108009003213ac0d480970c9e02e402290b90f22479c54980d32b6e3d2a069c64f0bda156c232822f1fca0a8c16b40b9803213ac0d48d430c9e17b42ad846508c608bc15180a92972207c8f38a93077102a62f68d911b2e1c64298861f01a5025e010800900320aec0f184eb03520aac1688045217203b43c891e70f6a2a4c2ec815704f2104c38483c306160efc0d280ab0186126c16a40218012006401084eb0352118c04b8bc7096e3fca04bcd7504da1604a90886f103a52e46b6402189d600840d4407580661112010c4b70b39006627581a91e76006423183a880333e2c00c94b9103e209c8f387b100ea025c01883050042025204bc55b02ae104cb5e81c880eb52e441387b10f3220943c3804d0032156c2f6825b012e01d432792bf091e17942bd94a7086609ec30f91ff1acd025e2ad81570826459c0e4967301fe05841af967d015101d618280971ac500661e983050871002627581a90012006403a84eb035200cc05c95730af63d2414d862304661cb42fc40c59eb64b4c7af40b98bda1474a7783e10ead01d62f680290ab61164247807502ae031203ad3f100521dac05c84652a4a55cc22c855b091e00ec03a85dd0c962b944954075a7e200a422c80b90bda55cca53857b051e2bfc9f885ed1fa2247c1a54019803217b403a802902ae156c22c848f018b2aa4b4840b988c600a200cc01900ea00a405c855b08b255ccac685db091d01d61e0846300e902e6014855b08c61164ab9876b08ca123ca92864b0bba431c05c94ef069e24aa05ccf991dca28e47cf4019aace0a3c00c80759e7a53bc79f40199f2e559c2f6802908b255cca538aff1f150026101807500320aec0f180b909d606a415d81e30012559c01d85ed018a1164ab9876b08ca339c2bd94a72a4a15d40968b3104da452402182d91e9903162be80c50ead0026ab3803b0bda05fc1f182ff15ca194c20980090bda05fc398812904da1604a90815b90de2074a5c847c82531d142bf401980ea080c27581a9003213ac0d481290bda0aac097c03b08b255cc3b5846308ca193ca53848f0ab2551c27c96f7049a091491a8b310c8a2fb41ef4129821600ec2f6814b25920f840ca8ae50bb2052c964817b027e0c4452386b10692103c24e854280330064ab3803b0bda04a422c95730ed61194673857b294e54942ba8b312292010c0968de92e7e04fc16c8f60825b3da49698f7c82531814b9f857c8033559c085803b029606542ec8033011217b409f83112e7e22dc2d0804d2972165440f8a43294e09642d282271512290451580af003101d610184eb035204a415d81e300ea02e63848279025e0aac32785e680eb559c03a80b8818b01341368f6a81733b74055973f0afa3da42328a391ef901d60ab84132ace00ec01985ed01565cfc062855b08b255cc8b396732cde339ca53805b219202e42ba80751459031628185a1016252e4416881f0b0a1ed406285530936472c8b34129840613ac0d4812902b609ac22c876b021604b43278637091e1564aa380ab1e960c441ca8f58825b3b74055973f1fce04b4b724129825209aa1dcc2d71fc90a8e37f841f0546438494a877f05ea1a5c0ce42d7a4e23fac30f86b10a622f62094c4630ab617b422c95730ed611940ca966f29d6123c24d952509fa0474539864f0376198c39585451fd6038c019973f1e6e04a483e426b8bb217b41f080ab08fa09a4019929d2971080e15d81e309d606a416b820304d605fc1d4855b045e0bfe01d845919ce))))) (q (q (q (ReplayFast.packedGroup 6 0x5d602680890b8a33440ba40a381460c142d340a3a972209c3d888251102165402685c50c2e549c2ff81e70a92145405141e78c2e1654221845b009a17b4505857b294e0b645d5826f0ca60f8c2ec41838886116c0208509030605d418185a682eb52e44128881103e447c2ca8443057617b42e2975f0c2e549c0ba829d0bfe138c2ec827108264ed45b48bab0ca61cd438e91190645060ea5c88270f3201340f381830c2e47fc2d341e7a3fe10120c1c5950886116c02085ed1416154c21d857b294e18845ce81e7099244349684149a972207c8f381490b3905d62e2861704de475a0a4d75f05220c2408485d880d3001c0ee8149255a114c0348b91067d052603482fd008208740c1846508c630b47198e31185e17141b28459232605d40a4817f02f630120bac4a109d61d446eb924f02ea1f0a0c1c0690305087603482fd030611942318e1b1c6638c4712861d0b8a128427085270839060e17e8465030601340448301196e387a0c1d4ef1c4101a603480d584ea193c54f406985fa060c06a828d08ca118c1478271011217b42e2821d1c62149c07c84a11bae0524034834d07723d941ca40698abe1944034428d81aa1194231828d051f392c71980ed06950a3603080890b8a08747188e252352138425080ed001108762e280891462384a06ac4eb01aa1194231821d008217b4231845d082609c40c184592ae61dac12490a5001e0c24a47966f0b16431c28381032a4a481430683dd07a61c2c1df80f30a890356275846508c6035410ecd111a26087468540d5808217b4231845d03061164ab9876b214a59bc86385070206549488783d30e221cacbab848b0a890026373814309e6211442488010f6e005406040078012001c146806b1ea221b47a940c788b2193c2478c7d0ac901ae0038de4802752e480e40078012031c035828d000e004c06a976901963552069c0cb01a5035623184592ae61dac59082a72a4a53ac14780d504be21b42f694a7088a1ac41a785dd12690a3ebb494ef1f5d004e00480c700d60a340038fd50626094c14784530662004c6b443318606355a147c33106921384293828f1fa2149c25894b909c2207c41191e710ae130c28c8fcf0e2e1c647ee855f0c961c04b28428f9aae3e6414783df297217ec60f43499b0240745e38f9e8663504419884e106920ebc25b901e875f02245078cd1104e17143cc87e51b050d267d095271f310cc61818d8086273f5423184592ae61dac01d8b21043e1a5c15386b51fba14f418987191fa213841ef4313ac864072186cf9f25a63e62153c64b2ccd005e815846308b255cc3b5803b043e0a9c80d4007861a0bf41898253000e258c12980072f66387c2708527002e157c7ee833108c6386a00bcac308a62f1c70d40079a22341c2708527053608cc31180071a26005c2af8d170e320f7c2318d0a802f34442f68ad11546192ca868d170e322b4a003c6230466022413085812eea001c00b43138bda118c22c95730ed6529ca92830f053617b423184592ae6529c3b5952505fa2c84189855f2a8e122c1d74313891e192cb8d82b3127d0c3e70d8af525a10c366fd8e030692340c92087ab104254d46ff845304a6532216acdff0bda529cb93428d88ca031a065c02b0cd101ae03580c70012032a134cd931b2e0b546c8424585ea06760ce82228153022405480b91b26364429286b10c3e171436e84e10e3222e440388ad0eb9088e3be83e50efd02e66d784e1017108762709526833f3ccc83e84e52a4d032e15d81e3081a032c10e83030c9e11942318223033e35b40a08033297216541e7881f104a36bc8f3878704d1067e3278465044600cc2f6855f083e08ec17a81890522096c0cf8d6c84470c3ca5c881f104e479c3d8922904b6088c01596cd215d088e2308d60843b118c10e8465051a0f1c11182450c321ac436e89b12a1e26ca146c5ed0abe107c11d82f505ee0a4412d828d0066067c92885c50b02185c9b78a4b1b21067ea5c819f103e05848f3965a851b0914baf830e848b0c0c6b1421d8c2a194410e824506260c0c1868d92843b087418785ed0b2a0a344bf421d891a08721e3c24506062fcc6c943138606365a186c5c504da3192122d4b90b2a207c412882723ce1e1c3cc87e5048a0c346d9421d8bda08742ca830f8606356a10ec2230d6214f410e9407133508765eb859f0b4a19e4bb3833d276e087426842238606359a065c2bb03c61034590846308ca1164ab9876b0076193cb3794eb091e087c24d850702065494292922d08120ca487685ed0e561354065830f04463fda187c089009a12c46688b970be22e6a065c5ed0e56172c1e390552972165440f8baf167e2da40a080cb22fa0c4c187881909e913561e38fb51f9611860a083ce881b1034231846109aa2f1c7f744d5881a35c224ecda3294a36a2230cd5f060a3eb2206c5ed1642118c23284590ed600ec327966f29d6117428381032a4a48b43958409081a1114111c2232ead1116969904e881b0f1c83a43dfa97212c478943af87a60d3e30f976485af185c35882d685ab0b544de42d790c626f2035c0c705fa0d3c1ef82d708c611941d78527081a1284a1384451a1638dc017823901da1ac403584df10861e52222d4b90962208c41388430f32135c35892ed1a2d10362af841f18fa128429384e1284e) (ReplayFast.packedGroup 6 0x21bc43a881d2176461427294b91a6905fe0bf819b02b6052428481b90bb2054c04e825b05a249043d487af223e1fc4440859d0536171430e86030baa538c16993cd2232542a0dcd5290142066c0ad808d035205242d3965910de427423590b5088d06d612a850a82ff11940bf41b3978e407a0d2c5c50dce17544378873103a1edca5c82551e09067e0bd9518833b3fcc5e38f9281df0114050819b011a06a40778581115e08e416b8ff681df1714bcb80a1033602340d480891f123e2c0778ee282ff056cbe0815b02fe286c23f417f8bb205fc022815b033a168cbcb83690a0506760ad80a1033602340d490cb2f2e096c0c4c6e70b8a185c2ea88730f6e062413d84e50a15062612a84e882ff052423282d082b7066c050801682931194096c19b0142005c050819b011a06a401493ed006e525c2ec85ed07c2432c12d859d0b8a185c373815b0ba9044e017824a80df0ec403740e180c20a9206bc02d271d02ce29f80b2819700e41a240238576008a05fc5090c4902de320805080d31a74108405f8366324a00dd4ef1a15005e00380690036017c2328463002e2e4405f94ef01ae032c1ce80b681af118c5c88589053653bc31180cb1b220fec6c38bbb079a34d41f9814b2592365a00bc5ed08c60acc00b80b9017f35a41828fd0802f118c22c876b09360c6c00b892f02823f449658fd68173118ca7780cb0171005eab9857b002e247ca77904a817300c409640b7846a363a054c2352035017e00d8069000e0aec0f180d50bda017c2328091017205fc02084eb08c6117405491d9087615ec24d81032a4a1cac05b81488173551c86391ac8153017c23285ed08c605fc04880b9017e10cc06b848d060602a206bc53d1316267c26284d313225cdc46940bf80be11942f6846302fe024405c804109d611748d681030a0e549439580d7017e044ca1e848d2eae104c20484190372070487d81a506864f4c01280e0822714f42f680751336268c2fe894a81af17b427581030e5602e413880d70e221234bab81b9037e43ec172844d02261cea05cc3030171035e275825b04e21c4406b853d2f7d035e40980b88123118c2af841f0ca2035c8d6809115821a3412240d78b16035a0bfc04109d617b4231845d08b255cc3b5824917223ea400f90a52cde020c2c590c70936040c283910f01c61cac385922d02fe081ca47830b24f2122cab7854511da0624848924e8313067c82a417f8492096c138817f0307122cb7b417facde123c2a286151fd600c452592cd20f902a605c829f01510526a9f826881af157c0bf40b792fe260c4bc8987099a17f460d405f8292119402f8463031216242c585ed08c601042ad80d7016e05fc572820f0a0215c40ab84d1030644e49aa417f883e19440ce96a103fe0bd205bc0d70ab617b42318589008210cca92966f2a8e02dc9db818300ea1064123915f05da096c10540d78ab616242f68463004a07dc0fc81d300ea457c17680d72d42434428081bb09a212e433a860a81af17b4a5384332a4a59bcaa380b7037606d408a837680eb5b5c10a405f8bda118c0a48075031246b423180410ab6486c2528243034a05fc0de824704820b940c181cb039a036c06b805e837b083418e90fb070d05fe17382e9041a49e4b31821c812301042af841f0ca205fc3be877f012209d413881bc812359dc111877d0efe0bd436682590d4501d62318149012201d413a864f0bc901d68d6954703a617b423195250312156c90d84a504860a340fa8209048e0854179961503ce03b403a83b502c2145c8074209841243ec17b41f58bda2ae40fa85b4851b12248ec42438826566c89b96ef22cd087693c831d21f6163a107c25b04e2082e40981e79af235d46218d6a812346b40a485ed0abe19440c4841f2cee2ae40e9921b0d461bcc3bf8ac1142e024417a41a584164a3c10741899ae20c147f740b78bda29cc2ad81030e5602dc24e4183819e03fa0bfc55f083e194411196a08293092422c808301c60104852805700861dac24d85ed08c655cc2c5857b2326119400f8fa9172207640a4827108260c24ac7820705220ae430a830b07ba55bc05580c30f7644fc0ba85c50ba21b54578975f1fdd052602081d9063a081c12d814902eb3fcc157838a829359bc042c08518863f941578fde810b0b647fb401b80d2006c042409784ce1672042c09704d5006e00d82bb03c601a400385ed029205d40d2928b09360b4404281830bb205fc15641838056011407691ff027e060c9d0879102c21ed41568d890181021615685110109060e015804501da47fc3c887b50806142a0bad28b093609d42c4804118d2092495b824303121054957800f2cc2103c2cc956f085e00c40a09695090a14f43db93a48293006c15d81e300d2001c0a481a50b3a05240ba82ad03061764168817f81da00c40ab851108f6425c9d0850b02c205fc0bd96ed0f05060e1378813188604fc13780310b8a100429d86170aba4b5c8aa8907095505d6235847c829331a423e40a3806203b45e1847a8037110c15d81e300d2001c2f680a30b1209d4956928b08b6126c12492b704864c1c8af801b05720c2c88b833b01c61664a5c881f0f6a0ab40a080c2814701a400381490886116c02080892972208c41388570f62060c05181750b4e161444a84b11462138429385fb0a31)) (q (ReplayFast.packedGroup 6 0x20948f38787030a09e457f8c7d044e11e20c7c3a9007200c4096847d007252e440f91e7030a09e43849587086617a20c2c5d90c0a50fa096c47d001e4a142854129825a118c0968039002e17b40a381291aa9051e01d95730ed61164232821f249654942ba814729e605fc126864482ff1164489942106cd051e22c803b010610fc539848b11e104b601c800f0266080c1d4408588b217b41b383330b2a3b84473400f82b6003c00b8463060a3d32020cb911a85003e0ad8039011a028400380d502b6005c6a18039011a02840038041002e17b412484572ae61164041801f214a15ecaf980430c8a0d6c0078b6f04b65b5c17a865108ca005c0428f54807300e4946812c814b2f1c2424039825a00e40a380f1002e028417e853f03ba193c05292ad0982114c05082fd09d6018407d818f034a1c0430f81b6814b37e400b8039025a077405082fd028e04dc03080fb0c9e13ac07888bd02be09e405286d50bcd029629f80f1008a128409b884709ea0fa44228849213a448c05296cb03d5051e096928d02fd04b60c28039028e04b450d8463033904b601c81c103ea03c400b806101f614fc4698b0d023a4c9c86582771436074c7c4812d0c3219da0fac039143602840f284631f1e22bc7f741c18072286c00b8463038222bc7a641c1802e3cea0a3c59d0072056c0c281470381079e2ec81d38a7e1bbc0a6414783a6453c2ec80f1028d074e078853f0fa2142a0e0c0a103ca0ab20dcd2c306421a6ca3041858072005c0c281b91be506f691991d88373172423193391c65061601c81850372028417e853f01e2018400b80fb0c2e06920dcc03901420bf40c280170a7e03c4275806101f6234c2b1933908d610da0c2c1850c2e00e400b85b90082028417e84eb00c217b407d8463094203b46f5845d297216544118a2510861944b788df6836f01142fa8e36830b005c01c806101f6028417e80070a7e03c40c281a5036e114c46641b78c2e0eb20d2c8d7119a1234469418f82be2d7c45e418580c203ec1c885c90b02128446a88cf086623320bfc0171bc9056e00b82aa825b15547f54125802e350a077c12502ca1f0c27740738b2a297a01cc07301de04b450d8d05002e17b42758457049200e450d957308b2162c10f8083003e285c322800f02be2d7c516412d825a01ca0a3c137094214fc2e286e7029a061430b8847109a0e3c43b412d94360772077c0a114360bf2039c07301de04b4682928d219609dc00b8463028e355429f815b103e52e46c981051b0d056e3da81811ad5051e6a882291a9104b615d81e309d6005c2f695730ed6116403583e10d2e5d9c081858d066a119406382d52586005c275815f0142001c09b8e0d147a0c447f280f382de06da077c07305a203bc9f681dc81df005c0ee92990bb20aac1d4853f020a1672039c0a105fa07941568d7100d74fb403e401783360284039801680af49d492740178336028402b806b21ae005a035c5ed01e60284096819b00d60acc0ad806101de051c01f846304a645a40bf8fd701f203b477282df1e0905fe14d873282b7015c0bf90d702b505fe0bf818f014204b40cd806b01de00fc23191691a5e49746b6418f814204b40cd806b00ae01742f6846324f6463407784eb028e55cc3b584590bba17840818c5d054e49c439581bf2eae3c0492e8ff682ff051c6b980a100ae066c035812d028e03bc27585ed24f64634ab9876b08b217742f0810318ba0a9c93881bf0e565d5c807412d825a03cca94847e825b09ac079c19b014203cc50d801681e7015c0cd80a1251a01aa077c0a1033606a4039c08d002d015e07780a10336056c04681a9025a015c0a3803f22d201cc231817f031e54a4079901e831f54a4818407382b604b450d80ef2f823f9c01f91690142066c04681a900ae051c2f6846300e605fc0228ff320260f0c7e383691e5d05fe6c98d3b24ba36aa077c12d02b6432c12d8b0d023a00fc8b497c10142066c04681a900ae051c23180ef02fe1c347e78617034905fe69c81b92a4e35ea077c5ed025a056c050819b011a06a42318b0d023a00fc8b497c100ae051c50d817f00e603ba03ac87521760532039c55f083e194411d82f500ea0cdc11093b700e505fe69c95271ad905d62f6871e81e74974785405781e6056c096846324f647f40a39573031e116459081ff00ae07640ba8082829312840de40f38142066c0ad808d035204b493d918d006e29248fe84630292171412d811d025a051c2f695730ed61164590857b0b1607fc24d8103232603cc35d87130106123c0dd86150caa174c3bc886f10ea1c5c40e88312176180c92780128293286c03e412d829204b4050819b02b602340d4814702fe0704a4985d92a5217b40c4829b0a76169c2e2965910de195c4189209004507062f68147031202840cd815b011a06a41688045038217640a9809d04b6243c11883a8838349043d4911f008a59642d1825d0529062630a9105004505fe23f8149825a0b440ad80a1033602340d481471436432cbcb97c104b617640c4858501f2140a0a3c465028e54a40a482d0828f05240ad817f03820114050819b011a06a40e981e7028e4b7c23f41e7a51a120a0e9c1c104aa1c543ca91ff03834a341fe40d78286035a0bfc46502fd06f6b2c86e715b106e614d81b92ebe361a0dcd6590dce) (q (ReplayFast.packedGroup 6 0xe45c8805e801f005c00780210026028400d81a9011a013c02095730af6118c00c891f29de3da200dc01b0072017c275801700fa49ec23185ed001e028415980132ae61dac22c85dd294e161c25484650926031414d8f4d0c4616a203ec4eb0142005c00d80390046017e009815a8073004c01081248037004c00b80a1000e006c01c82aa8037004c01080170556006400d8de4809f3514680835d1aa101062dc851d06ba15f201cc0130042005c020401b9a863d54bea891e8033005c009800f1e91004e00785ed0142004c046803f003200e400d846324f655cc3b5845917220a0c10f8587025e0dac15984a908ca124c497800f1f9e0c347e8859506222cfa00dc0130042003c050804f00aa006c231819c809f005c07d853f009e03ac31181a480b3128409b80eb25fa0004069404f8042003c23180eb1af60d2c2328d80807300640098017014200e400c804f0026028402c805508c606ca02cc019009e008423180e50a7e03ac00b80fb01520062027c013002e02840e0803980aa008e3b595730d2e11648c6927b007e01f408184a904fa07e40ff849502ba020c23286450652065c1ba811a803701546bf40198026023400780170bda028400c80390536021401190d700b2074c075853f060e0a6ca778439090a188c3ac81230bb1006600c8013014200e4235801b00aa074a00dc53f0942006ca7785a10b8a013c07785d90aee121200dc00f29de05fa00cc013011a006405c801b0046435c009800f014201640e984a129de017a05cc013011a008400783fd0a46008c9a884248047028406a850e8033003c00b85ed0142006414d81890cae008c39a854b0ad21d1a02fc42f08720334224401b8026008400b80a101f603ac29d8b0d0a6605bc469805f117d006600780170bda15e429186570096185c39a856902e9004e06484650172032400780a100260bf4231801900361dac5c8849b0cc253bc71880cd826e00d4069401b8042006a00cc0a105fa003c70d80f31c3d004e06480b9019a1dac5c884630936004ca77829b006204cc0698faf0c4608cc12f929e802703242f680cd08c61daca92849b001e02e4ab994a717221164009830d006203ac09980191f9e034c80e902b250a01cc0a88f0881a703acab240cd801e032405c846302ce063c299816f211a04ec3d487ad0366479c8bf86af25b2034c2c483fb0199059e010800f1b024d446bd40b982ce032405c95730af605ac0508463030a0bf448f94ef20a205bc84681330c69061605c80c908c655cc2bd816b05360614318908d0f5a45fc09b865c830b04ec48f94ef20a102e605c816788ca032205cc00f014205ac064816701720bf20b3c01701f6008404481671a2634442e280eb026e1284458933682cf0084050813b02ce36aa0b5c0c908ca02840c282fd0192003c2f681c12ae61164231857b02d6529c01880eb02663f44026909f25fe3c24818887f00e6054487441c1801e00846b4418581921194009c0c90042003c2f681852ae61dac22c8463294e126ca92830f26664c7400941859a0e21b46c0416ba03603ac099804d25fe40aa064c00f002e17b40508039053605ac0e083e1030a0bf40e9803101d604cc15988c511c618b40a880c90f52479c04a86f105f5074ea77842e830b05ac00780a1002e17b401c829b03820f8401d84eb0a7e061422e8589056624fc2b581d30e0209fc2f5876d05e1074e275813702be238a0e0c0a10bda021607d80eb010906deaf982b70672446a0b5c00f007217b4050829b02d506ce010819da9de363a0c7c02129de364209dc13b0a7e05bc8469333031e1eb48bf9312831f05bc3f6908c830b003ca7782372ed210da0bfc63d046d05ae32b86230735032685a8671269d031e0b280c8804354a400b800f00423d22054c61d03490086a94802102fe435c0638061001e094c078801701f6118cb9182a88043031c0bf80212a5202840b58061001e061423180a8830b03c4030800f002e14fc07d8463034a185c182901e8043031c010812f0c5203c4030800f002e3f5429f80fb08c6069430b81b3055105fe3148021001e3822097c0a101ab13ac0f240c7aa5200e6007847e804300e4010802b01e24bac9e8878f18360a6c40e8465001e118c0094021808a003c00b8021298e1472010c00f014203c401040858566231201cc02b001e005c3348f48806704cc8a5816f086a1e82007c033018e035404280391aea031c01c8085001e005c30b80fb01d6069429984651ae504a629f80fb01d60692063c0c7007304a401c412d84563f92019c039006604a60c5800e810b01840428032818f00cc1688085810a17b4053c457049255cc22c858b0106285c0bf40858492005c2f680a708fa00e4007931d297100ce0968463025a04a401c800f002e021406381331aaa00cc04782171ad9031e046845908ca031c1629568810b04b40948085025e35546b68039001e52e49a8881f1ae6479c2a78a932e1235aa097c129025a02140078d6d250a34ba042c039002e02842f6812f010904b6094812d0bda0f84168412d801e005c09680fb01d65c2a096c039006204b423e8039001e52e440f91e7275e0ab2096c03b007200c415d81e3001e02842f683a9031e10ec8a284a5294e04b40c28415267603ac00c84770dea176428f9656830b00e42ca94b9103e) (ReplayFast.packedGroup 6 0x4ab409984891f0222f2062c0071b2a414c8d493d080b3009c0198463009f001c2e6852f2a5a14da024c59300d100ce019803988ca009c0074033804e001c01980490ed6126c01c900c8093001c29b935107c2112a019c027000e173472684630189009e1008004804755cc3b585870951006e06994c2800b00cc002804f0092008c06e83f1000e009c00d8058804f001c6d3812f20e5008e02480d50046009a02cc05920f500ce019804f028d012606a8465009104ee0038d768093013c024800701e602840c8813b0c25012606a84650091051e0038fe8809304ec013803301aa001415d80a101d603ec0a383f1026a053c4e084270f7e156422080491392271ca8a84c9139d051e003813b009e03ac0198d8b03de3f9209dc0d508ca001402780d50066009c9a6918d023a118c09d83f10576001c050819101e623f445485ce8277001c78a9039016220b42328fe4825f03c4299816f2aa24be40d6402781aa11940278007004e0496299900c804f00cc00281250a6a03ac0134125806603540278005000e38ac726813517ee118c71a40278266009c049816f0f423f948bf961682470aec48085590d86128a08bc007200d00ce01980dd88ca0352019c033009e001c8038059201900ce06a846501ba00cc0ac918d01f6001c02780eb01cb02840c880f3117d037606a846501aa18ec0198159000a0aec05080dd0e0e0f64aea8115074a0074a1c40dd800a001c027803301aa05648c680eb0c7640541fc80fb007e2b9431d800714021ac480a403381ca03741f480d5009e001c07581171e6a30dc0194117800e013c07280ef01d603741f48005024a22643d0917f034e059409d40e581ba035402780050576001c0a8863b0e0e07ccb7d846501d61c1c0a884eb06fa0284b0a83d9022e04541b683a5074e0e8c21483590fce2a1c4f689d113de27c4340816d279d037606a804f000a001c0728e510062037479a909f08c6415a06ece51026618ec06e83f921010396072812309d60354232812e8277001c77f412f800e013c07780eb000a0fac1fc80a1032203cc1be82bb014222fc46f81b711ee0afc47a83b307560edc47c88fb10162412091c0e501aa013c002800701d611940914125800e03bc0758ddf02ca069c3e5909d07d9048e07780f3034e1f343e591e71132377c4458e4c81e705940b78f3081df04cc08f8dde81cb03540278005000e028407580e507f218ec729813302a20aec45e95e1036e03f4471835f10d10396027800501d6037409982bb0142232c0db83db127503760a888e4803704f429f80eb0942006a06ac04f001d034e3c987ce819f45f4373938b15b5033611984388193232c4b584c712d1031e1d2844c80bf099c0ee405b8ac6234c299853f0a91013e233847108da11ec9a8847c80370fc4b0e4005809e001400d805b000e15cc02f8007010a36140168573248a118c8104085800e15cc8c6934d023a3c34231902108ca05a4819405b88ce001423f401b800a006c042837a800b016c002800708ca1142002c0c700b6013c00380a10192286c9f580fb264a06440038005161a047406693272e06059479840cd800e36b46b28d8b02de0892064ca1b05861142063c05b003601c400384650b9903169a88e3480e3001c726816f014203ac03881ef1a2901c672685cd0ed6116423195251c6a12c406e887b1505016e02780c508ce03349f5803701364d348c68a1b0142318408584710322031c07580c92be6034c06a94612b22016c91a8071019d035632395f309f213f4a79840b0efe1dd458a841b0c22191491a85b481a7031c05081910ad22b9423c854b0d622a32064d3eb0bb2034c4e980e528c2198c02d83790972275406a80c906fe1d9c4eb40e58c8e13e427e840b21be0352067c0cf248d03564e989e307122752066c467019a0312069c56913be14cc2a58542819b199c02740c993c2276c26289dc818b006c053c46703b9013e003804f014e15b4233902e814f013c053847e8047028401140a7809e001c232846700b240ca042c00708ce388a027c01b009e0214156800700d6119c7234085809e006c00380850b3a01ac2338e50810b013c00d8085014e4a642ec8a1b017314fc08283a8814f006c0278085014d02ce441933d016502a697d9352814f006c0ee4085810a01ae50d806a810b001c23383e11c6a5eac2328e4c809f013c802804f003602142e485a701e214fc3e8850310b6176409e84a129561e443ca917d0f6a45fc27a8181018647c436d86e10dd5021602783c901f614fc466848711a5013e027801b08ce119400380851c8e369c839803f0b7a4c9a042c0070a7e01f450d803f0132026c08e8277010a4c9c6b281051b15021629f8fc9020a3f9203ec0071c9a428c68a404f8036013c16882ad0a7e03c407d88d3119a04dc25094ab0ad6233c3c88647086645f446b843111a9013e003852f0b9a14ac29f80f1000e013c3e884f0809f216c0f34039806204cc069403388ca41ea00dc01b08ce00e400d8007009e00cc053805f88ca40ca027c01b000e00cc2318465028e40ca020c4eb164100e601c8007031635da01cc4670035009e87c80928043001c1818dac803704cc8a587a122fe1974007847108f500660758b50802f4c0c013401389e2427c225400f88a2001e00780130142006c0d4808d000e)))) (q (q (ReplayFast.packedGroup 6 0xfc86b97c122d200b402b823d281e1e447ca82a11fd1015e7d18fcf06d23c32027c005009a436403e4023800e00cc6bb804f09d6001c0028033001e004c231957308b21dac23282a72a4a551c081872b00465f04586805d2196317493581bf0bba5d5c83f905b24ba3ce2011ce3500463932027c00f08ca001c00280330026003c231804f1b4e391c586805d023a015a027c55b21b2345422c876b054e551c051402389625604729401f8d62008a009c00f08ca004c027801f000a118c01f8099023a45a4044401f809e00cc003852b0a6e007c009800501f25e5c278408faeaa112a027c04f0025007e009803f000a026408e9169000e00cc00f916f0113015c0198007201a00cc00383cf1fe9015e019800720e641346058f2c803f076c231852e8027003c2328033000e004c00f8db120f60084baa90568043118c0074013809a003c00f802108ca027c23180070066004c0f890208043003c232804d001e007c0028033000e00c402b80450042118c1eb91ff0f221e3c8f3909d011e04744518161011241ccbaa904c8113156c0cf4021806621b40104057800a00cc0038dad08c6365450784b11472207c4118d3d23ce210c0848d8b00ae11846d340578ab6459c31d80e309ba36d200fc0a7001e1dac24d84650066001c00f8e5120ee41ec018814100ad007e007876b014e007c24d84650066118c0038089009a02a4216807d201a0504525933704ce57e2054c033000e3fd200fc0a7001e001401980070576078c22c966f08c611943b595730d2e00ec2838103164248b4385872b0492032c20494a70152092400f966f0196464c18e820704b602cc0c1854520f2292c83f40b3acde060c05140a9881259bcb2f848b0a8a4052053c00f063e0012051ce4d004e394a007c033001d027e019813a809b00cc026407d822e00ce1008467006501961888b4c806716742338032807300b401c403388e200ca01cc4a101a100ce23d80a3013e01f401c804508fe00cc2ec806100c600b407680650f2245f43eb809d01b20e8204ec4a109d900ce03e80330072027c051847f014e00140a9809d04b60114030800700c60c943f48443089e12041d48293052e47fc01680ed0b021e5ca18811321521e1c0bb86b3039e16fc40288610b35028e04f807d0072011401994c50bb2028c2a485230942029c4ae82f8814f1854319804a814700cc01c807d298a176404f847f047a0ab40a193e31096468a04fc04f00650216baa843880fb00cc00290cb04e6436401c806108da0c92038c6df0dce153201cc03905a1013e86c8004807300cc00291fd00ba11b4586811d007211ec1e7847c807315242178c0b09b100ce2388467007200cc2c2846d2eaa168201cc467006600142c285a70b9211b42d08a0f1046210c02780391472140a01cc02908da168401d8585029605ec25f8039096215fc57280ba809f00cc23685a10b0a17242308556809300a41fe4033814e00cc024804f002600cc024800508ce0166014853a809300cc053805908ce0014014804880b311b40198467000a00a4212975507f9013e23385228093004c168403388ce11ec019886d014d00ce23382ad014e00cc23680a308f900ce02782d1000a11b415d81e300b211ec03885d900920464019853107de01f425d40498bbe28e420a4033800a0aec0f180710bb2046404284b1102213a413680330091021621c848500fb09b496b407184de042496b879b2cda121202cc47b000a11b40a5817b097e00ec5728059082a16ac2588a0f0d62208c533884300e1016602c803108fa283c40f882323ce210c300809508f201c6258818680b3001415d81e302321764084879b103a283c23e404f85a20014323846d03f6176413781090f36207401c847b00934b5c507848480731574323841f2cee0aec0f1814b03925c5cb39921301ee037a019c43d103d009e29891f88047283c99e90e2802700ac44d823d0b81001600380051eae119c15580058046009c002803908ca008c0138049000b00cc0098023000a013c994815c809f00cc00293ed00260474013802302b202140278465000a008c0138013023a00cc0ac804f000e02840c880f3024a048a027c00709e21764075816501620fc40d387cd0f6a5cf4211838c8067009c01180330072119401180270066012600380eb01f6039201cc00709e24cbc2974013961a008c013800701de03d400980270046001c22c846501de009c0118007014206440798a288027009c01180070b9a03bc075803100260f8497a4023800a00e401f8c95004e001c027802301d635dc08b800729563fa429f84a1026e1e443ca917d0f6a45fc27a80c3072647c2011c04f000a00e401f8c95004e02849f6850f00922e44ab9876b08b249ec01185870bba17840818c5d092a11942b282b300b201c40fe808304a228541b08329247d01c6af990ad1152027a02cc007205e40ccbd590208093001c65d852b0bb215cc22580eb026e128429f83f1016602a40d78847096a12bc0b687cb0f9e1b6c84e881d107e42849fa84df05260122027d325007101360038e16807300e40138033009e01c40758059000e04cc062804d25fe00848394071800e01f4723404f804e00cc038800501f603ac02c80c5009a013c06980d52e12121c46640d5800e04cc97f8dad025a3f22069c5892516) (q (ReplayFast.packedGroup 6 0x682066c5dd0ee60e02064c0a900ee11cc072407b8152014c01d94472d8613fc28086f30dfa043488185110cfd01e60548473018a54c425f80cf01de1764a9880a900ee1094014875707e200ec21d94472516161c0668a6100f6462403c8a17085501ee054807700a601ec10d92cf0191033ea9884bf08f2031401d843b288e15ec05480770052033c07a80f30bb212fc054807700520fc429188550962120c9a6837b0c0a03ac07b89c709f628741cb839313d227d4102810a81ef01e4b0495f3132e245487885b3132503d62ec80a900ee03d41f8865b0a4503d6a23857b015201dc01480f382f2150407280512516171c1e080df8c46139a067c03b2a62511c05480770052014c06f80ef00a24a2c37f94a7019e03cc8c49121084103ce2ec80f509622ddc5ba80f321ce16c455d40f396f61ddc9418b5701e60e2418c8b3281eb148c29b86230b2a2e1a067c7730eda033a079cb7913fa134c5b840ef815201dc072c47502e5037e05480770052014c06f80cf21ce1a2c1e240dfa3125c8421040d988e602a2062c0a900ee00a406280d908f21c0cab896070325036605480770e6a037435880d881bb125c02880d681b300ec39a8ae5015201dc39a83d11361031605484730189035e31c862b0af1034e06980ab0b7103562b7817281a7047c05585ae81a302a403b837b090605e409080ca818b02a403b80292a6212fc01d843b288e014c53080c500f657cc6ea40cf92d225cc262896a819702a403b84830a4605e40b48424818b439c03c80c51312265c26988d0818b03144c784cd119d031626384c511b102ee29f80eb006a02ce25081d08153001422f40a780ee11fa052cc470895028e2a08c470a6d0286234809f800a3a3a04ec0050bda006c2348099800a3a5a049c1cd093e072a048c0550351022631395d680bb171402e407d814a13a203ac26308fd017630c920880b700a4297404f8bb2167413781dc8037117c004c2ad0012006c946846f009e58ec0198a1b10b6176405c80578bde27cc2d0404f8012006c0278009003611bc946807700665f042ec86090b3a1b9c28584e5094202c427988490f6e035c168404f833612f200dc01b001101362dc82190b9101262e689f3086d00ce67085c68043150429b972b0891006e03b846f08e607740a082d108f653c423e400980120ab2007c26328e5002623f8009001e006c019923700420772022c47308f500ce007803300360aac29f8045231a432c23983b70cae06242b183bb00950116155850b0a7e1394a0181dc8067003c010882b03b90086239886d08f5006e15580fb01d611cc02d400f8bb2003c019801b0ae60dec28e85790a7e1b9c2e2814d109a44fc010927b04b6008e30b85d4804300cc00d85790bb2147429f814d10921edc25088450ae617141fe80d7002a0044a918022803700cc00785d9004214fc1f88045003600dc8c690cb0cae01bc23981890ac62dfa00dc5d901d6012400d85a680930fc409e853f04ca033c8f740458b92173403a9658804315f40108875094242ec27684730a8100ce23f800f0bb20aac29f83f1008a00cc93d803708e6463486b806f0ac611bc0dc845d166a2df4188838d0b2a10e2019c5d907e204f429f85cd02be128407580492ece143c2cf84370c4616540194049938a22a45284045855611bc07d80eb26ee018c998403394ea29540d18a688043171cb2c857c801f02340af800f0a3a00c429f914b10da500c3cf852309ca1edc0c68482801f176413185f301261e848bf82ab0a7e585a004c2ad0012003cbe081dc803f5d542a3400f80520b4423780208013003c15684510bb2007c014803306f601242bc963b01da128401685c50906022c2728008806717642ce86e72cb221d485d80330b8658ec2508143054500ce2ec965910ea42ec43987b7036a58ec04e84730a8d007e014801f0a5e4a9c237844a803f007c2bc90e91496008e2398522803f17640a280290a6a007c2d385c50dce1874679401fa2da1e8c89f9659254e11bc2d0400f801e435c0ee90d70bb200a400f856d080a098c30d80ed285a1e7c89187b702c5007e2ec8029003e0b42010d2a708f9007e23f814504c602f2007c00f075211bc2ec8029003e15842b68405085e58ec1188047045a136200fc46f00520b442ec801f2c7611f423f850b008e03b4118850c803f0dec21b823101da12848ef91b30329004e118802f22461f64177400f805211bc1d4847f05a24a8c23e40078c3a59641f895d8800b001c01980050042003c054975508ca4032002c01f0066001c6bb800f08b2001400982a708ca00cc003802329da41fa011c0070066008c007801317220014231846508b20a9c3b5952529d6029c022846120423ecc3ea9052803f007c0078013000a118c23280230066001c0268dad1b2a12c44418a39103e34f48be804f0222369a027cd650c9e156c117814b2b1a362c96482b50426543c09f83111b6a0f54522404d800a003c22c803b0576078c009864f2a561dac283922d08121194019966f02061cac247852529d6118c0038ff508b2193c02784b10099013e3b5952508b20a641438658809b2ed483f4045a0e64134ac19078803f003c009800508c60aec0f184650066001c0508b91251602446d68d950936007c6da4023809e008c022801300660014003804d251a) (ReplayFast.packedGroup 6 0x8c00381d900220984000803d005e08c400990a710e6448c3ec81ed001a2ada009c57b219d004600380150022056c45780408023008c0cd801309d6010c0a38023002a004c003805501ce0044232810a802351d4422884900221edcb9e4055833613ac2328043021204140af403d802a03ba003c02300260054003803d0c3a008c0cd8013002a04a201ec4eb0336010c01e93390081010e42d84bc800f008c00985c5000e010c09b90cb04b61194067861722b5010e50d809e8083118c07b403d82b6286c0974007802a03bc0118013028e08f40034023804600fc8b481128047004c01e815309d6010401197c1028d010625e81248047004c37385c52196096c011801302621b9c01f84e5011621bc43a9783217613cc24d946d022100f60a9803d002613940458015025a32d423180f4807b00540778013025613940458cb52f8205242318116802b023493d803d04e600540d480a924f609cc2e58040807b02a405080a908ca02a422c90cf0af649ec12d8013214e21d485d95910936463408e924f0215004e04680130351005600985c50152116401e9591219e15ec24d8465002900f605484eb00d6116493d825b027a14fc8e18fcf246e02ec0a64015a31a047493d825b214e21d485d92770215004e02a809c8003000422984590286036c130858100265002003c265000d0006000921d104e1e6400a857b007a02a4ab991df01dd00f611e90cf0152116407740158b2a171430e8001240e48744128787103e447c2df82bd214d00062ca861d0086011c00a813b0002003411985810fbe0e0a00ac03d015203bc93d957308b207fc03f4011802a0044b104045802e1ecc23983f6802f02a423a80450266029c022809b0102005c1688079093602a40758031012e1e7c3d087b722fe030405781151bc60584a5d847a812f00c404b8094814f01140998451015203ac00b819b014e1aa41a0832f018603f42ca89ca814f0b4405480eb00321764040801b2e121c2403c84a50076005cad4804500a6066c239846f0ad2029c219858926760d4c1b786d30eca0ef2053c03105a200642ec870900f200ec24d80a900a617a412d847d012a16543cf88eb0f6e4c0c544409b814e0b42040c2d10336011404680d301d6026c16880c5228a02a403b8045002e03ac0cd808d01a6014c956846f0102529c51689c32be642b2062c2d10152011400b803b03360234069805308aa071c475847d0152165427881690189005e1688079002e10cc02282d1023a00642ec801b02a201e427e849b01d600c406480cb25e21c543d0809504b617a2065c1510a150326075809b806201e424d80a900ee00d404a879f0f6e4bc4285401785a245141688079008a047400c85d90036054427c809b01520234029819b00764ab42c1846f010211cc068952514e657cc0188079093602a402982fb01d602543cf81d70f6e005a04dd1450af602a403b803508fe167422885c5263d011616880190bb2032400d912b03b900d604b847e80330b4400c80350752029c04d80a9008a0772062c4730a6d011609c80c50089030e2378414813702a403c934d231a435c09a84f909fa1b3c23a8473019602a403b865708e6012c0c4854b077501d623a801a80df01d40ee4019803200d6064801a8033066c16880a900f201dc00c934d231a00dc27e809b00de0df40ec8079182a02a40d0837329fa298200cc0a900ee00d41be81d9050a0df40ec8018806b0df49f8825d06f5002e1888135006a097411880e70016030c0f48715001a54f2005c0e70fb61f7438a87972e7a002c0f541058a5a0412002c0052cfd0596002965c82c700141e5415f800a54020aec0051d71056e0028d1e82b3001475d4153800a395a0a7c0051cc905360028e58828f00147484145800a314a0a1c0051a4505060028c54827b001473e413b800a39ea09bc0051cfd04be0028d1a825b001468c4125800a39b2091c0051b7904860028ed2823f001476d4119800a3a7208bc0051d59044e0028e6a82230014749410f800a3ada086c0051ce9042e0028e98821300146944103800a3b4207cc0051da903de0028ea081eb001473840f3800a3af2077c0051a3903960028e6881bf001474640db800a3a0206ac0051d35033e0028e86819b001462840c584c6199200dc0050035017e1bd805f0b91029e05380a8810300ec21f868b142e020203cc00500f2032400d4079815200eca23953100f2031457280cd251611d419680a900ee00a419c842907a211cc398856901a9033619680a900ee00a419c842900762b942bd80c908e602a403b83d100521cc42b4856f081e3f742a183ef01be14a2064c4750151031605484750e6a01e419e803b288e02a403b80c50aa205cc94585830192075c06d8a60819301dc9a440c58e6a02a403b937908e605ca03cc0a900ee11cc06280790e6a11d49bc817280f300ec57280a900ee0314a98807908e612fc1948029062d0316054847300ee00a42b4855100f21cd40548329066e00ec03b802900a611d40b9928b04a2580a03dc0d90ad101e601d80a900ee00a406280790e6a109c0ef83d115ca03745b9807b015201dc0148735084e077c5c484cf16fd01ee239856880f303142ec803b2a62511c0548077005211e403c8473097e064c24c807b01924a2c37f810b0a0a043c06685e700de))) (q (ReplayFast.packedGroup 6 0xa62bf8557230e1612012c47d08a2167423c847b0e32021c30c805d15222f4c43e851318690076000895b05ba0b84b138025003a05f40a582e3038602d403b80ff06aa081c1b180e300b20114b2790ef0046571c30381b080430004011803300b201dc02a80450ad2008402b80292d660132034c00100b2008c28d80690a5100260008023001101a6623857e80b3000401180750002008c03c807300d2011403b805501f60204048864d00b2022c27c846f2b6e305401085d901d20212048c001264a008c040806900f20114026800100ee0154046807f2d66001c014c001014a00a2045c0730046002c326958700b2022c30381dc81171bfc282811d0046002c0ee8001004601dc0408055005650b43cf91232156020e003847c810301a401182aa80d7000403b805501e2013407d806a80ff0004051858480f311d40004073800211d4000846f0002008c034804500ee0154019802101e214cc49440698002008c0be841f08ea00240a5815480af4fac0ea404188a227cc23e402980ae0002013c8d711960b3c460402388d20002003c46f0001001600b82aa8003001404c80070001003602383d6800b02a42338004800f119c05440058152118c002807f000e003408680a101e9003600380550232001403f80f101f60034091802b00f202a40068123021e14cc0d286170c46057404b80f6800f008c00280f501d601fc087853301521dac22c8119001a048c099802709f2001ca798a04800f02a4002802301ea116408c876b00fe043c299800d024604cca929573294e001c01384f9091e12b42598145028203342528a732be621ec01486b1173a2a1407985970b2216cc0b88651158601a485686bf037900a607a810f0a662e82013ca5d01521564aa380f30d62187c2458a76804701fc054876b2a4a1164ab98119000a529c01192d30219008e08c800d02461654054876b094e116409992d101d601cc50484f9142e2e742648bac800f2e4c27c8a5a800b02a42318111000e0464002807f09d6066c0d48595088602a42ad809f127a01543b595732a4a529c9688b9d0996132450494f31759001e08c80a908b20c1402a40058152156c03f808b08b200ecb378ae5000a0484013811e800b001c0548463011655cca53807f0ed6549422c8029000a4b4c08140058052022c003802321b2048c01d80a908b259bc572952b08c655cca53876b0ab6165404084fd000a06ec1758082800b171430a857b00821c5c2ff887d223e0014a904041815259bc2a28040810300ec05484592cde2b94ab990d902460aec0f1855b22ee19ac331922d049255fc1bb4023a1b2048c2e280a908b254ac30a95730af6018415d81e302ae5a4436a85d110de20c4bae829106120bfca3b81650045001e054808b08b259bc01490d90246118c2ad807f02ba043c0ac80f3000e14c435887190101022e01490d9024602a4231855b00fe0464045815d0122024c00380f302ae104c0e4943b0a71024e20f86510135024603f8091083e024a048d0d9024602a4231855b000e055c20991672ce6224a045c0a90ab601fc04886510116551cbcd90c921a24ecc2c7408b80aa02a4048807f0ca2022c2ad80a712f6260c39f874b130e43fc4c240a781521224048c0a900aa156c03f8091083e024c04dd2870efa0ce419483e72c71024e054855b014e1bf404d8a170125029e054855b2b1a13fca79858f2b25024603f808b184a0ed487f86a6811701fcbaa900e805302a4231855b00fe193c014952b08b202449388055023243fc1da80f30c7e022a050d75500a9027629f80b281371a2435d409788c6193c02a802b023204445e380790c7e0392048c4ff0866178a045cbc701bd02068b38157082643240e4943b17c101fe23280a880f356b493390aa800f045c62180f2800301e4000800680f30114085400790da048a000c1190002001c06a406b8266272202fc6332ba1016626084f725150156077846905a1011623280d880870fd41c8893d071900d601a805e8083118c23480f308ca03e425885ed0b2a0a6201ec401002e004428d40298dfe192c24882a680230044014403780b2004429d402382ae119c231803d004621bc01b85d70daa5a4201bc57b2ae6058a011c023006d00f60ac810701b500de01b814f2b721194090403782ae5a4430b9150804721e48c08cd88033018407d400b800e008c028801b0032002c9a6873d0bba11bc9ac400b8046014400d8423002a008c01b849b000e4a34005802300a200be00d90d9055500660118051003643641558007251a008c0178037007a0a0400a849b0017142c0228019001611fa01ec02300a2006c01b8b0d09fa179a01bc023000e00fc03c8aa1087500be0118051264a006a011c469000d005601f956b000e11a42ec40138a3a592c3ab4007840204649468006802301dc0544007a196001c0cd808d03520a0409d80110152118c0778bc702210046140813b05060a0405485ed08c6051c01b84eb08b244d408885950622117459f40078152001c089845901520a04232813b000e0a041419135001a525404f918d0026051c1f880108027325c3df908717da020c08d8b1506e2031a008c311129d0036275808d0121001e140813b0506051c04f8007046203ba003c281050602a408980ef07e2094c4888623084e192c07040018152) (q (ReplayFast.packedGroup 6 0x1484a868056800701e402740018046000400480b70016003c01c802b002a03b4001813300c6097c0038061255a010c21c40038b8e001c0014015802a002401180530dfe1574ac680b7000201dc005800f000e008c03092ad011e008c040807d0872049c076825f00c500560008045001202dc0118537060a001c22440018046001c0028037001202dc02d8053000211f4005800f002a00c404180ab2e81005600480b7000a00dc012805b00a6000423e84b10076071c022928b2a4a16544c9400580460012007c023001e002405b805301221bfc022855d2b1a001c00a952526f1005621b85cd012200dc2588595004a00ec0e389928023007c21b400f800e00b400480b70046173404284368013008c007847900a2003c00480390556114400b83f901ce189c4b8806511ad0026004837d002a0774007847900a2011400780112c2a00240ab870908221af400e94fb074a016405540118042002400787090bc6431c00840218012055c022800f00a21c246718f650e620ef413f85e3065243b2008d75708f1003e00483e30556003c0048039002e014404980f10032004446b827f059a230a008c039002e024c0788019004e235c16388c5009a086c014400f8012105c1558009082e0df400a8017080e1cd402880390e12172c27580f10032236c46b83ff112e2284008970901a622f41d888c305820b2c00740118ee21d9446c88dd0b7617dc007c8c100d62312004c5cb09d601a4004819b0046005c02280110e6a0084078801911b6235c00787710eca236446e86810d821ba444b88a10b7617dc46088c506b200ca007c19b002e00640788039001617649bc88d3093614cc2a38133073e003a010c009004600e42ec83f101250046004819b004600e42ec83f10092024a004c0230012008c00892ad001601a401f85e6802300f4008806f0bb20144034858908664b0c02e80390b8e0f0403683110c460084abd8055169e16543ab405d8072157402e83f300e21ac43058b8880db01b401c406f8bb2014401c8357007a162487390c70aba01b62e383c10c4608cc627403d80d2178a008c0230016077405f85d9001601a401e85e30a12014427f849b0072098c2bd85890b0610cc00394a72a4a01b4555811d002201bc969805b0b8d01be01c8757087256340f080b1090901b625386a527260c9c35d81aa80d301b437f80230072002c2ec80690092011401e80bf0a8e00dc1318086807b00f42ec40698046002c37f85d92a1e01bc01ec03d0b5a01a4044406f80720fcc03886b1171101b637f806d1fd6008c02ec05d001600f42d68263011101b601186f50dfe01e4022872b09f613dc382800b0bb201bc9458321007e01b42268071070901b601c85d907e601b409f8a32811316b4043c13f002100ce10d803280db176401c83f30b9a01140448546805f01b40118079005d01b6011859d0046005c01c8035011a00b4317807f00da176404a94df0aee021c1564095802e008400b807f03360064972406d87e201b2046c0f1002d0196032808c8127005c0cd8019238d00d69448034810f021c2854035804600d2048c0170b7102361ad8100809b0cac194804c80c3018422d403380c200ca014c06100510086030802080ab115402a403b80760152012c02500a9018e0308062811714240ba408781d60272008c0bd00ed00060088000810b01fc857408385f600e2040c93d00ed00de022803680e31cd403840118046004203fc23d00ed018e0168023012a1e7c89183992342126c945806280ef008c01c40758c2a01d40254013847e1e42001c0030025010e001804280df000c03740758006035a01ac003006901ce001817280b7000c02d4001838a0002025c003009501c600180dc80c7000c031406b8006469a034c00317e90196001870680bb000c7ee4059ac9e000202bc0ad0001014e00183d0809f000c32b404d80060ac2024c003084d0106001828a807f000c1424039800611fa019c00304ad00a6001824e804b014c00040218006094a006c00305110026022847a8007008c0418001001201dc02a8003001900760cc8a7d0e7229da004c02303ba286c001850b000200240ee801d007e45bca4b85d90b3a01dc02a8b0d023a0ab4373803907510076000846f000201e4020400980160772001c021000600cc00040038002008423780230012176403b8003004a256cb27814b26ee4aa4109845b003a179c16d813f11490096000802300e9000e000807700aa00ac23a80450006008c0048059004a186c2ec804f012a1e8485d80290092310c22840498a9a1cbc2944025800200840be847500b2008c329846f008a256cb1382912a1a0d440124021800e008c15580030046077401080008007000401180090bb20164005963b219609cc992847303721c442b38347009201c45a6800301720aaa024c57f0b46155c37080648013000423a800108de0134004802310b60124000404d80020024019c0232c760772010c02300ee0154974847c801301e4000808d00b2008c0048151008a00840be804d0ca601a403f80330ad214c40ba806b0b8d01360008023004205f4004804500b21bea010c0010012054408a804508de0d4405a80592ba643bc01180770042104c4ad9675052203fc1aa95090ca60092010c04500b2008c2b49709004100ce315861f0bdd) (ReplayFast.packedGroup 3 0x1180790036008c0028003000200640768007006a230a003c003000e00140768001003213ac004800b03b201041be83b707620eac1d988db1196232446386870d8a0c543c5889f0dda1cd43a9807b11a5002e000800c80130014001800701da006412d8009117a0114000803923421e443cb91e70fe2002c09985c900be01e4039400b8072000c00085b9113615f2004c07f0005001e000802e800b001c86c8077008a008c0018001005a03b40088005008e5d5403380130b090016011847c800700ec0008023000600140228001004601d4025873515ca01e439a8037008a009402d808b0592)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37389 : (runProg 6 (evenMask 217) (s37389,get4 s37389 0) p37389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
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
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h52 h72 h74 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R (R Z7611 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z924,Z5009,Z924,Z924⟩,⟨Z1631,(R (R Z5980 u21 21) u85 85),Z1631,Z1631⟩,⟨(R Z2829 u39 39),Z6951,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨Z191,Z3824,Z7852,Z191⟩,⟨Z1140,Z5192,Z1140,Z1140⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R Z6298 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u57 Z2947 57),Z7086,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4777 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5469 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2377 u102 102) u109 109),Z6716,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3199,(R (R Z7331 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z754,(R (R (R Z4864 u8 8) u36 36) u72 72),Z754,Z754⟩,⟨Z1502,Z5735,Z1502,Z1502⟩,⟨(R u52 Z2554 52),Z6824,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3317,Z7482,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7658,(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z5039,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,Z6046,Z1653,Z1653⟩,⟨(R u52 Z2865 52),Z6979,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R Z1170 u21 21),(R Z5330 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z6406 u21 21) u85 85),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7109,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z673,(R (R Z4799 u8 8) u72 72),Z673,Z673⟩,⟨(R Z1358 u74 74),(R Z5548 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2418,Z6737,Z2418,Z2418⟩,⟨Z3240,Z7369,Z3240,Z3240⟩⟩,⟨⟨Z784,(R (R Z4887 u8 8) u72 72),Z784,Z784⟩,⟨Z1520,(R Z5771 u36 36),Z1520,Z1520⟩,⟨(R Z2642 u116 116),Z6862,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3376,Z7509,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3727,Z7771,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1016,Z5121,Z1016,Z1016⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6096,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2888,Z7015,Z2888,Z2888⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4735 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1205,Z5370,Z1205,Z1205⟩,⟨Z2222,(R (R Z6446 u21 21) u85 85),Z2222,Z2222⟩,⟨(R u57 Z3106 57),Z7147,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4820 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1392 91),(R Z5614 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2449,Z6779,Z2449,Z2449⟩,⟨Z3271,Z7403,Z3271,Z3271⟩⟩,⟨⟨Z822,Z4910,Z822,Z822⟩,⟨Z1551,Z5807,Z1551,Z1551⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6890,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,⟨Z3443,Z7552,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3792,Z7806,Z141⟩,⟨Z1108,(R Z5154 u36 36),Z1108,Z1108⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),Z6162,(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨(R u121 Z2930 121),Z7063,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z560,(R (R Z4752 u8 8) u72 72),Z560,Z560⟩,⟨Z1234,Z5412,Z1234,Z1234⟩,⟨(R u37 Z2278 37),Z6612,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3174,Z7298,Z3174,Z3174⟩⟩,⟨⟨Z724,(R (R Z4845 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1429 91),Z5691,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2482 u108 108),Z6801,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3291,Z7435,Z3291,Z3291⟩⟩,⟨⟨Z892,Z4934,Z892,Z892⟩,⟨(R u91 Z1592 91),Z5851,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2797,Z6931,Z2797,Z2797⟩,⟨Z3536,(R (R Z7580 u21 21) u85 85),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3586,(R (R Z7622 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z931,(R Z5016 u36 36),Z931,Z931⟩,⟨Z1640,Z5998,Z1640,Z1640⟩,⟨Z2839,(R (R Z6959 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3837,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1144 u85 85),Z5288,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u103 Z2043 103),(R (R Z6352 u21 21) u85 85),(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨(R u121 Z2973 121),Z7092,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z640,(R (R Z4784 u8 8) u72 72),Z640,Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5490,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,Z6720,Z2382,Z2382⟩,⟨Z3204,Z7338,Z3204,Z3204⟩⟩,⟨⟨Z761,(R (R Z4868 u8 8) u72 72),Z761,Z761⟩,⟨Z1507,Z5747,Z1507,Z1507⟩,⟨(R u98 Z2586 98),Z6833,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3327,(R (R Z7490 u21 21) u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z7665,Z35⟩,⟨Z985,(R Z5063 u36 36),Z985,Z985⟩,⟨Z1657,Z6053,Z1657,Z1657⟩,⟨Z2869,Z6987,Z2869,Z2869⟩⟩,⟨⟨(R Z326 u39 39),Z3884,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1182,Z5339,Z1182,Z1182⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6417 u21 21) u85 85),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7115,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4804 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1379 91),Z5577,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2437,Z6743,Z2437,Z2437⟩,⟨Z3252,Z7375,Z3252,Z3252⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4891 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1533,(R Z5776 u36 36),Z1533,Z1533⟩,⟨(R u52 Z2648 52),Z6873,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3384,Z7519,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3745,Z7782,(R u1 Z99 1)⟩,⟨Z1027,Z5125,Z1027,Z1027⟩,⟨(R (R Z1788 u36 36) u39 39),Z6110,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2895,Z7026,Z2895,Z2895⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4739 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1212,(R Z5378 u36 36),Z1212,Z1212⟩,⟨(R u44 Z2229 44),Z6460,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z3117 57),Z7158,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z700,(R (R Z4824 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1401 27),Z5634,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2453 44),Z6784,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3275,(R (R Z7411 u21 21) u85 85),Z3275,Z3275⟩⟩,⟨⟨(R Z827 u72 72),Z4914,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1559 27),Z5823,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2722 u21 21),Z6896,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3465,Z7559,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3800,Z7811,(R (R Z164 u8 8) u36 36)⟩,⟨Z1112,Z5173,Z1112,Z1112⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z6242 u21 21) u85 85),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2934 121),Z7068,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z577 10),(R (R Z4760 u8 8) u72 72),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1242,Z5432,Z1242,Z1242⟩,⟨(R u37 Z2294 37),Z6623,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3179,Z7312,Z3179,Z3179⟩⟩,⟨⟨Z728,(R (R Z4850 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1469 u21 21),(R Z5712 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2486 u108 108),(R (R Z6806 u21 21) u85 85),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3304,Z7458,Z3304,Z3304⟩⟩,⟨⟨Z904,Z4958,Z904,Z904⟩,⟨Z1606,Z5863,Z1606,Z1606⟩,⟨(R (R Z2804 u102 102) u117 117),Z6935,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,⟨Z3545,(R (R Z7586 u21 21) u85 85),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R (R Z7630 u21 21) u85 85),(R u1 Z12 1)⟩,⟨Z935,Z5022,Z935,Z935⟩,⟨Z1644,Z6026,Z1644,Z1644⟩,⟨(R u103 Z2849 103),(R (R Z6965 u21 21) u85 85),(R u103 Z2849 103),(R u103 Z2849 103)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3861,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1148,Z5309,Z1148,Z1148⟩,⟨Z2086,Z6368,Z2086,Z2086⟩,⟨(R u121 Z2977 121),(R (R Z7096 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z650,(R (R Z4788 u8 8) u72 72),Z650,Z650⟩,⟨(R u10 Z1324 10),Z5503,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2394,Z6726,Z2394,Z2394⟩,⟨Z3208,Z7347,Z3208,Z3208⟩⟩,⟨⟨Z772,(R (R Z4876 u8 8) u72 72),Z772,Z772⟩,⟨Z1512,Z5751,Z1512,Z1512⟩,⟨(R u52 Z2595 52),Z6851,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3352,(R (R Z7496 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3668,Z7679,(R u10 (R u1 Z40 1) 10)⟩,⟨Z1001,Z5089,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6070,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2873,Z7004,Z2873,Z2873⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z3975 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1196 u85 85),Z5350,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2175 44),(R (R Z6426 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7126,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨Z681,(R (R Z4808 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1383 91),Z5596,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2441 44),Z6767,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3262,Z7390,Z3262,Z3262⟩⟩,⟨⟨Z804,(R (R Z4898 u8 8) u72 72),Z804,Z804⟩,⟨Z1540,(R Z5783 u36 36),Z1540,Z1540⟩,⟨(R u52 Z2654 52),Z6881,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3390,Z7536,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3750,Z7788,(R u1 Z104 1)⟩,⟨(R Z1037 u116 116),Z5139,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1815 u97 97),Z6133,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2905,Z7034,Z2905,Z2905⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4743 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),Z5399,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2236 44),Z6482,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3144 121),Z7164,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z707,(R (R Z4831 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1421 91),Z5645,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2464,Z6790,Z2464,Z2464⟩,⟨Z3279,(R (R Z7417 u21 21) u85 85),Z3279,Z3279⟩⟩,⟨⟨(R Z852 u21 21),Z4922,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1571 27),Z5833,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2774 u38 38),(R (R Z6919 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3472,(R (R Z7569 u21 21) u85 85),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z176,Z3811,Z7834,Z176⟩,⟨Z1132,Z5177,Z1132,Z1132⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6260,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2938 121),Z7073,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4766 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1250 u72 72),Z5443,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2353 u38 38),Z6667,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3184,(R (R Z7320 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z734,(R (R Z4855 u8 8) u72 72),Z734,Z734⟩,⟨Z1489,Z5717,Z1489,Z1489⟩,⟨Z2511,(R (R Z6812 u21 21) u85 85),Z2511,Z2511⟩,⟨Z3309,Z7465,Z3309,Z3309⟩⟩,⟨⟨Z908,Z4965,Z908,Z908⟩,⟨Z1620,Z5871,Z1620,Z1620⟩,⟨Z2808,Z6941,Z2808,Z2808⟩,⟨Z3550,(R (R Z7600 u21 21) u85 85),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,Z7652,(R u1 Z18 1)⟩,⟨(R u91 Z964 91),Z5032,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,Z6032,Z1649,Z1649⟩,⟨Z2861,(R (R Z6970 u21 21) u85 85),Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3874,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1157,Z5323,Z1157,Z1157⟩,⟨(R (R Z2112 u97 97) u109 109),Z6394,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2981 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4794 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1354 u74 74),Z5508,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2403 u39 39),Z6733,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3219,Z7364,Z3219,Z3219⟩⟩,⟨⟨Z776,(R (R Z4882 u8 8) u72 72),Z776,Z776⟩,⟨Z1516,(R Z5765 u36 36),Z1516,Z1516⟩,⟨(R u52 Z2604 52),Z6857,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,Z7703,(R u65 Z64 65)⟩,⟨(R u52 Z1005 52),Z5100,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6084,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u52 Z2877 52),Z7010,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z455 u74 74),Z4711,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1200 u85 85),Z5364,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2217 u108 108),(R (R Z6440 u21 21) u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3101 u108 108),Z7142,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z685,(R (R Z4814 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1388 91),Z5604,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2445,Z6774,Z2445,Z2445⟩,⟨Z3266,Z7397,Z3266,Z3266⟩⟩,⟨⟨Z813,(R (R Z4902 u8 8) u72 72),Z813,Z813⟩,⟨Z1547,Z5792,Z1547,Z1547⟩,⟨(R u52 Z2662 52),Z6886,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3417,Z7541,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7795,(R u65 Z118 65)⟩,⟨(R Z1041 u116 116),Z5145,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z1857 98),Z6138,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2910 u116 116),Z7056,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4748 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1228,Z5405,Z1228,Z1228⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6590,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3167,Z7171,Z3167,Z3167⟩⟩,⟨⟨Z717,(R (R Z4836 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1425 91),Z5656,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2475,Z6795,Z2475,Z2475⟩,⟨Z3283,(R (R Z7422 u21 21) u85 85),Z3283,Z3283⟩⟩,⟨⟨Z883,(R Z4927 u36 36),Z883,Z883⟩,⟨(R u91 Z1585 91),Z5847,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2779 u38 38),Z6924,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3491,(R (R Z7575 u21 21) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z187,Z3817,Z7842,Z187⟩,⟨Z1136,Z5188,Z1136,Z1136⟩,⟨Z2011,Z6276,Z2011,Z2011⟩,⟨(R u121 Z2942 121),Z7080,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4771 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1254,Z5461,Z1254,Z1254⟩,⟨Z2368,Z6704,Z2368,Z2368⟩,⟨Z3194,(R (R Z7326 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨Z747,(R (R (R Z4860 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨(R Z1498 u85 85),Z5729,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z6817 u21 21) u85 85),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3313,Z7477,Z3313,Z3313⟩⟩,⟨⟨Z916,Z4986,Z916,Z916⟩,⟨Z1626,Z5966,Z1626,Z1626⟩,⟨Z2817,(R (R Z6946 u21 21) u85 85),Z2817,Z2817⟩,⟨Z3566,(R (R Z7606 u21 21) u85 85),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R (R Z7618 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z925,(R Z5013 u36 36),Z925,Z925⟩,⟨Z1632,Z5982,Z1632,Z1632⟩,⟨(R Z2830 u39 39),Z6954,(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R Z192 u72 72),Z3830,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1141,(R Z5269 u36 36),Z1141,Z1141⟩,⟨(R (R (R Z2036 u8 8) u36 36) u39 39),Z6338,(R (R (R Z2036 u8 8) u36 36) u39 39),(R (R (R Z2036 u8 8) u36 36) u39 39)⟩,⟨(R u57 Z2950 57),Z7087,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4780 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5477,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2379 u102 102) u109 109),Z6717,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3200,Z7332,Z3200,Z3200⟩⟩,⟨⟨Z755,(R (R (R Z4865 u8 8) u36 36) u72 72),Z755,Z755⟩,⟨Z1504,Z5736,Z1504,Z1504⟩,⟨(R u98 Z2573 98),Z6826,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3319,Z7486,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7661,(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z5043,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,(R (R Z6049 u21 21) u85 85),Z1654,Z1654⟩,⟨(R u52 Z2866 52),Z6980,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3881,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1174 u21 21),Z5333,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u10 Z2136 10),(R (R Z6408 u21 21) u85 85),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7110,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z674,(R (R Z4800 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1363 27),Z5568,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2431 u109 109),Z6739,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3245,Z7371,Z3245,Z3245⟩⟩,⟨⟨Z789,(R (R Z4888 u8 8) u72 72),Z789,Z789⟩,⟨Z1527,(R Z5772 u36 36),Z1527,Z1527⟩,⟨(R Z2644 u116 116),Z6869,(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3378,Z7510,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7773,Z88⟩,⟨Z1018,Z5122,Z1018,Z1018⟩,⟨Z1765,Z6098,Z1765,Z1765⟩,⟨Z2889,Z7022,Z2889,Z2889⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4736 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1206,(R Z5375 u36 36),Z1206,Z1206⟩,⟨(R u44 Z2224 44),(R (R Z6448 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z3110 57),Z7149,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4821 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1393 91),Z5627,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2450,(R (R Z6780 u21 21) u85 85),Z2450,Z2450⟩,⟨Z3272,Z7406,Z3272,Z3272⟩⟩,⟨⟨(R Z824 u72 72),(R Z4911 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,Z5818,Z1552,Z1552⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6892,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3445,Z7554,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z149,Z3794,Z7807,Z149⟩,⟨Z1109,(R Z5155 u36 36),Z1109,Z1109⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6164,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u121 Z2931 121),Z7065,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z565,(R (R Z4754 u8 8) u72 72),Z565,Z565⟩,⟨Z1236,Z5413,Z1236,Z1236⟩,⟨(R u37 Z2284 37),Z6618,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3175,(R (R Z7307 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z725,(R (R Z4846 u8 8) u72 72),Z725,Z725⟩,⟨(R u91 Z1430 91),Z5703,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2483 u108 108),Z6803,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3294,Z7438,Z3294,Z3294⟩⟩,⟨⟨Z896,Z4935,Z896,Z896⟩,⟨(R u91 Z1596 91),Z5853,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2800 u102 102) u117 117),Z6932,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,⟨Z3539,(R (R Z7582 u21 21) u85 85),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R (R Z7624 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z932,(R Z5017 u36 36),Z932,Z932⟩,⟨Z1641,Z6006,Z1641,Z1641⟩,⟨(R u103 Z2840 103),(R (R Z6960 u21 21) u85 85),(R u103 Z2840 103),(R u103 Z2840 103)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3839,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1145 u85 85),Z5291,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u103 Z2045 103),Z6354,(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨(R u121 Z2974 121),Z7093,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z643,(R (R Z4785 u8 8) u72 72),Z643,Z643⟩,⟨Z1307,Z5491,Z1307,Z1307⟩,⟨Z2388,Z6722,Z2388,Z2388⟩,⟨Z3205,Z7340,Z3205,Z3205⟩⟩,⟨⟨Z764,(R (R Z4869 u8 8) u72 72),Z764,Z764⟩,⟨Z1508,Z5748,Z1508,Z1508⟩,⟨(R u98 Z2587 98),Z6837,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3339,(R (R Z7492 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,Z7673,(R u1 Z36 1)⟩,⟨Z989,Z5075,Z989,Z989⟩,⟨Z1658,Z6055,Z1658,Z1658⟩,⟨(R u52 Z2870 52),Z6990,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u103 Z346 103),Z3885,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1183,Z5340,Z1183,Z1183⟩,⟨Z2170,(R (R Z6418 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7116,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4805 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1380 91),Z5587,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2438,Z6745,Z2438,Z2438⟩,⟨Z3258,Z7376,Z3258,Z3258⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4892 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1534,(R Z5779 u36 36),Z1534,Z1534⟩,⟨(R u52 Z2649 52),Z6875,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3385,Z7531,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,Z7784,(R u1 Z100 1)⟩,⟨Z1029,Z5132,Z1029,Z1029⟩,⟨(R u103 Z1797 103),Z6114,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2899,Z7028,Z2899,Z2899⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4740 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1214,(R Z5379 u36 36),Z1214,Z1214⟩,⟨(R u44 Z2230 44),Z6461,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3118 57),Z7160,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z701,(R (R Z4825 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1402 27),Z5635,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2454 44),Z6785,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3276,(R (R Z7412 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨(R Z828 u72 72),Z4916,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1560 27),Z5824,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2753,Z6898,Z2753,Z2753⟩,⟨Z3469,Z7560,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3803,Z7815,(R Z165 u36 36)⟩,⟨Z1113,Z5174,Z1113,Z1113⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6250,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2935 121),(R (R Z7069 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4763 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1245,Z5436,Z1245,Z1245⟩,⟨Z2329,Z6626,Z2329,Z2329⟩,⟨Z3180,Z7315,Z3180,Z3180⟩⟩,⟨⟨Z729,(R (R Z4851 u8 8) u72 72),Z729,Z729⟩,⟨Z1470,(R Z5713 u36 36),Z1470,Z1470⟩,⟨(R Z2487 u108 108),(R (R Z6807 u21 21) u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3305,Z7459,Z3305,Z3305⟩⟩,⟨⟨Z905,Z4962,Z905,Z905⟩,⟨Z1614,Z5864,Z1614,Z1614⟩,⟨(R Z2805 u102 102),Z6937,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3546,(R (R Z7587 u21 21) u85 85),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R (R Z7631 u21 21) u85 85),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z5025,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1646,Z6029,Z1646,Z1646⟩,⟨(R Z2854 u117 117),(R (R Z6966 u21 21) u85 85),(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3866,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1154,Z5313,Z1154,Z1154⟩,⟨(R u121 Z2093 121),Z6370,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2978 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u10 Z1327 10),Z5504,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2395,Z6728,Z2395,Z2395⟩,⟨Z3209,Z7348,Z3209,Z3209⟩⟩,⟨⟨Z773,(R (R Z4878 u8 8) u72 72),Z773,Z773⟩,⟨Z1513,(R Z5761 u36 36),Z1513,Z1513⟩,⟨(R u52 Z2597 52),Z6853,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3353,(R (R Z7498 u21 21) u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,Z7680,(R u1 Z41 1)⟩,⟨(R u52 Z1002 52),Z5091,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u98 Z1752 98),Z6072,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2874,Z7006,Z2874,Z2874⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4023 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1197 u85 85),Z5352,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2177 44),(R (R Z6430 u21 21) u85 85),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u52 (R u44 Z3072 44) 52),Z7137,(R u52 (R u44 Z3072 44) 52),(R u52 (R u44 Z3072 44) 52)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4809 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1384 91),Z5600,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2442 44),Z6768,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3263,Z7391,Z3263,Z3263⟩⟩,⟨⟨Z807,(R (R Z4899 u8 8) u72 72),Z807,Z807⟩,⟨Z1543,(R Z5785 u36 36),Z1543,Z1543⟩,⟨(R u52 Z2656 52),Z6882,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3412,Z7537,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3752,Z7789,(R u65 Z115 65)⟩,⟨(R Z1038 u116 116),Z5141,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1845 98),Z6134,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2906 u116 116),Z7036,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4744 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),Z5402,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2239 44),Z6570,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7165,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z711,(R (R Z4832 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1422 91),Z5647,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2465,Z6792,Z2465,Z2465⟩,⟨Z3280,(R (R Z7418 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨(R u65 Z859 65),Z4924,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),Z5834,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2776 u38 38),Z6920,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3475,(R (R Z7570 u21 21) u85 85),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z177,Z3813,Z7835,Z177⟩,⟨Z1133,Z5181,Z1133,Z1133⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6262,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2939 121),Z7074,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u44 Z584 44),(R (R Z4767 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1251 u72 72),Z5450,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2354 u38 38),Z6670,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,(R (R Z7321 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z735,(R (R Z4856 u8 8) u72 72),Z735,Z735⟩,⟨(R Z1494 u85 85),Z5721,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2516 121),(R (R Z6813 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3310,Z7466,Z3310,Z3310⟩⟩,⟨⟨Z909,(R Z4981 u36 36),Z909,Z909⟩,⟨Z1621,Z5872,Z1621,Z1621⟩,⟨Z2811,Z6943,Z2811,Z2811⟩,⟨Z3551,(R (R Z7602 u21 21) u85 85),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7654,(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z5033,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,Z6038,Z1650,Z1650⟩,⟨Z2862,Z6973,Z2862,Z2862⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3875,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1158,Z5324,Z1158,Z1158⟩,⟨Z2117,Z6398,Z2117,Z2117⟩,⟨(R u121 Z2982 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4795 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1355,Z5535,Z1355,Z1355⟩,⟨(R Z2404 u39 39),Z6734,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3233,Z7365,Z3233,Z3233⟩⟩,⟨⟨Z777,(R (R Z4884 u8 8) u72 72),Z777,Z777⟩,⟨Z1517,(R Z5767 u36 36),Z1517,Z1517⟩,⟨Z2620,Z6858,Z2620,Z2620⟩,⟨Z3372,Z7504,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3694,Z7720,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u52 Z1007 52),Z5111,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6093,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u52 Z2878 52),Z7011,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u10 Z472 10),Z4727,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1201,Z5365,Z1201,Z1201⟩,⟨(R Z2219 u108 108),(R (R Z6441 u21 21) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7143,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z686,(R (R Z4815 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1389 91),Z5606,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2446 44),Z6776,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3268,(R (R Z7398 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨Z815,(R (R Z4903 u8 8) u72 72),Z815,Z815⟩,⟨Z1548,Z5793,Z1548,Z1548⟩,⟨(R u52 Z2665 52),Z6887,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3418,Z7543,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3757,Z7796,(R u65 Z126 65)⟩,⟨Z1095,(R Z5149 u36 36),Z1095,Z1095⟩,⟨(R (R Z1869 u108 108) u116 116),Z6139,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2911 u116 116),Z7057,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4749 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1229,Z5408,Z1229,Z1229⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6596,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨Z3168,Z7172,Z3168,Z3168⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4838 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1426 91),Z5659,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2476,Z6797,Z2476,Z2476⟩,⟨Z3284,Z7425,Z3284,Z3284⟩⟩,⟨⟨Z887,Z4928,Z887,Z887⟩,⟨(R u91 Z1586 91),Z5848,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2790,Z6926,Z2790,Z2790⟩,⟨Z3493,(R (R Z7576 u21 21) u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3818,Z7846,(R Z188 u72 72)⟩,⟨Z1137,Z5189,Z1137,Z1137⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z6282,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2943 121),(R (R Z7082 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4772 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5462,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2371,Z6706,Z2371,Z2371⟩,⟨Z3195,(R (R Z7327 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z751,(R (R (R Z4861 u8 8) u36 36) u72 72),Z751,Z751⟩,⟨(R Z1499 u85 85),Z5730,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2541,Z6820,Z2541,Z2541⟩,⟨Z3314,Z7478,Z3314,Z3314⟩⟩,⟨⟨Z920,Z4987,Z920,Z920⟩,⟨Z1628,Z5974,Z1628,Z1628⟩,⟨Z2821,Z6947,Z2821,Z2821⟩,⟨Z3570,(R (R Z7607 u21 21) u85 85),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R (R Z7620 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z927,(R Z5014 u36 36),Z927,Z927⟩,⟨Z1635,Z5986,Z1635,Z1635⟩,⟨(R Z2831 u39 39),Z6956,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R Z193 u72 72),Z3833,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1142 u85 85),(R Z5270 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6346,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2952 57),Z7089,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z618,(R (R Z4782 u8 8) u72 72),Z618,Z618⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5484,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z6718 u21 21) u85 85),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3201,Z7334,Z3201,Z3201⟩⟩,⟨⟨Z758,(R (R (R Z4866 u8 8) u36 36) u72 72),Z758,Z758⟩,⟨Z1505,Z5737,Z1505,Z1505⟩,⟨(R u98 Z2577 98),Z6827,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3321,Z7488,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7662,(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z5047,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,(R (R Z6050 u21 21) u85 85),Z1655,Z1655⟩,⟨Z2867,Z6983,Z2867,Z2867⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3882,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1180,Z5334,Z1180,Z1180⟩,⟨(R u98 Z2148 98),(R (R Z6414 u21 21) u85 85),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7112,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z675,(R (R Z4802 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1377 27),Z5572,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2435,Z6740,Z2435,Z2435⟩,⟨Z3246,Z7372,Z3246,Z3246⟩⟩,⟨⟨Z790,(R (R Z4889 u8 8) u72 72),Z790,Z790⟩,⟨Z1528,(R Z5773 u36 36),Z1528,Z1528⟩,⟨(R Z2645 u116 116),Z6871,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3380,Z7513,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3742,Z7774,(R u1 Z89 1)⟩,⟨Z1021,Z5123,Z1021,Z1021⟩,⟨(R (R Z1786 u36 36) u39 39),Z6106,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2893,Z7024,Z2893,Z2893⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z4737 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1208,(R Z5376 u36 36),Z1208,Z1208⟩,⟨(R u44 Z2226 44),Z6450,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z3112 57),Z7150,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z691,(R (R Z4822 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1395 27),Z5628,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2451,Z6781,Z2451,Z2451⟩,⟨Z3273,Z7408,Z3273,Z3273⟩⟩,⟨⟨(R Z825 u72 72),Z4912,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1554 27),Z5819,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2703 37),Z6893,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3446,Z7555,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3795,Z7809,(R Z162 u8 8)⟩,⟨Z1110,Z5168,Z1110,Z1110⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6166,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2932 121),Z7066,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R (R Z4757 u8 8) u72 72),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1238,(R Z5421 u36 36),Z1238,Z1238⟩,⟨(R u37 Z2285 37),Z6621,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3176,Z7308,Z3176,Z3176⟩⟩,⟨⟨Z726,(R (R Z4847 u8 8) u72 72),Z726,Z726⟩,⟨Z1446,(R Z5709 u36 36),Z1446,Z1446⟩,⟨(R Z2484 u108 108),Z6804,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3300,Z7439,Z3300,Z3300⟩⟩,⟨⟨Z898,(R Z4942 u36 36),Z898,Z898⟩,⟨(R u91 Z1597 91),Z5854,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R Z6933 u21 21) u85 85),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,⟨Z3540,(R (R Z7583 u21 21) u85 85),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R (R Z7625 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z933,(R Z5018 u36 36),Z933,Z933⟩,⟨Z1642,Z6018,Z1642,Z1642⟩,⟨Z2841,(R (R Z6962 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z247,Z3841,Z247,Z247⟩,⟨(R Z1146 u85 85),Z5295,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2054,Z6358,Z2054,Z2054⟩,⟨(R u121 Z2975 121),Z7094,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z645,(R (R Z4786 u8 8) u72 72),Z645,Z645⟩,⟨(R u10 Z1319 10),Z5493,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2389,Z6723,Z2389,Z2389⟩,⟨Z3206,Z7341,Z3206,Z3206⟩⟩,⟨⟨Z765,(R (R Z4872 u8 8) u72 72),Z765,Z765⟩,⟨Z1509,Z5749,Z1509,Z1509⟩,⟨(R Z2589 u116 116),Z6848,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3341,(R (R Z7493 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3665,Z7675,(R u10 (R u1 Z37 1) 10)⟩,⟨Z992,(R Z5078 u36 36),Z992,Z992⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6066,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2871 52),Z7001,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3888,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1184,Z5341,Z1184,Z1184⟩,⟨(R u44 Z2171 44),(R (R Z6419 u21 21) u85 85),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z3052,Z7119,Z3052,Z3052⟩⟩,⟨⟨Z679,(R (R Z4806 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1381 91),Z5591,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2439,Z6765,Z2439,Z2439⟩,⟨Z3259,Z7386,Z3259,Z3259⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4894 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1537,(R Z5780 u36 36),Z1537,Z1537⟩,⟨(R u52 Z2651 52),Z6876,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3386,Z7533,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,Z7785,(R u1 Z101 1)⟩,⟨Z1032,Z5134,Z1032,Z1032⟩,⟨Z1799,(R (R Z6118 u21 21) u85 85),Z1799,Z1799⟩,⟨Z2900,Z7029,Z2900,Z2900⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1216,Z5386,Z1216,Z1216⟩,⟨(R u44 Z2233 44),Z6462,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3132 121),Z7161,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z705,(R (R Z4826 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1404 27),Z5636,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2455,Z6787,Z2455,Z2455⟩,⟨Z3277,(R (R Z7414 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨(R Z829 u72 72),Z4917,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1564 27),Z5828,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2764,Z6899,Z2764,Z2764⟩,⟨Z3470,Z7566,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3805,Z7816,(R (R Z167 u8 8) u36 36)⟩,⟨Z1114,Z5175,Z1114,Z1114⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6252,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2936 121),Z7070,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4764 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1248 u72 72),Z5439,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2350 u38 38),Z6628,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3181,Z7317,Z3181,Z3181⟩⟩,⟨⟨Z732,(R (R Z4852 u8 8) u72 72),Z732,Z732⟩,⟨Z1476,(R Z5714 u36 36),Z1476,Z1476⟩,⟨(R u57 Z2493 57),(R (R Z6809 u21 21) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3307,Z7462,Z3307,Z3307⟩⟩,⟨⟨Z906,Z4963,Z906,Z906⟩,⟨Z1617,Z5869,Z1617,Z1617⟩,⟨Z2806,Z6938,Z2806,Z2806⟩,⟨Z3547,(R (R Z7597 u21 21) u85 85),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R (R Z7632 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R u27 Z951 27),Z5026,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1647,Z6030,Z1647,Z1647⟩,⟨Z2859,(R (R Z6968 u21 21) u85 85),Z2859,Z2859⟩⟩,⟨⟨(R Z272 u38 38),Z3868,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1155,Z5316,Z1155,Z1155⟩,⟨(R u121 Z2100 121),Z6378,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),(R (R Z7099 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4791 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1329,Z5506,Z1329,Z1329⟩,⟨Z2398,Z6729,Z2398,Z2398⟩,⟨Z3210,Z7351,Z3210,Z3210⟩⟩,⟨⟨Z774,(R (R Z4879 u8 8) u72 72),Z774,Z774⟩,⟨Z1514,(R Z5763 u36 36),Z1514,Z1514⟩,⟨(R u52 Z2600 52),Z6854,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3355,(R (R Z7499 u21 21) u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3690,Z7685,(R u10 (R u1 Z43 1) 10)⟩,⟨Z1003,Z5095,Z1003,Z1003⟩,⟨(R u98 Z1753 98),Z6078,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2875,Z7007,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4035 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1198 u85 85),Z5359,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 Z2179 44),(R (R Z6432 u21 21) u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7139,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4810 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1385 91),Z5601,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2443,Z6770,Z2443,Z2443⟩,⟨Z3264,Z7395,Z3264,Z3264⟩⟩,⟨⟨Z809,(R (R Z4900 u8 8) u72 72),Z809,Z809⟩,⟨Z1545,(R Z5787 u36 36),Z1545,Z1545⟩,⟨(R u52 Z2658 52),Z6883,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3413,Z7538,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3753,Z7790,(R u65 Z116 65)⟩,⟨(R Z1039 u116 116),Z5143,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u98 Z1848 98),Z6136,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2907 u116 116),Z7054,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4745 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1226 u8 8),Z5403,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2242 44),Z6572,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3158,Z7166,Z3158,Z3158⟩⟩,⟨⟨Z712,(R (R Z4834 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1423 91),Z5648,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2469,(R (R Z6793 u21 21) u85 85),Z2469,Z2469⟩,⟨Z3281,(R (R Z7420 u21 21) u85 85),Z3281,Z3281⟩⟩,⟨⟨(R u65 Z866 65),Z4925,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5843,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2777 u38 38),Z6921,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3483,(R (R Z7572 u21 21) u85 85),Z3483,Z3483⟩⟩⟩,⟨⟨⟨Z181,Z3814,Z7836,Z181⟩,⟨Z1134,Z5183,Z1134,Z1134⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6264,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z2940 121),Z7077,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z596,(R (R Z4769 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1252 u72 72),Z5452,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2355 u38 38),Z6680,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3192,(R (R Z7323 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z739,(R (R Z4857 u8 8) u72 72),Z739,Z739⟩,⟨(R Z1495 u85 85),Z5727,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2523 121),(R (R Z6815 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3311,Z7467,Z3311,Z3311⟩⟩,⟨⟨Z910,Z4983,Z910,Z910⟩,⟨Z1622,Z5954,Z1622,Z1622⟩,⟨Z2813,Z6944,Z2813,Z2813⟩,⟨Z3563,(R (R Z7603 u21 21) u85 85),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7655,(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z5034,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,Z6040,Z1651,Z1651⟩,⟨Z2863,Z6974,Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3876,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1168,Z5326,Z1168,Z1168⟩,⟨(R u44 (R u10 Z2121 10) 44),(R (R Z6401 u21 21) u85 85),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7105 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z671,(R (R Z4796 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1356 u74 74),(R Z5545 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2406 u39 39),(R (R Z6735 u21 21) u85 85),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3234,Z7367,Z3234,Z3234⟩⟩,⟨⟨Z778,(R (R Z4885 u8 8) u72 72),Z778,Z778⟩,⟨Z1518,(R Z5769 u36 36),Z1518,Z1518⟩,⟨Z2633,Z6860,Z2633,Z2633⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,Z7721,(R u65 Z67 65)⟩,⟨(R u52 Z1008 52),(R Z5117 u36 36),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6094,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2879,Z7013,Z2879,Z2879⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z4733 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1202,Z5366,Z1202,Z1202⟩,⟨(R Z2220 u108 108),(R (R Z6442 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7144,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z687,(R (R (R Z4816 u8 8) u36 36) u72 72),Z687,Z687⟩,⟨(R u91 Z1390 91),(R Z5610 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2447 44),Z6777,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3269,Z7399,Z3269,Z3269⟩⟩,⟨⟨Z816,Z4906,Z816,Z816⟩,⟨Z1549,Z5798,Z1549,Z1549⟩,⟨(R u52 (R Z2668 u36 36) 52),(R (R Z6888 u21 21) u85 85),(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,⟨Z3420,Z7544,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7803,(R u65 Z127 65)⟩,⟨Z1106,(R Z5150 u36 36),Z1106,Z1106⟩,⟨(R u37 Z1883 37),Z6158,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2915 57),Z7059,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4750 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1231,Z5409,Z1231,Z1231⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6606,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3172,(R (R Z7294 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4842 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1427 91),Z5661,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2477,Z6798,Z2477,Z2477⟩,⟨Z3285,Z7426,Z3285,Z3285⟩⟩,⟨⟨Z888,Z4929,Z888,Z888⟩,⟨(R u91 Z1590 91),Z5849,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2792,Z6927,Z2792,Z2792⟩,⟨Z3495,(R (R Z7577 u21 21) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3820,Z7847,(R Z189 u72 72)⟩,⟨Z1138,Z5190,Z1138,Z1138⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6292,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2944 121),Z7083,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4773 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5463,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2374,Z6708,Z2374,Z2374⟩,⟨Z3196,(R (R Z7329 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨Z752,(R (R (R Z4862 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨Z1500,Z5733,Z1500,Z1500⟩,⟨(R u52 Z2542 52),Z6821,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3315,Z7480,Z3315,Z3315⟩⟩,⟨⟨Z921,Z5004,Z921,Z921⟩,⟨Z1629,(R (R Z5977 u21 21) u85 85),Z1629,Z1629⟩,⟨Z2824,Z6948,Z2824,Z2824⟩,⟨Z3572,(R (R Z7609 u21 21) u85 85),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3582,(R (R Z7621 u21 21) u85 85),(R u1 Z7 1)⟩,⟨Z930,(R Z5015 u36 36),Z930,Z930⟩,⟨Z1636,Z5994,Z1636,Z1636⟩,⟨(R u103 Z2838 103),Z6957,(R u103 Z2838 103),(R u103 Z2838 103)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3835,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1143 u85 85),Z5287,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u103 Z2042 103),(R (R Z6350 u21 21) u85 85),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u57 Z2953 57),Z7090,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z619,(R (R Z4783 u8 8) u72 72),Z619,Z619⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5489,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2381 u102 102),Z6719,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3203,Z7335,Z3203,Z3203⟩⟩,⟨⟨Z760,(R (R (R Z4867 u8 8) u36 36) u72 72),Z760,Z760⟩,⟨Z1506,Z5743,Z1506,Z1506⟩,⟨(R u98 Z2584 98),Z6830,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3326,(R (R Z7489 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3651,Z7664,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z982 91),Z5051,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,(R (R Z6052 u21 21) u85 85),Z1656,Z1656⟩,⟨Z2868,Z6986,Z2868,Z2868⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3883,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1181,Z5337,Z1181,Z1181⟩,⟨(R u98 Z2160 98),(R (R Z6416 u21 21) u85 85),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7113,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1378 91),Z5574,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2436 44),Z6742,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3247,Z7374,Z3247,Z3247⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4890 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1530,(R Z5774 u36 36),Z1530,Z1530⟩,⟨Z2646,Z6872,Z2646,Z2646⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,Z7775,(R u1 Z92 1)⟩,⟨Z1026,Z5124,Z1026,Z1026⟩,⟨(R (R Z1787 u36 36) u39 39),Z6108,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2894,Z7025,Z2894,Z2894⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4738 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1210,(R Z5377 u36 36),Z1210,Z1210⟩,⟨(R u44 Z2227 44),Z6458,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z3116 57),Z7151,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z699,(R (R Z4823 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1399 27),Z5633,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2452 44),Z6782,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3274,Z7409,Z3274,Z3274⟩⟩,⟨⟨Z826,Z4913,Z826,Z826⟩,⟨(R u27 Z1558 27),Z5820,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2708 37),Z6895,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3449,Z7558,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3799,Z7810,(R (R Z163 u8 8) u36 36)⟩,⟨Z1111,Z5169,Z1111,Z1111⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6238,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2933 121),Z7067,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z576 10),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1240,Z5431,Z1240,Z1240⟩,⟨(R u37 Z2291 37),Z6622,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,Z7311,Z3178,Z3178⟩⟩,⟨⟨Z727,(R (R (R Z4849 u8 8) u36 36) u72 72),Z727,Z727⟩,⟨Z1447,(R Z5710 u36 36),Z1447,Z1447⟩,⟨Z2485,Z6805,Z2485,Z2485⟩,⟨Z3303,Z7453,Z3303,Z3303⟩⟩,⟨⟨Z901,Z4948,Z901,Z901⟩,⟨(R u91 Z1598 91),Z5857,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2803 u102 102) u117 117),Z6934,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,⟨Z3542,(R (R Z7585 u21 21) u85 85),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R (R Z7626 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z934,Z5021,Z934,Z934⟩,⟨Z1643,Z6022,Z1643,Z1643⟩,⟨(R u103 Z2842 103),(R (R Z6963 u21 21) u85 85),(R u103 Z2842 103),(R u103 Z2842 103)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3854,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1147,Z5303,Z1147,Z1147⟩,⟨(R (R Z2063 u72 72) u102 102),Z6366,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2976 121),(R (R Z7095 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z647,(R (R Z4787 u8 8) u72 72),Z647,Z647⟩,⟨(R u10 Z1321 10),Z5499,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2392,Z6725,Z2392,Z2392⟩,⟨Z3207,Z7344,Z3207,Z3207⟩⟩,⟨⟨Z771,(R (R Z4873 u8 8) u72 72),Z771,Z771⟩,⟨Z1511,Z5750,Z1511,Z1511⟩,⟨Z2594,Z6850,Z2594,Z2594⟩,⟨Z3351,(R (R Z7495 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,Z7676,(R u1 Z38 1)⟩,⟨(R u52 Z999 52),Z5084,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6068,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2872 52),Z7003,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z406,Z3891,Z406,Z406⟩,⟨(R Z1195 u85 85),Z5348,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2172 44),(R (R Z6420 u21 21) u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7122,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨Z680,(R (R Z4807 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1382 91),Z5594,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2440 44),(R (R Z6766 u21 21) u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3260,Z7389,Z3260,Z3260⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4895 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,(R Z5782 u36 36),Z1539,Z1539⟩,⟨(R u52 Z2652 52),Z6877,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3388,Z7534,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3749,Z7786,(R u1 Z103 1)⟩,⟨Z1036,(R Z5138 u36 36),Z1036,Z1036⟩,⟨Z1800,Z6126,Z1800,Z1800⟩,⟨Z2901,Z7030,Z2901,Z2901⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4742 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1219,Z5393,Z1219,Z1219⟩,⟨(R u44 Z2235 44),Z6463,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3138 121),Z7162,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z706,(R (R Z4827 u8 8) u72 72),Z706,Z706⟩,⟨Z1420,Z5643,Z1420,Z1420⟩,⟨Z2463,Z6788,Z2463,Z2463⟩,⟨Z3278,(R (R Z7415 u21 21) u85 85),Z3278,Z3278⟩⟩,⟨⟨(R u1 Z840 1),Z4918,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1570 27),Z5832,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2771,Z6900,Z2771,Z2771⟩,⟨Z3471,(R (R Z7567 u21 21) u85 85),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z175,Z3810,Z7817,Z175⟩,⟨Z1115,Z5176,Z1115,Z1115⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6258,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2937 121),Z7071,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),(R (R Z4765 u8 8) u72 72),(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1249,Z5441,Z1249,Z1249⟩,⟨(R Z2351 u38 38),Z6662,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3182,Z7318,Z3182,Z3182⟩⟩,⟨⟨Z733,(R (R Z4853 u8 8) u72 72),Z733,Z733⟩,⟨Z1483,(R Z5716 u36 36),Z1483,Z1483⟩,⟨(R u57 Z2503 57),(R (R Z6810 u21 21) u85 85),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3308,Z7463,Z3308,Z3308⟩⟩,⟨⟨Z907,Z4964,Z907,Z907⟩,⟨Z1618,Z5870,Z1618,Z1618⟩,⟨Z2807,Z6940,Z2807,Z2807⟩,⟨Z3548,(R (R Z7599 u21 21) u85 85),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3617,Z7640,(R u1 Z17 1)⟩,⟨(R u27 Z954 27),Z5029,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1648,Z6031,Z1648,Z1648⟩,⟨(R u52 Z2860 52),(R (R Z6969 u21 21) u85 85),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3873,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1156,Z5322,Z1156,Z1156⟩,⟨(R u121 Z2106 121),Z6390,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4793 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1344,Z5507,Z1344,Z1344⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3211,Z7362,Z3211,Z3211⟩⟩,⟨⟨Z775,(R (R Z4880 u8 8) u72 72),Z775,Z775⟩,⟨Z1515,(R Z5764 u36 36),Z1515,Z1515⟩,⟨(R u52 Z2601 52),Z6855,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3357,Z7501,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,Z7699,(R u65 Z62 65)⟩,⟨(R u52 Z1004 52),Z5098,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u98 Z1754 98),Z6082,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2876 52),Z7008,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1199,Z5361,Z1199,Z1199⟩,⟨Z2188,(R (R Z6438 u21 21) u85 85),Z2188,Z2188⟩,⟨(R Z3100 u116 116),Z7140,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4813 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1387 91),Z5603,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2444,Z6771,Z2444,Z2444⟩,⟨Z3265,Z7396,Z3265,Z3265⟩⟩,⟨⟨Z810,(R (R Z4901 u8 8) u72 72),Z810,Z810⟩,⟨Z1546,Z5789,Z1546,Z1546⟩,⟨(R u52 Z2660 52),Z6885,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3415,Z7540,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3754,Z7794,(R u65 Z117 65)⟩,⟨(R Z1040 u116 116),Z5144,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1851,Z6137,Z1851,Z1851⟩,⟨(R Z2908 u116 116),(R (R Z7055 u21 21) u85 85),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4747 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1227 u8 8),Z5404,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6584,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3166,Z7170,Z3166,Z3166⟩⟩,⟨⟨Z713,(R (R Z4835 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1424 91),Z5655,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2471,Z6794,Z2471,Z2471⟩,⟨Z3282,(R (R Z7421 u21 21) u85 85),Z3282,Z3282⟩⟩,⟨⟨(R Z878 u85 85),Z4926,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1584 91),Z5844,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2778 u38 38),Z6923,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3489,(R (R Z7573 u21 21) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z182,Z3816,Z7840,Z182⟩,⟨Z1135,Z5187,Z1135,Z1135⟩,⟨(R u103 Z2009 103),Z6270,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2941 121),Z7079,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z608,(R (R Z4770 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1253 u72 72),Z5457,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2367,Z6686,Z2367,Z2367⟩,⟨Z3193,(R (R Z7324 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z742,(R (R Z4858 u8 8) u72 72),Z742,Z742⟩,⟨Z1496,Z5728,Z1496,Z1496⟩,⟨(R u121 Z2529 121),(R (R Z6816 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3312,Z7474,Z3312,Z3312⟩⟩,⟨⟨Z913,Z4985,Z913,Z913⟩,⟨Z1624,Z5958,Z1624,Z1624⟩,⟨Z2815,Z6945,Z2815,Z2815⟩,⟨Z3564,(R (R Z7604 u21 21) u85 85),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7657,(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z5038,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,Z6042,Z1652,Z1652⟩,⟨(R u52 Z2864 52),Z6977,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3879,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1169 u21 21),Z5327,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u10 Z2124 10),(R (R Z6402 u21 21) u85 85),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7106 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4797 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1357 u74 74),(R Z5546 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u103 Z2416 103),Z6736,(R u103 Z2416 103),(R u103 Z2416 103)⟩,⟨Z3239,Z7368,Z3239,Z3239⟩⟩,⟨⟨Z781,(R (R Z4886 u8 8) u72 72),Z781,Z781⟩,⟨Z1519,(R Z5770 u36 36),Z1519,Z1519⟩,⟨(R Z2641 u116 116),Z6861,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3375,Z7507,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3699,Z7770,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u52 Z1009 52),Z5119,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6095,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2887,Z7014,Z2887,Z2887⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4734 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1203,Z5369,Z1203,Z1203⟩,⟨(R Z2221 u108 108),(R (R Z6444 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3105,Z7146,Z3105,Z3105⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4819 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1391 91),(R Z5612 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2448 44),Z6778,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3270,Z7402,Z3270,Z3270⟩⟩,⟨⟨Z819,Z4908,Z819,Z819⟩,⟨Z1550,Z5799,Z1550,Z1550⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6889,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3441,Z7545,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z139,Z3767,Z7805,Z139⟩,⟨Z1107,(R Z5152 u36 36),Z1107,Z1107⟩,⟨(R u37 Z1885 37),Z6160,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2929 57),Z7060,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4751 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1232,Z5410,Z1232,Z1232⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6609,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3173,Z7296,Z3173,Z3173⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4843 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1428 91),(R Z5667 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2481,Z6800,Z2481,Z2481⟩,⟨Z3289,Z7429,Z3289,Z3289⟩⟩,⟨⟨Z890,Z4930,Z890,Z890⟩,⟨(R u91 Z1591 91),Z5850,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2794,Z6930,Z2794,Z2794⟩,⟨Z3496,(R (R Z7579 u21 21) u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3823,Z7848,(R Z190 u72 72)⟩,⟨Z1139,Z5191,Z1139,Z1139⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z6294,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u121 Z2945 121),Z7084,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4776 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5468 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2376 u102 102) u109 109),Z6713,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3198,(R (R Z7330 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨Z753,(R (R (R Z4863 u8 8) u36 36) u72 72),Z753,Z753⟩,⟨Z1501,Z5734,Z1501,Z1501⟩,⟨(R u52 Z2552 52),Z6823,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3316,Z7481,Z3316,Z3316⟩⟩,⟨⟨Z922,Z5008,Z922,Z922⟩,⟨Z1630,(R (R Z5978 u21 21) u85 85),Z1630,Z1630⟩,⟨(R Z2827 u39 39),Z6950,(R Z2827 u39 39),(R Z2827 u39 39)⟩,⟨Z3574,(R (R Z7610 u21 21) u85 85),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37389 ok37389)
