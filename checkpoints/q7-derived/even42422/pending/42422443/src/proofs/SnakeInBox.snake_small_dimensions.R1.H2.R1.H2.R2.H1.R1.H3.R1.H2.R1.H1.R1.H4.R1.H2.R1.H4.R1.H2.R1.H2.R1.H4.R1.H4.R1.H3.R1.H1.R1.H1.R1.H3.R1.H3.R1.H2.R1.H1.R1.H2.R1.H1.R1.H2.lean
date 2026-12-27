import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s41257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067180221) (lf 8117360104038119899150) (lf 57349)) (node (lf 8412526037914533249156) (lf 878304192388087836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592315) (lf 8265096193911231774748) (lf 4362592315) (lf 4362592315)) (node (lf 8657838175) (lf 891811141905858572) (lf 8657838175) (lf 8657838175))) (node (node (lf 13490135177) (lf 9482770506747171569856) (lf 103365099356196) (lf 13490135177)) (node (lf 59926672416805) (lf 1026927929504596020) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 9150539916047970631720) (lf 128107132035209) (lf 128107132035209)) (node (lf 127008828350631) (lf 16577511494) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10671562903) (lf 3375413) (lf 127557308317776) (lf 10671562903)) (node (lf 16174686383) (lf 1135033563021803622) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 8265096203806836424750) (lf 16174948553) (lf 16174948553)) (node (lf 139104396091621) (lf 84671522357256) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080595983) (lf 3195245) (lf 2080595983) (lf 2080595983)) (node (lf 16711622825) (lf 963886878691082324) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 131956429357152) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 6936714439023520940044) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1335431) (lf 9445872510601273245884) (lf 8191291195521168441358) (lf 1335431)) (node (lf 31339370061861) (lf 131954482855966) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114325179) (lf 7084306415907579953182) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 1153057303689166860) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1171471) (lf 3178765) (lf 8707800041680603316260) (lf 1171471)) (node (lf 12684992653) (lf 954870336271843392) (lf 12684992653) (lf 12684992653)) (node (lf 1794255) (lf 900818893063749676) (lf 1794255) (lf 1794255)) (node (lf 136904835916005) (lf 15838576691) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 32437673631771) (lf 3326269) (lf 15838593132) (lf 32437673631771)) (node (lf 1482931) (lf 963856092365504540) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 1080987067951611956) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 108860778528776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 855771350710796430) (lf 3252619) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026797) (lf 139654084100222) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218715) (lf 1080987070099095636) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089207) (lf 103363488743436) (lf 2089207) (lf 2089207)))) (node (node (node (lf 90169349832837) (lf 70927023841377) (lf 7305757414586021543962) (lf 90169349832837)) (node (lf 128104984289447) (lf 1135014319756378152) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744817) (lf 1144046257351671838) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930430972003) (lf 1062947928685772826) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 11879440521) (lf 3293461) (lf 11812061232) (lf 11879440521)) (node (lf 61026184060967) (lf 136352865214584) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449747535) (lf 1135017068803883052) (lf 7449747535) (lf 7449747535)) (node (lf 132506789159081) (lf 1153035865829670992) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 981886983818403986) (lf 3342667) (lf 9445723872015111913552) (lf 981886983818403986)) (node (lf 466983) (lf 954855490180513832) (lf 466983) (lf 466983)) (node (lf 52232641372183) (lf 131954818678848) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011597586640) (lf 8560280116893024223240) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 11208532131) (lf 3408255) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 7084324429206577840156) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 1144046262183510118) (lf 1826911) (lf 1826911)) (node (lf 8523849851) (lf 891789699415851020) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11208351879) (lf 141304358969537) (lf 891797395997245466) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 1144021519279570988) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1728707) (lf 8265006128515753967656) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611234) (lf 11812134960) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 679955) (lf 3260709) (lf 140750105870396) (lf 679955)) (node (lf 35737416622121) (lf 1117010368419266646) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580942) (lf 6862999539014284247086) (lf 184724396580942) (lf 184724396580942)) (node (lf 1941739) (lf 76974940848136) (lf 1941739) (lf 1941739))) (node (node (lf 6241624093) (lf 3162463) (lf 6241624093) (lf 6241624093)) (node (lf 9076653869361316282518) (lf 954865385785163834) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 189124053827668) (lf 1117024661869101120) (lf 189124053827668) (lf 189124053827668)) (node (lf 2056419) (lf 8190993956846249820172) (lf 2056419) (lf 2056419))) (node (node (lf 88255274414894044026257412) (lf 107215269855296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138605) (lf 7084387479601361141788) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612375) (lf 1044933528968298504) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889607277) (lf 9445777877827245113356) (lf 70926889607277) (lf 70926889607277))))) (node (node (node (node (lf 155655) (lf 141304224719037) (lf 8560136005003482988558) (lf 155655)) (node (lf 3154452519) (lf 1008913529384468508) (lf 3154452519) (lf 3154452519)) (node (lf 4228341807) (lf 8412724189696705167388) (lf 4228341807) (lf 4228341807)) (node (lf 8657838175) (lf 1112503466565697548) (lf 8657838175) (lf 8657838175))) (node (node (lf 106507) (lf 3162371) (lf 114360215797796) (lf 106507)) (node (lf 33538124849165) (lf 1135014320561684532) (lf 33538124849165) (lf 33538124849165)) (node (lf 127556839325832) (lf 1080987067146305576) (lf 127556839325832) (lf 127556839325832)) (node (lf 1108013067185733798) (lf 16577593424) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14429642899) (lf 3522869) (lf 122060555403356) (lf 14429642899)) (node (lf 12953460909) (lf 139654084452478) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 9298276001523035996206) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 8707556831907562078216) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6375596055) (lf 3342701) (lf 6375596055) (lf 6375596055)) (node (lf 11585104751533025091634) (lf 1117009266021957716) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9224371956933029675162) (lf 1035953272043389028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549861) (lf 8117306059743079727116) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597603) (lf 69827243663455) (lf 8707863079980758712334) (lf 1597603)) (node (lf 57727112224777) (lf 878297596123529256) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 1080958479172468766) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 9530433550) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9961593105863866925062) (lf 3293453) (lf 990882085357715492) (lf 9961593105863866925062)) (node (lf 97318390243469) (lf 1035935129564659776) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925339) (lf 9297996777246626889772) (lf 1925339) (lf 1925339)) (node (lf 132506789404841) (lf 1466478) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 85232590957989897477251082) (lf 3522881) (lf 8191291226307494019142) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 1116978479696379932) (lf 1482805) (lf 1482805)) (node (lf 7852499029) (lf 8265006138411358617658) (lf 7852499029) (lf 7852499029)) (node (lf 13503584176538449985582) (lf 127552476479496) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 999903581552427150) (lf 3449251) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 33539064504349) (lf 8264852999531353325596) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218709) (lf 9150612004428334268512) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131113) (lf 846753703142064140) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 2617319431) (lf 70927023611969) (lf 846761399723458586) (lf 2617319431)) (node (lf 128104984289445) (lf 878304193461829676) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197695665) (lf 7084333443002902364200) (lf 141300197695665) (lf 141300197695665)) (node (lf 64328745918501) (lf 12013830180) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 14026907785) (lf 3244315) (lf 8191345257408394657840) (lf 14026907785)) (node (lf 11142112670088899641358) (lf 1008922877850550356) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5302181903) (lf 9298113870836938735660) (lf 5302181903) (lf 5302181903)) (node (lf 8855486620552901755048) (lf 120958292443228) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1946378253) (lf 3260753) (lf 8560289170271767347292) (lf 1946378253)) (node (lf 1515687) (lf 131952670867496) (lf 1515687) (lf 1515687)) (node (lf 122609976533143) (lf 8265096213702441074752) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153054011328954544) (lf 999873891449683976) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1859747) (lf 3309953) (lf 1859747) (lf 1859747)) (node (lf 95509714830349899919622172) (lf 9297933718055750565916) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69825498701855) (lf 9372081032898448162936) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833435) (lf 8560226075896518934540) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 7305658333200028598407) (lf 141304224751857) (lf 9445669799132769419290) (lf 7305658333200028598407)) (node (lf 15772000419) (lf 1026927929101942830) (lf 15772000419) (lf 15772000419)) (node (lf 12027664488512300269574) (lf 9371810772940340330536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099008066820260004) (lf 98418102747184) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14161240211) (lf 3457321) (lf 891816087694917692) (lf 14161240211)) (node (lf 1369129474381430828) (lf 131956428505155) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184724396580942) (lf 7084387489496965791790) (lf 184724396580942) (lf 184724396580942)) (node (lf 68726792478821) (lf 8190984947447971807240) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 51131384569869) (lf 3342687) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639541) (lf 109964048924736) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 9372062987713613070400) (lf 8255152219) (lf 8255152219)) (node (lf 1859763) (lf 6051225687487578062860) (lf 1859763) (lf 1859763))) (node (node (lf 125906229436579) (lf 117660831645782) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472877) (lf 7822284264148849655836) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 806222408020246540) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889361469) (lf 6493947546356924235790) (lf 70926889361469) (lf 70926889361469))))) (node (node (node (node (lf 286739) (lf 139104664527069) (lf 122055320911886) (lf 286739)) (node (lf 11745435815) (lf 1116999920441557020) (lf 11745435815) (lf 11745435815)) (node (lf 8523341871) (lf 9298167905236374257692) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313297) (lf 1044933529236733964) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1206980094170578948) (lf 3547567) (lf 129753378816036) (lf 1206980094170578948)) (node (lf 11068532865974057410596) (lf 1008913531397734458) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 647179) (lf 1080989266169593896) (lf 647179) (lf 647179)) (node (lf 57731273498665) (lf 16577691740) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7895918115861830975622) (lf 3473719) (lf 140752253354076) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 711654513232298012) (lf 132504104607913) (lf 132504104607913)) (node (lf 102157552558725185994768402) (lf 8265006135112823734324) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298240007368016167116) (lf 90169080578056) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 52228882915343) (lf 3285391) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 1117010365533585494) (lf 12685107355) (lf 12685107355)) (node (lf 53332555767837) (lf 131956832010342) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547829) (lf 6936768482219049484300) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 73733) (lf 141304358756543) (lf 7674584209669826576410) (lf 73733)) (node (lf 89464347826477860678582308) (lf 109964250382376) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4362575929) (lf 9150449838557864919070) (lf 4362575929) (lf 4362575929)) (node (lf 6913040483) (lf 1062947927880466446) (lf 6913040483) (lf 6913040483))) (node (node (lf 11745222791) (lf 3244303) (lf 103365904662576) (lf 11745222791)) (node (lf 130304007577741) (lf 1144021520621748288) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432077) (lf 1080969475228434476) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803301) (lf 1112510067527876678) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 120407194837147) (lf 3227975) (lf 8191345269503022563398) (lf 120407194837147)) (node (lf 103916265447589) (lf 864778000074801182) (lf 103916265447589) (lf 103916265447589)) (node (lf 14765695186) (lf 9371810782835944980538) (lf 14765695186) (lf 14765695186)) (node (lf 132507057856689) (lf 7674737322161552801800) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6510092317) (lf 3219847) (lf 6510092317) (lf 6510092317)) (node (lf 68723570860061) (lf 7084306414808068325404) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510330736797) (lf 1144046261780856928) (lf 121510330736797) (lf 121510330736797)) (node (lf 141303956283625) (lf 122055186694156) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 4764852231) (lf 70926620958785) (lf 122056126218266) (lf 4764852231)) (node (lf 128105521225897) (lf 1008913530458210348) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620231151792) (lf 9297942731852075089960) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13134604257418583777316) (lf 936847139790258212) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 114358739894408) (lf 3178785) (lf 999895881682239536) (lf 114358739894408)) (node (lf 12819243183) (lf 1117009268907638868) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 9298167914032467279916) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 127555362209896) (lf 1925227) (lf 1925227))) (node (node (lf 4093878299) (lf 3539287) (lf 1062971565232980062) (lf 4093878299)) (node (lf 1466535) (lf 954857689203769388) (lf 1466535) (lf 1466535)) (node (lf 1108007568553853078) (lf 9150593972437638709312) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023669) (lf 5682236762817187397644) (lf 2023669) (lf 2023669))) (node (node (lf 55528357437477) (lf 123158389325835) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557187741) (lf 1080959578549895196) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424664186958) (lf 806234502379896840) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 8191345237617185357836) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1188972292462395396) (lf 141304224686273) (lf 1062934181837635610) (lf 1188972292462395396)) (node (lf 102266259734690) (lf 1135014320159031342) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466157489772093634) (lf 1035937876733116456) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 61029942616135) (lf 16577429564) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1243039678521819140) (lf 3440943) (lf 120959567364166) (lf 1243039678521819140)) (node (lf 106114751783085) (lf 1144037463741677664) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353743) (lf 8486367060699206123566) (lf 132506252353743) (lf 132506252353743)) (node (lf 1639370194860933164) (lf 9445363544462503018504) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 121508719730829) (lf 3539301) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526453) (lf 116561655562324) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 131955624050772) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 7674539165976971395084) (lf 8389599349) (lf 8389599349))) (node (node (lf 125906229469349) (lf 16107724952) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971869) (lf 9298023790048298139676) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 792710503654096908) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658419772) (lf 90169483231246) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131228) (lf 140747018862606) (lf 1204357)) (node (lf 15503515783) (lf 878307491057238046) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 1117024659453181980) (lf 12953575583) (lf 12953575583)) (node (lf 794705) (lf 98415686828044) (lf 794705) (lf 794705))) (node (node (lf 11611119757) (lf 3227913) (lf 8191246171619522560036) (lf 11611119757)) (node (lf 15906250925) (lf 1116999922454822970) (lf 15906250925) (lf 15906250925)) (node (lf 1679555) (lf 900815594528817196) (lf 1679555) (lf 1679555)) (node (lf 1621353597059760168) (lf 15570108467) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 101165338640520) (lf 3522875) (lf 140752387571806) (lf 101165338640520)) (node (lf 434227) (lf 810733705034629148) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 954873084245606452) (lf 14698602707) (lf 14698602707)) (node (lf 9298226494919463764140) (lf 7674638242969750470664) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 105014032031887) (lf 3359091) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845856923) (lf 131956697399396) (lf 16845856923) (lf 16845856923)) (node (lf 12839366271999406669852) (lf 138554572865660) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1040503) (lf 8191147079233580695564) (lf 1040503) (lf 1040503)))) (node (node (node (lf 303109) (lf 1153061708849987774) (lf 8560081968405024210970) (lf 303109)) (node (lf 89464347826477860678565896) (lf 1026927928699289640) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4362543153) (lf 1144024267119116318) (lf 4362543153) (lf 4362543153)) (node (lf 15772475619) (lf 12013748250) (lf 15772475619) (lf 15772475619))) (node (node (lf 927837191354310790) (lf 3178773) (lf 120958090969136) (lf 927837191354310790)) (node (lf 130304812884109) (lf 125357748936804) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472298815628) (lf 954873083708735532) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 136904835899561) (lf 1153057307581481030) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 120409073901723) (lf 3162443) (lf 999907976310145094) (lf 120409073901723)) (node (lf 9002857885867424759972) (lf 131951999778846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16376365269) (lf 9298185936127558189114) (lf 16376365269) (lf 16376365269)) (node (lf 141303419314385) (lf 8191291192222633558024) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1297089473536049180) (lf 3473789) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 35738221912093) (lf 1080956280014962716) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976811344028) (lf 1135039062794535012) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153058410315284664) (lf 140746884644876) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 10134560903) (lf 141304359002353) (lf 140747824168986) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 131952938606636) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 9297969753449839362088) (lf 581699) (lf 581699)) (node (lf 134706081112293) (lf 98417297440804) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 114361021595784) (lf 3293473) (lf 122058407919676) (lf 114361021595784)) (node (lf 855780697969049742) (lf 1008923977362178134) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 9150611975841031946284) (lf 13893165199) (lf 13893165199)) (node (lf 8255299691) (lf 1153051258992459884) (lf 8255299691) (lf 8255299691))) (node (node (lf 499741) (lf 3244381) (lf 499741) (lf 499741)) (node (lf 2023615) (lf 954858788715397166) (lf 2023615) (lf 2023615)) (node (lf 8120967253) (lf 9298185939426093072448) (lf 8120967253) (lf 8120967253)) (node (lf 2007219) (lf 78074720927756) (lf 2007219) (lf 2007219))) (node (node (lf 88253503491431971867082756) (lf 107213927677996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021045) (lf 7822230220953321111580) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 9127780360) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 8560289126291302236172) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11342520455) (lf 141303956119745) (lf 7305703376888051138596) (lf 11342520455)) (node (lf 128655344124066) (lf 109964250480692) (lf 128655344124066) (lf 128655344124066)) (node (lf 8486466157489704943750) (lf 1144024267790204968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 103366106398780) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1243039680132513796) (lf 3244337) (lf 13288456262) (lf 1243039680132513796)) (node (lf 11879702697) (lf 1135032463510175844) (lf 11879702697) (lf 11879702697)) (node (lf 15101206733) (lf 1035937877135769646) (lf 15101206733) (lf 15101206733)) (node (lf 132507057873125) (lf 7305550239107557474312) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 990895282651873420) (lf 3228009) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526441) (lf 16107765912) (lf 12953526441) (lf 12953526441)) (node (lf 14832853203) (lf 1008923977697722454) (lf 14832853203) (lf 14832853203)) (node (lf 8389566565) (lf 8707556834106585333772) (lf 8389566565) (lf 8389566565))) (node (node (lf 125906229436549) (lf 878288799225069596) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808194401632412) (lf 1008916278163537948) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 53332690051153) (lf 9395658764) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768237) (lf 9445471634152094990350) (lf 141304224768237) (lf 141304224768237)))))) (node (node (node (node (node (lf 155653) (lf 139105067049149) (lf 8560081961807954444302) (lf 155653)) (node (lf 8412526040113556504708) (lf 878307490923020316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 1080980469271134236) (lf 4362592303) (lf 4362592303)) (node (lf 794719) (lf 936825693676134412) (lf 794719) (lf 794719))) (node (node (lf 13490266249) (lf 9482770506746634698944) (lf 7305757420083579682852) (lf 13490266249)) (node (lf 33538393350157) (lf 1035935128759353396) (lf 33538393350157) (lf 33538393350157)) (node (lf 127557309112518) (lf 8265105207707556298792) (lf 127557309112518) (lf 127557309112518)) (node (lf 1108013067185963206) (lf 13959299123) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 10268893319) (lf 3391797) (lf 129756331606096) (lf 10268893319)) (node (lf 106114751766697) (lf 1144040762276560998) (lf 106114751766697) (lf 106114751766697)) (node (lf 16175079633) (lf 1080987067548958766) (lf 16175079633) (lf 16175079633)) (node (lf 132507057823917) (lf 7674539163777948139528) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 4228112411) (lf 3244397) (lf 4228112411) (lf 4228112411)) (node (lf 16711622809) (lf 1008922874964869204) (lf 16711622809) (lf 16711622809)) (node (lf 14967070875) (lf 1117015866312949856) (lf 14967070875) (lf 14967070875)) (node (lf 16712114405) (lf 90169349013516) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1597575) (lf 2089087) (lf 8560226076996030562318) (lf 1597575)) (node (lf 26940786647049) (lf 1116999920575774750) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819226783) (lf 900812295054360606) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 846775145766289422) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 43433863667727) (lf 3195149) (lf 9445669804630327558180) (lf 43433863667727)) (node (lf 15906349229) (lf 963877535526600768) (lf 15906349229) (lf 15906349229)) (node (lf 1925327) (lf 1080962878158569516) (lf 1925327) (lf 1925327)) (node (lf 128108608659657) (lf 15839158380) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 50031738740763) (lf 3350935) (lf 140753327095916) (lf 50031738740763)) (node (lf 1532083) (lf 1008892088639291420) (lf 1532083) (lf 1532083)) (node (lf 6241820755) (lf 9298167918430513791028) (lf 6241820755) (lf 6241820755)) (node (lf 13503584176538450182222) (lf 114358336749576) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 999886538786652302) (lf 3375481) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222026781) (lf 7084261378811794538524) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766869) (lf 1080987070233313366) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023655) (lf 7305757406889440149516) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1105927) (lf 70927023841345) (lf 8117414153830718210074) (lf 1105927)) (node (lf 128104447402121) (lf 1144021519011135528) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557171377) (lf 900814494748737576) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162520101) (lf 806241101328810020) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 14026924169) (lf 3326229) (lf 140749300564016) (lf 14026924169)) (node (lf 61027123601455) (lf 138551888470140) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436465167) (lf 1144024268058640428) (lf 5436465167) (lf 5436465167)) (node (lf 136904835670185) (lf 1153057308252569680) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 981886983952621714) (lf 3178833) (lf 999913473868283984) (lf 981886983952621714)) (node (lf 93696104730989123072213014) (lf 963862689435271208) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 103367511432038389123694614) (lf 1117002671636545600) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153054011597586608) (lf 8707854069482969071624) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1351843) (lf 3441023) (lf 1351843) (lf 1351843)) (node (lf 68723570810909) (lf 7822194192156302082076) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701915) (lf 1135043461646352504) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389615723) (lf 9445624755439914237964) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13355835527) (lf 141304358904033) (lf 8117504225823265783834) (lf 13355835527)) (node (lf 12550791341) (lf 878300895061114926) (lf 12550791341) (lf 12550791341)) (node (lf 1859779) (lf 1080969474959999016) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229092) (lf 16577331248) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5570256915) (lf 3309861) (lf 7674737350748855124028) (lf 5570256915)) (node (lf 35737416605737) (lf 1026943873429831776) (lf 35737416605737) (lf 35737416605737)) (node (lf 184724396580942) (lf 7084360467899201519662) (lf 184724396580942) (lf 184724396580942)) (node (lf 1925347) (lf 7305541231908302716936) (lf 1925347) (lf 1925347))) (node (node (lf 4093878285) (lf 3211615) (lf 4093878285) (lf 4093878285)) (node (lf 1515577) (lf 963872585039921210) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1135039060378615872) (lf 1794139) (lf 1794139)) (node (lf 2056403) (lf 8559928838321111941132) (lf 2056403) (lf 2056403))) (node (node (lf 88255274414894044227608580) (lf 13423017995) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557138589) (lf 1080966175619760156) (lf 106115557138589) (lf 106115557138589)) (node (lf 122610245099679) (lf 1112516660436992008) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727732019293) (lf 1062926485256241164) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 286727) (lf 141304224653533) (lf 108861181181966) (lf 286727)) (node (lf 6912548903) (lf 1026927927893983260) (lf 6912548903) (lf 6912548903)) (node (lf 4228341791) (lf 8486511165991677591580) (lf 4228341791) (lf 4228341791)) (node (lf 6510321745) (lf 999876089398845452) (lf 6510321745) (lf 6510321745))) (node (node (lf 122891) (lf 3195139) (lf 120957285662756) (lf 122891)) (node (lf 59927477723173) (lf 1144021519816441908) (lf 59927477723173) (lf 59927477723173)) (node (lf 127557309112456) (lf 9150593959243499175976) (lf 127557309112456) (lf 127557309112456)) (node (lf 1108012517094375590) (lf 14764703795) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10671546503) (lf 3359031) (lf 127558113624156) (lf 10671546503)) (node (lf 132504104607917) (lf 1135043458626453624) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 7084387492795500675124) (lf 6107603027) (lf 6107603027)) (node (lf 139104127590605) (lf 693629116787933192) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 4228112399) (lf 3162479) (lf 4228112399) (lf 4228112399)) (node (lf 94905178124558541550665754) (lf 1135023664531472468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 131956697792612) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 8191093036038052151308) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 873787397950718084) (lf 115457138711704186634747966) (lf 999877189984567310) (lf 873787397950718084)) (node (lf 57727649128457) (lf 878300894658461736) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356260913) (lf 9371720695450234617886) (lf 35738356260913) (lf 35738356260913)) (node (lf 1153045214564942032) (lf 16577052686) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9961593105864873598986) (lf 3326221) (lf 8707863092075386617892) (lf 9961593105864873598986)) (node (lf 130304007577765) (lf 131954483134528) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053962173398220994) (lf 900825490133614636) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 136904835915977) (lf 2023534) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 85232590957988797898440714) (lf 3547567) (lf 8707800060372300988486) (lf 85232590957988797898440714)) (node (lf 3825639461) (lf 1144000077460652060) (lf 3825639461) (lf 3825639461)) (node (lf 761941) (lf 1080969476167958586) (lf 761941) (lf 761941)) (node (lf 13503584176538181550126) (lf 129751499767816) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 4362330141) (lf 3473785) (lf 4362330141) (lf 4362330141)) (node (lf 68723570860085) (lf 1080950782456741916) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928797) (lf 9298185957018279116896) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034793) (lf 108861046964236) (lf 8658034793) (lf 8658034793)))) (node (node (node (lf 4764803079) (lf 70926889590881) (lf 108861986488346) (lf 4764803079)) (node (lf 101716168319113) (lf 878307491996762156) (lf 101716168319113) (lf 101716168319113)) (node (lf 869299194305118384) (lf 900815594260381736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134604257418583777378) (lf 11006828580) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 14027202701) (lf 3277083) (lf 8560280138883256778800) (lf 14027202701)) (node (lf 11142328850567662002214) (lf 1026937276360065108) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 8265105209906579554348) (lf 7449862223) (lf 7449862223)) (node (lf 9150634525732254580904) (lf 1062971569863491678) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 4093878299) (lf 3293521) (lf 9445732885811436437596) (lf 4093878299)) (node (lf 1515671) (lf 1116985076766146600) (lf 1515671) (lf 1515671)) (node (lf 1108007568553951430) (lf 1080980471687053376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818463007429755056) (lf 9445732839631948070920) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1351717) (lf 107213926793227) (lf 1351717) (lf 1351717)) (node (lf 95509714830349899516968988) (lf 9371720694350722990108) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 69825364451415) (lf 806221308240166920) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523833403) (lf 8707800028486463782924) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122313) (lf 141304224751841) (lf 990876587799576602) (lf 1122313)) (node (lf 15772115117) (lf 1035935128356700206) (lf 15772115117) (lf 15772115117)) (node (lf 12027736546106338197510) (lf 954873083440300072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008067021611172) (lf 12616958003) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 945853788618670227) (lf 3522857) (lf 8560280145480326545468) (lf 945853788618670227)) (node (lf 1369129474381430824) (lf 131956429316192) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 22549364817) (lf 9150422825756193669166) (lf 22549364817) (lf 22549364817)) (node (lf 68726792478765) (lf 8559919828922833928200) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 103914386186381) (lf 3375461) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543145) (lf 954868684320047168) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 9372081002112122585152) (lf 6241869851) (lf 6241869851)) (node (lf 1728691) (lf 6936669403027247153164) (lf 1728691) (lf 1728691))) (node (node (lf 99517413531813) (lf 123158389784672) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472861) (lf 8265006121918684200988) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699514015) (lf 1112467182681440268) (lf 140202699514015) (lf 140202699514015)) (node (lf 68727329366109) (lf 84671925010446) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 548883) (lf 139104664527037) (lf 127552879132686) (lf 548883)) (node (lf 15503532199) (lf 1135014318951071772) (lf 15503532199) (lf 15503532199)) (node (lf 8523341855) (lf 9371954881531346681884) (lf 8523341855) (lf 8523341855)) (node (lf 6510321745) (lf 1112516660705427468) (lf 6510321745) (lf 6510321745))) (node (node (lf 1206988890263601156) (lf 3383707) (lf 11006754852) (lf 1206988890263601156)) (node (lf 11879686309) (lf 1026927929907249210) (lf 11879686309) (lf 11879686309)) (node (lf 876635) (lf 1144046258022760488) (lf 876635) (lf 876635)) (node (lf 66527500754985) (lf 14898937907) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 101165338640520) (lf 3359035) (lf 127558247841886) (lf 101165338640520)) (node (lf 16174686377) (lf 756690509506084892) (lf 16174686377) (lf 16174686377)) (node (lf 14430150867) (lf 9150449850652492824628) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 7674584199774221926408) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86441664369572064459407374) (lf 3309935) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16845873339) (lf 131956428963936) (lf 16845873339) (lf 16845873339)) (node (lf 68725987057693) (lf 1117019164847833190) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 96766418878476) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483101701) (lf 1153061709118619870) (lf 738675008666370074) (lf 2483101701)) (node (lf 89464347790445215167578120) (lf 954870334661230632) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 4362575921) (lf 963880282023968798) (lf 4362575921) (lf 4362575921)) (node (lf 6778806307) (lf 1153019920428040206) (lf 6778806307) (lf 6778806307))) (node (node (lf 11745353871) (lf 3260687) (lf 8707709976285125509168) (lf 11745353871)) (node (lf 103915460010125) (lf 116561655914580) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906611405) (lf 9150449846254446313516) (lf 15906611405) (lf 15906611405)) (node (lf 132506789388489) (lf 1044943977214443590) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 102814874558611) (lf 3260743) (lf 8560280150977884684358) (lf 102814874558611)) (node (lf 134702591025317) (lf 109961767223326) (lf 134702591025317) (lf 134702591025317)) (node (lf 134155184283858) (lf 1144024268998164538) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419347153) (lf 8191246156226359771144) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 158333969612828) (lf 3375485) (lf 158333969612828) (lf 158333969612828)) (node (lf 35738221977645) (lf 900812294920142876) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053717661) (lf 9298276029010826690656) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956185273) (lf 127552744914956) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4764917767) (lf 14167680482238421270592) (lf 127553684439066) (lf 4764917767)) (node (lf 128104984289417) (lf 1026927928967725100) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620231119024) (lf 6862999535715749363752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307766132963) (lf 990890335318802468) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 936845489046913160) (lf 3211553) (lf 108864268189756) (lf 936845489046913160)) (node (lf 11879702671) (lf 1135023667417153620) (lf 11879702671) (lf 11879702671)) (node (lf 14966989007) (lf 9371954890327439704108) (lf 14966989007) (lf 14966989007)) (node (lf 7449976939) (lf 1153049059969204328) (lf 7449976939) (lf 7449976939))) (node (node (lf 6241361947) (lf 3227993) (lf 1153043558988365918) (lf 6241361947)) (node (lf 1466519) (lf 1008900884732313644) (lf 1466519) (lf 1466519)) (node (lf 6510272597) (lf 9298167925027583557696) (lf 6510272597) (lf 6510272597)) (node (lf 2056437) (lf 6051171644292049518604) (lf 2056437) (lf 2056437))) (node (node (lf 55528894308389) (lf 107212853936156) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472891) (lf 6862999529118679597084) (lf 139101174472891) (lf 139101174472891)) (node (lf 105784551419033653416149022) (lf 846775145363636232) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 8560280119092047478796) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1188972292462395396) (lf 141304224555201) (lf 1153006175593021466) (lf 1188972292462395396)) (node (lf 128654538801314) (lf 1144021519413788718) (lf 128654538801314) (lf 128654538801314)) (node (lf 7896134315035445444742) (lf 131954818482216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 990895284127760444) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1243039680132513810) (lf 3457327) (lf 122059079008326) (lf 1243039680132513810)) (node (lf 11879702701) (lf 1035953271707844708) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 9298023799943902789678) (lf 15101206735) (lf 15101206735)) (node (lf 1639378441399517228) (lf 5682236760618164142088) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 103364630364300) (lf 3359079) (lf 103364630364300) (lf 103364630364300)) (node (lf 12416622761) (lf 117661167190102) (lf 12416622761) (lf 12416622761)) (node (lf 6107586587) (lf 1117009269243183188) (lf 6107586587) (lf 6107586587)) (node (lf 8121131109) (lf 8117261023746805940236) (lf 8121131109) (lf 8121131109))) (node (node (lf 125905424130181) (lf 136352529318008) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100905906333) (lf 9371810766343270563868) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371950412022486253726) (lf 792710508217499660) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658288700) (lf 7305649321597894688782) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1335429) (lf 9445872513900345131196) (lf 8707754993589701623822) (lf 1335429)) (node (lf 8486285992611741450374) (lf 109964250300446) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 9298275991627431346204) (lf 17114341567) (lf 17114341567)) (node (lf 1056865) (lf 76973800800268) (lf 1056865) (lf 1056865))) (node (node (lf 13758603405) (lf 3260681) (lf 891802893555384356) (lf 13758603405)) (node (lf 12684992677) (lf 1135014320964337722) (lf 12684992677) (lf 12684992677)) (node (lf 1794253) (lf 8412499018511429255212) (lf 1794253) (lf 1794253)) (node (lf 1621361843598311464) (lf 15570722920) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 101165338640520) (lf 3195197) (lf 129757942218856) (lf 101165338640520)) (node (lf 483379) (lf 864776900563173404) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 1008916279774150708) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 8707655911099364409352) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122606218076303) (lf 3391859) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029082) (lf 131956831617126) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861148) (lf 139654084493438) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974951) (lf 8560081960708442816524) (lf 974951) (lf 974951)))) (node (node (node (lf 9463472261) (lf 1148555360443547838) (lf 8707655920994969059354) (lf 9463472261)) (node (lf 97318121824421) (lf 1035935127954047016) (lf 97318121824421) (lf 97318121824421)) (node (lf 8657575985) (lf 8412724190796216795166) (lf 8657575985) (lf 8657575985)) (node (lf 15504007331) (lf 16577151002) (lf 15504007331) (lf 15504007331))) (node (node (lf 9597722761) (lf 3195157) (lf 122057602613296) (lf 9597722761)) (node (lf 8707709976289488437388) (lf 126457260564582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1026930677746794540) (lf 1695823) (lf 1695823)) (node (lf 128108474212521) (lf 1112511167710609488) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 837756402579759250) (lf 3195211) (lf 1062958371093446726) (lf 837756402579759250)) (node (lf 1098981675520925874) (lf 1134993977717522462) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1761367) (lf 954873085050912832) (lf 1761367) (lf 1761367)) (node (lf 141303419314353) (lf 8560226073697495678984) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 158336117375006) (lf 3539325) (lf 158336117375006) (lf 158336117375006)) (node (lf 68723839311917) (lf 6420241642551826022428) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811278492) (lf 9298276031209849946212) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1121531563521933496) (lf 7674737324360576057356) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11208302727) (lf 141304359002337) (lf 7674737332057157451802) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 131954482970668) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 680003) (lf 7084387486198430908456) (lf 680003) (lf 680003)) (node (lf 130307766132901) (lf 1153019921904435236) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1204243) (lf 3326241) (lf 127555966140476) (lf 1204243)) (node (lf 1450033) (lf 1026938375871692886) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 9371972904725949218860) (lf 14966972559) (lf 14966972559)) (node (lf 13355992209000642732130) (lf 140749501890670) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 761885) (lf 3277149) (lf 761885) (lf 761885)) (node (lf 1368215) (lf 864790094702706740) (lf 1368215) (lf 1368215)) (node (lf 189122443133012) (lf 1080990367291850816) (lf 189122443133012) (lf 189122443133012)) (node (lf 2056439) (lf 7305550241306580729868) (lf 2056439) (lf 2056439))) (node (node (lf 88255274414894044227608610) (lf 107214061895726) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 103916399599773) (lf 8264952078723155656732) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025162911) (lf 16577003528) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846119099) (lf 8707863078881247084556) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 10268778629) (lf 141303419248833) (lf 7674638258362913259556) (lf 10268778629)) (node (lf 1417261) (lf 954870335466537012) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 7896161319033439420456) (lf 128107132035271) (lf 128107132035271)) (node (lf 108203214755541699262988326) (lf 13288128563) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1237015) (lf 3260721) (lf 140750776959046) (lf 1237015)) (node (lf 132503030849705) (lf 1144039662764933220) (lf 132503030849705) (lf 132503030849705)) (node (lf 16174948557) (lf 131954818531374) (lf 16174948557) (lf 16174948557)) (node (lf 139104396091627) (lf 7674485120582419595272) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 990895282651873420) (lf 3309929) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526425) (lf 136352864862328) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 1035945575461994582) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 693631315811188748) (lf 8389566517) (lf 8389566517))) (node (node (lf 6641602578041397330052) (lf 878294296783290396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298010295745849426076) (lf 131954818383900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010329693) (lf 12013633548) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768221) (lf 96766553096206) (lf 141304224768221) (lf 141304224768221)))))) (node (node (node (node (node (lf 286725) (lf 141304224719085) (lf 103363622961166) (lf 286725)) (node (lf 8412526040113757855876) (lf 109964250284060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592287) (lf 8265105201110486532124) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329681) (lf 936847138179645452) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 110512261243017) (lf 9482770504547611443392) (lf 8707709969688055742500) (lf 110512261243017)) (node (lf 59927477755949) (lf 131954483036212) (lf 59927477755949) (lf 59927477755949)) (node (lf 114362699792520) (lf 9150548923247225389096) (lf 114362699792520) (lf 114362699792520)) (node (lf 1108013067185963174) (lf 13960110160) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 14429659287) (lf 3424565) (lf 13959544912) (lf 14429659287)) (node (lf 11879686313) (lf 136355549569144) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609906966728) (lf 9150620984139798331438) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 139104396091597) (lf 8191047997842755108872) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6375596059) (lf 3260781) (lf 6375596059) (lf 6375596059)) (node (lf 9150449853405299277976) (lf 1026937273474383956) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14698569883) (lf 1135030264822464608) (lf 14698569883) (lf 14698569883)) (node (lf 16712114389) (lf 7305649320498383061004) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1335443) (lf 70927023825007) (lf 8560280120191559106574) (lf 1335443)) (node (lf 57727649128485) (lf 1135014319085289502) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325167) (lf 7895981169550786134046) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474257) (lf 9529876494) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9961448981879698046982) (lf 3244301) (lf 8191345250811324891172) (lf 9961448981879698046982)) (node (lf 15906218125) (lf 1008913531800387648) (lf 15906218125) (lf 15906218125)) (node (lf 1794243) (lf 9297969755648862617644) (lf 1794243) (lf 1794243)) (node (lf 136905372803303) (lf 15838666860) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 85231410240267290920763402) (lf 3375425) (lf 17180917870) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 1026906487148806172) (lf 1466531) (lf 1466531)) (node (lf 696403) (lf 1080989266974900276) (lf 696403) (lf 696403)) (node (lf 13503584176538450182190) (lf 120955406614536) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 999903581552459926) (lf 3408249) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723839311931) (lf 7822131141761518780444) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733455517) (lf 1080990368768245846) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023639) (lf 8117414146134136815628) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1006706695) (lf 70927023808609) (lf 8560136011600552755226) (lf 1006706695)) (node (lf 101716705222821) (lf 878297596391964716) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728441) (lf 8412490009113151242280) (lf 141300197728441) (lf 141300197728441)) (node (lf 64328745951333) (lf 846775147242684452) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 14027202703) (lf 3162395) (lf 891809490625151024) (lf 14027202703)) (node (lf 61026184060943) (lf 139651400097918) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 8265096202707324796972) (lf 6375989319) (lf 6375989319)) (node (lf 9150666052579048063176) (lf 999920075568562268) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1286173) (lf 3211601) (lf 9445732879214366670928) (lf 1286173)) (node (lf 1515699) (lf 1008898685709058088) (lf 1515699) (lf 1515699)) (node (lf 122609976631495) (lf 1135017070146060352) (lf 122609976631495) (lf 122609976631495)) (node (lf 1085497268139327664) (lf 990866692194926600) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15235063971) (lf 3473791) (lf 15235063971) (lf 15235063971)) (node (lf 95507501207548606221221916) (lf 8264916049926136627228) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69825498701911) (lf 1144050660901109880) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615707) (lf 8117504218126684389388) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13355901063) (lf 141304358904001) (lf 8191291202118238208026) (lf 13355901063)) (node (lf 15772016813) (lf 878307492130979886) (lf 15772016813) (lf 15772016813)) (node (lf 1630279) (lf 9150449844055423057960) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040484) (lf 1112503468981616688) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 10403111059) (lf 3375401) (lf 8191246184813662093372) (lf 10403111059)) (node (lf 11215908654132681343016) (lf 1035951072684589152) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 22549241934) (lf 9150395804158429397038) (lf 22549241934) (lf 22549241934)) (node (lf 2056427) (lf 7674476113383164837896) (lf 2056427) (lf 2056427))) (node (node (lf 6241361933) (lf 3277151) (lf 6241361933) (lf 6241361933)) (node (lf 4362543157) (lf 1008908581313708090) (lf 4362543157) (lf 4362543157)) (node (lf 6376104027) (lf 1144046259633373248) (lf 6376104027) (lf 6376104027)) (node (lf 2056371) (lf 8707502790911056789516) (lf 2056371) (lf 2056371))) (node (node (lf 95119098552483) (lf 13423370392) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472885) (lf 9297996768450533867548) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699612319) (lf 1062947927477813256) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492573) (lf 9445795892225754628108) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 548871) (lf 141304224653501) (lf 114358739402766) (lf 548871)) (node (lf 6912598055) (lf 1035935127148740636) (lf 6912598055) (lf 6912598055)) (node (lf 8523341883) (lf 1080987066340999196) (lf 8523341883) (lf 8523341883)) (node (lf 8657838173) (lf 999897532962947084) (lf 8657838173) (lf 8657838173))) (node (node (lf 221195) (lf 3318163) (lf 122056797306916) (lf 221195)) (node (lf 59926403915789) (lf 878307492936286266) (lf 59926403915789) (lf 59926403915789)) (node (lf 745551) (lf 9298167911833444024360) (lf 745551) (lf 745551)) (node (lf 1908841) (lf 14765416540) (lf 1908841) (lf 1908841))) (node (node (lf 14429708439) (lf 3408183) (lf 129757136912476) (lf 14429708439)) (node (lf 16174686381) (lf 1144050657881211000) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 8264979113515059462196) (lf 6107619411) (lf 6107619411)) (node (lf 139104127590573) (lf 6493992579054663139336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6375596047) (lf 3211631) (lf 6375596047) (lf 6375596047)) (node (lf 11585104751532957909018) (lf 1144030863786229844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718605853) (lf 1117018065336205412) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549813) (lf 8707601870102859120652) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1089541) (lf 115457138711704186634616894) (lf 9445732842930482954254) (lf 1089541)) (node (lf 57728185999369) (lf 878304193193394216) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592305) (lf 8265006123018195828766) (lf 4362592305) (lf 4362592305)) (node (lf 140752589668560) (lf 936847138313863182) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 81605370723245044522893318) (lf 3162383) (lf 999889284612472868) (lf 81605370723245044522893318)) (node (lf 103915728511117) (lf 1116999922857476160) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832771277) (lf 8265006130714777223212) (lf 14832771277) (lf 14832771277)) (node (lf 136904835915945) (lf 17181335680) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 87421711769747) (lf 3162439) (lf 936857581526843462) (lf 87421711769747)) (node (lf 4094074917) (lf 756691609017712670) (lf 4094074917) (lf 4094074917)) (node (lf 7852499029) (lf 9150449853951027707962) (lf 7852499029) (lf 7852499029)) (node (lf 141303419347177) (lf 9127706632) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6509813789) (lf 3539321) (lf 6509813789) (lf 6509813789)) (node (lf 33539064438813) (lf 9371657643955939688476) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218701) (lf 1117024664016584800) (lf 139103322218701) (lf 139103322218701)) (node (lf 8121032761) (lf 114358605185036) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1543626759) (lf 70926889590849) (lf 114359544709146) (lf 1543626759)) (node (lf 128105521160357) (lf 109964250415148) (lf 128105521160357) (lf 128105521160357)) (node (lf 9445602264933595545776) (lf 8412499016312405999656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134568226422340206628) (lf 16577232932) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 14027202697) (lf 3326235) (lf 8707854091473201627184) (lf 14027202697)) (node (lf 11142328850567594819598) (lf 1035944475614822484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6375989263) (lf 9371909854331165917228) (lf 6375989263) (lf 6375989263)) (node (lf 9150666052579047833768) (lf 122057804071006) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6241361947) (lf 3342673) (lf 1044956067211837532) (lf 6241361947)) (node (lf 2023609) (lf 864785696656195628) (lf 2023609) (lf 2023609)) (node (lf 1108007568553951382) (lf 8412724209487914467392) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958563) (lf 1062924286232985608) (lf 958563) (lf 958563))) (node (node (lf 55528088969251) (lf 107215269134347) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557187765) (lf 7822203199355556839452) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451359) (lf 1112466082901360648) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114833147) (lf 936825695689637900) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1188972292462395396) (lf 141304224751809) (lf 999883787054333978) (lf 1188972292462395396)) (node (lf 15772115119) (lf 131954482987054) (lf 15772115119) (lf 15772115119)) (node (lf 127008023060679) (lf 1008916278968844328) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 12617932860) (lf 1892455) (lf 1892455))) (node (node (lf 5704687645) (lf 3457325) (lf 990895279497248828) (lf 5704687645)) (node (lf 1369129474381414440) (lf 1117015865977405536) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 132505178595529) (lf 9297996778346138517550) (lf 132505178595529) (lf 132505178595529)) (node (lf 68726792429613) (lf 8707493781512778776584) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 121506572230797) (lf 3391845) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120705081) (lf 1008911879848591424) (lf 8120705081) (lf 8120705081)) (node (lf 6376087635) (lf 1008922878186094676) (lf 6376087635) (lf 6376087635)) (node (lf 9224480056518695862450) (lf 84671790792716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95119098552453) (lf 126456924668006) (lf 95119098552453) (lf 95119098552453)) (node (lf 103915996946589) (lf 1080969474154692636) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194702) (lf 806229005090111500) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 7674539167076483022862) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664395965) (lf 129751902421006) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1144021518205829148) (lf 15503515811) (lf 15503515811)) (node (lf 12953575611) (lf 1080989265364287516) (lf 12953575611) (lf 12953575611)) (node (lf 8657838173) (lf 1062947927746248716) (lf 8657838173) (lf 8657838173))) (node (node (lf 1206988891270258698) (lf 3178761) (lf 140748495257636) (lf 1206988891270258698)) (node (lf 12685025453) (lf 1035935129162006586) (lf 12685025453) (lf 12685025453)) (node (lf 12175328519692063621130) (lf 9298275998224501112872) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 66527500738601) (lf 14899634270) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10268885128) (lf 3391803) (lf 129757271130206) (lf 10268885128)) (node (lf 16174817457) (lf 774704908015599644) (lf 16174817457) (lf 16174817457)) (node (lf 14698586323) (lf 9298023803242437673012) (lf 14698586323) (lf 14698586323)) (node (lf 8855504637150434525356) (lf 8707601867903835865096) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421577519247) (lf 3342703) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001394393243) (lf 1117015863091724384) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 1144040762612105318) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298276040562678857908) (lf 7305703363693911605260) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 106501) (lf 1153061709118619838) (lf 96767358402586) (lf 106501)) (node (lf 89464347826474012186542088) (lf 963877533915988008) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 70922862567473) (lf 1008916278297755678) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504023779) (lf 806234503587856410) (lf 15504023779) (lf 15504023779))) (node (node (lf 13892837519) (lf 3293455) (lf 108863462883376) (lf 13892837519)) (node (lf 130304812884133) (lf 117661167542358) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738445) (lf 9298023798844391161900) (lf 14832738445) (lf 14832738445)) (node (lf 132506789388457) (lf 1062958375723958342) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 120409073885339) (lf 3293511) (lf 990900777055387718) (lf 120409073885339)) (node (lf 134702859460773) (lf 954849992622374942) (lf 134702859460773) (lf 134702859460773)) (node (lf 16376307922) (lf 1080987068354265146) (lf 16376307922) (lf 16376307922)) (node (lf 141303419347121) (lf 8707754990291166740488) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 158336117096476) (lf 3391869) (lf 158336117096476) (lf 158336117096476)) (node (lf 35738221977629) (lf 7822176177757792567324) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811344076) (lf 9372063005305799114848) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315284712) (lf 129751768203276) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4765048839) (lf 14167680482238152835136) (lf 129752707727386) (lf 4765048839)) (node (lf 128105521160329) (lf 1035935128222482476) (lf 128105521160329) (lf 128105521160329)) (node (lf 1153027620096901296) (lf 7084360464600666636328) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 128108474425509) (lf 999889283538378788) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 114361021612172) (lf 3244321) (lf 114361826410556) (lf 114361021612172)) (node (lf 11745419407) (lf 1144030866671910996) (lf 11745419407) (lf 11745419407)) (node (lf 14027448463) (lf 8486529189186280128556) (lf 14027448463) (lf 14027448463)) (node (lf 8255283307) (lf 129754385465452) (lf 8255283307) (lf 8255283307))) (node (node (lf 51129237069837) (lf 3178845) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564839) (lf 131952939302956) (lf 1564839) (lf 1564839)) (node (lf 8120885333) (lf 9371954901322555981888) (lf 8120885333) (lf 8120885333)) (node (lf 2007267) (lf 6493893502061884063756) (lf 2007267) (lf 2007267))) (node (node (lf 55528088969221) (lf 107212988153886) (lf 55528088969221) (lf 55528088969221)) (node (lf 103916399665325) (lf 7084360458003596869660) (lf 103916399665325) (lf 103916399665325)) (node (lf 105785658228184424664121374) (lf 9127223304) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 8707854071681992327180) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 145138219294724) (lf 141303956250849) (lf 6936768495413189017636) (lf 145138219294724)) (node (lf 128655344124076) (lf 878304193998700596) (lf 128655344124076) (lf 128655344124076)) (node (lf 8486430125394151096454) (lf 1117002670025932840) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808365639) (lf 1112510066856788028) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1243039680132431876) (lf 3178801) (lf 127556637229126) (lf 1243039680132431876)) (node (lf 132503030849709) (lf 131956697751652) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948559) (lf 1008916279371497518) (lf 16174948559) (lf 16174948559)) (node (lf 13429788191944845590572) (lf 6051171642093026263048) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 120956816408716) (lf 3408231) (lf 120956816408716) (lf 120956816408716)) (node (lf 12416622745) (lf 123158725328992) (lf 12416622745) (lf 12416622745)) (node (lf 8255135771) (lf 1135023667752697940) (lf 8255135771) (lf 8255135771)) (node (lf 8121131093) (lf 8191048000041778364428) (lf 8121131093) (lf 8121131093))) (node (node (lf 99517413499013) (lf 138551552573564) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808194401697964) (lf 954873082634993692) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 1112485874379390988) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 8117306060842591354894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597573) (lf 9445872513900345000124) (lf 891790798927478798) (lf 1597573)) (node (lf 1384489) (lf 954870333990141982) (lf 1384489) (lf 1384489)) (node (lf 12819325103) (lf 9372062967922403770396) (lf 12819325103) (lf 12819325103)) (node (lf 8657838161) (lf 135799082172428) (lf 8657838161) (lf 8657838161))) (node (node (lf 13758734477) (lf 3293449) (lf 8117504231320823922724) (lf 13758734477)) (node (lf 11611185293) (lf 1144021520219095098) (lf 11611185293) (lf 11611185293)) (node (lf 1925325) (lf 6862999537914772619308) (lf 1925325) (lf 1925325)) (node (lf 1621361843598295080) (lf 15570231400) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 12349284488) (lf 3277117) (lf 15570157672) (lf 12349284488)) (node (lf 417827) (lf 109961633005596) (lf 417827) (lf 417827)) (node (lf 14698569875) (lf 131954818580532) (lf 14698569875) (lf 14698569875)) (node (lf 69826438324271) (lf 103363220307976) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 122606218043535) (lf 3424627) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 136355549216888) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441811996) (lf 1144050658216755320) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974935) (lf 8707655913298387664908) (lf 974935) (lf 974935)))) (node (node (node (lf 11074084997) (lf 2105473) (lf 792718204194914330) (lf 11074084997)) (node (lf 92919941079177) (lf 131954482937896) (lf 92919941079177) (lf 92919941079177)) (node (lf 96718788228421268288241712) (lf 1080987066475216926) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8634112179769926238370) (lf 1112503467505221658) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879440525) (lf 3227925) (lf 127555160834096) (lf 11879440525)) (node (lf 1433647) (lf 16107765771) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1035937877001551916) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803273) (lf 1044949474772582480) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 981871590655615122) (lf 3244363) (lf 8191345275000580702288) (lf 981871590655615122)) (node (lf 1098979476296319140) (lf 774711505085366312) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5839151175) (lf 963880284305670208) (lf 5839151175) (lf 5839151175)) (node (lf 132506789224625) (lf 8707800026287440527368) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 158336117375004) (lf 3359103) (lf 158336117375004) (lf 158336117375004)) (node (lf 68723839311901) (lf 6641602571436743295004) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298154428528259072156) (lf 9372063007504822370404) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315186360) (lf 8191246158425383026700) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 13355786375) (lf 141304359002305) (lf 8191246166121964421146) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 1116999921515298860) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 811075) (lf 9297996775047603634216) (lf 811075) (lf 811075)) (node (lf 134705812644005) (lf 11811577904) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 188435) (lf 3195173) (lf 129754989428796) (lf 188435)) (node (lf 26941189365801) (lf 1035945575126450262) (lf 26941189365801) (lf 26941189365801)) (node (lf 999913480378695822) (lf 1117024660526923820) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 15906726115) (lf 5239505895649074839560) (lf 15906726115) (lf 15906726115))) (node (node (lf 4093878285) (lf 3293533) (lf 4093878285) (lf 4093878285)) (node (lf 2023591) (lf 109963243618356) (lf 2023591) (lf 2023591)) (node (lf 1549304248956272724) (lf 9298194946625347829824) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023635) (lf 7674485122781442850828) (lf 2023635) (lf 2023635))) (node (node (lf 88255274378863047984037892) (lf 107214464548916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021037) (lf 1080962877084827676) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025097375) (lf 936847137911209992) (lf 123710025097375) (lf 123710025097375)) (node (lf 9372081034554964132026) (lf 999876090472939532) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11342520453) (lf 9482770506747171700960) (lf 8117360116132747804708) (lf 11342520453)) (node (lf 33538393350181) (lf 963877534721294388) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 8265096200508301541416) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108608643271) (lf 13289021510) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5838725143) (lf 3309873) (lf 120960238452816) (lf 5838725143)) (node (lf 12953460911) (lf 131956831969382) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353737) (lf 1117002670428586030) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127639781) (lf 8707502788712033533960) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 120958896808076) (lf 3441003) (lf 120958896808076) (lf 120958896808076)) (node (lf 16711688377) (lf 138551888117884) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 1144031966519083094) (lf 14832853147) (lf 14832853147)) (node (lf 7852564533) (lf 9445426597056309575692) (lf 7852564533) (lf 7852564533))) (node (node (lf 8412526040113757855906) (lf 878296495806578716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808193998979228) (lf 1117002669220626460) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338141) (lf 9396215820) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768189) (lf 7305703364793423233038) (lf 141304224768189) (lf 141304224768189)))))) (node (node (node (node (node (lf 90119) (lf 141304224719069) (lf 7305757407988951777294) (lf 90119)) (node (lf 1368103) (lf 954870333855924252) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 9371909845535072895004) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 936825696293617676) (lf 6510338129) (lf 6510338129))) (node (node (lf 7379454317793297612932) (lf 9482761497348356702400) (lf 108862657576996) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 1116999922052169780) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747592) (lf 8486511172588747358248) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076843046387410583718) (lf 13959618640) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10671546515) (lf 3473717) (lf 140751448047696) (lf 10671546515)) (node (lf 132503030833321) (lf 138554572824700) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 9298194936729743179822) (lf 1728595) (lf 1728595)) (node (lf 139104396091565) (lf 8559982879317617229832) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080563215) (lf 3309933) (lf 2080563215) (lf 2080563215)) (node (lf 1531963) (lf 131955623657556) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 1144037464077221984) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 7674584201973245181964) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597587) (lf 70927023726687) (lf 8707854072781503954958) (lf 1597587)) (node (lf 57728185999397) (lf 878296496611885096) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325151) (lf 8264916051025648255006) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095056) (lf 12013649934) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9961593097067773902854) (lf 3260685) (lf 8707854084876131860516) (lf 9961593097067773902854)) (node (lf 103915728511141) (lf 1026927930309902400) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925315) (lf 7084387488397454164012) (lf 1925315) (lf 1925315)) (node (lf 132506789404873) (lf 16577822828) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 85232590831888008332066826) (lf 3440961) (lf 8117504250012521594950) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 131951865561116) (lf 1466515) (lf 1466515)) (node (lf 6241820755) (lf 9298185932829023305780) (lf 6241820755) (lf 6241820755)) (node (lf 13503516619794991923246) (lf 122054918258696) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 999903581552459918) (lf 3424633) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064504365) (lf 7895918118056491204636) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766813) (lf 1080989269927690336) (lf 139103053766813) (lf 139103053766813)) (node (lf 2039929) (lf 8560136003903971360780) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1543577607) (lf 70927023808577) (lf 8707709964190497603610) (lf 1543577607)) (node (lf 97318121808009) (lf 878300894926897196) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728433) (lf 6641611585233067819048) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930430971941) (lf 11006271524) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11879424137) (lf 3195163) (lf 8560226095687728234544) (lf 11879424137)) (node (lf 61027123585039) (lf 963886881576763476) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731143) (lf 8412670155297269645356) (lf 7449731143) (lf 7449731143)) (node (lf 9150666052579048063144) (lf 1044956071842349148) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 237595) (lf 3244369) (lf 9445777915210640457808) (lf 237595)) (node (lf 1564857) (lf 1026913084218572840) (lf 1564857) (lf 1564857)) (node (lf 122609976631447) (lf 1144024269400817728) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153054011597390000) (lf 8707863076682223829000) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1368227) (lf 3539327) (lf 1368227) (lf 1368227)) (node (lf 95509714830349899919687708) (lf 1080958479038251036) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332690001951) (lf 1144052859924365436) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615675) (lf 8191291194421656813580) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13356032135) (lf 141304358772929) (lf 8560226083593100328986) (lf 13356032135)) (node (lf 12550774947) (lf 109964250431534) (lf 12550774947) (lf 12550774947)) (node (lf 12027736550504854511682) (lf 9298023796645367906344) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1099005867797004452) (lf 1062947930162167856) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 14161207443) (lf 3408169) (lf 8707755018878469062716) (lf 14161207443)) (node (lf 1369121227842879528) (lf 131956428505099) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 184724396580942) (lf 9297969756748374245422) (lf 184724396580942) (lf 184724396580942)) (node (lf 1941613) (lf 8117197971152999383048) (lf 1941613) (lf 1941613))) (node (node (lf 6241624093) (lf 3318163) (lf 6241624093) (lf 6241624093)) (node (lf 3825639465) (lf 1116994972370796602) (lf 3825639465) (lf 3825639465)) (node (lf 6241869907) (lf 9298276011418640646208) (lf 6241869907) (lf 6241869907)) (node (lf 1859795) (lf 639588120282644492) (lf 1859795) (lf 1859795))) (node (node (lf 99517413499043) (lf 116561320018004) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557073053) (lf 900825489059872796) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699579599) (lf 98415418392584) (lf 140202699579599) (lf 140202699579599)) (node (lf 70926889492541) (lf 1152998479011627020) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 155659) (lf 141304224522429) (lf 120955809267726) (lf 155659)) (node (lf 11342766243) (lf 131954482839580) (lf 11342766243) (lf 11342766243)) (node (lf 4228243487) (lf 9150593952646429409308) (lf 4228243487) (lf 4228243487)) (node (lf 794717) (lf 999876091076919308) (lf 794717) (lf 794717))) (node (node (lf 1155085) (lf 3416479) (lf 127554355527716) (lf 1155085)) (node (lf 59927477723149) (lf 954870335869190202) (lf 59927477723149) (lf 59927477723149)) (node (lf 876623) (lf 9371954888128416448552) (lf 876623) (lf 876623)) (node (lf 66527500755045) (lf 14764925020) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14429642887) (lf 3424567) (lf 14764851292) (lf 14429642887)) (node (lf 12953460905) (lf 1144052856904466556) (lf 12953460905) (lf 12953460905)) (node (lf 6107586579) (lf 9297996781644673400884) (lf 6107586579) (lf 6107586579)) (node (lf 139104127393965) (lf 6936714436824497684488) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6375858207) (lf 3260783) (lf 6375858207) (lf 6375858207)) (node (lf 12819341499) (lf 1008923974476496982) (lf 12819341499) (lf 12819341499)) (node (lf 68725987057749) (lf 1144039663100477540) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 738667312084975628) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 872488965) (lf 141304358985951) (lf 90170288537626) (lf 872488965)) (node (lf 89462576903014139050622984) (lf 878307491728326696) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738222010417) (lf 1080969474288910366) (lf 35738222010417) (lf 35738222010417)) (node (lf 140752589652176) (lf 1044933529370951694) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 10671480967) (lf 3211535) (lf 1062939679395774500) (lf 10671480967)) (node (lf 130304812916909) (lf 1135014321366990912) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906513101) (lf 8412580083304722071596) (lf 15906513101) (lf 15906513101)) (node (lf 128108608430249) (lf 17181892736) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 102815008792731) (lf 3211591) (lf 9445669823322025230406) (lf 102815008792731)) (node (lf 93091568025198314593337380) (lf 774706007527227422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155184283858) (lf 9298023806540972556346) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507057856721) (lf 140746616209416) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6510092319) (lf 3187075) (lf 6510092319) (lf 6510092319)) (node (lf 68723570860077) (lf 6346436651858344083484) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 1135039062526099552) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943288) (lf 120955675049996) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2617368583) (lf 70926889394241) (lf 120956614574106) (lf 2617368583)) (node (lf 128104447385737) (lf 1008900880973979692) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231151800) (lf 9150368779262130241576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13134604255219359170596) (lf 891811143516471332) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 96766553849992) (lf 3408159) (lf 990888682427482160) (lf 96766553849992)) (node (lf 11879702695) (lf 131955624009812) (lf 11879702695) (lf 11879702695)) (node (lf 7449731087) (lf 1080987067414741036) (lf 7449731087) (lf 7449731087)) (node (lf 9150666052578913616040) (lf 1062977067421630568) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1946378253) (lf 3227987) (lf 1062970465721352284) (lf 1946378253)) (node (lf 1564851) (lf 109962706747436) (lf 1564851) (lf 1564851)) (node (lf 1108003719927611542) (lf 1080987068756918336) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 111830139851395718072385586) (lf 9445795890026731372552) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29140078370853) (lf 13423370251) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 8264925057125391384604) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 806229004821676040) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 9445669791436188024844) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 145136138895364) (lf 141304224686305) (lf 8707908122574102265882) (lf 145136138895364)) (node (lf 15772115107) (lf 1116999921649516590) (lf 15772115107) (lf 15772115107)) (node (lf 127008023044231) (lf 1026930677478359080) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731273482311) (lf 12617441340) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1243022086335774724) (lf 3359023) (lf 114362497499206) (lf 1243022086335774724)) (node (lf 97318524526761) (lf 1135030264486920288) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448521) (lf 8265006131814288850990) (lf 14027448521) (lf 14027448521)) (node (lf 1639378441399517284) (lf 630578722004631560) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 121508719730843) (lf 3457381) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639529) (lf 131954281480256) (lf 8120639529) (lf 8120639529)) (node (lf 8255168603) (lf 1026937276695609428) (lf 8255168603) (lf 8255168603)) (node (lf 2007157) (lf 7305604284502109274124) (lf 2007157) (lf 2007157))) (node (node (lf 125905692598437) (lf 16107372611) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905971885) (lf 9150449837458353291292) (lf 139100905971885) (lf 139100905971885)) (node (lf 8265145767599913156766) (lf 806234502648332300) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419804) (lf 6493992582353198022670) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1106053) (lf 139104127525053) (lf 9530359822) (lf 1106053)) (node (lf 15503581351) (lf 878300893987373086) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 1080990364875931676) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 76973196337164) (lf 8657838161) (lf 8657838161))) (node (node (lf 9887652997285959254020) (lf 3211529) (lf 7674737337554715590692) (lf 9887652997285959254020)) (node (lf 11879686285) (lf 131954483085370) (lf 11879686285) (lf 11879686285)) (node (lf 1695949) (lf 9372080988917983051816) (lf 1695949) (lf 1695949)) (node (lf 1621361843598311524) (lf 16577708126) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 12349284502) (lf 3440955) (lf 14899069022) (lf 12349284502)) (node (lf 8855301943827497320616) (lf 783712107270357020) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916691) (lf 9371810779537410097204) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 96766150443016) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 122606218076311) (lf 3482023) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325083) (lf 1135030261601239136) (lf 12819325083) (lf 12819325083)) (node (lf 12839492374438441861204) (lf 136355549610104) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 991351) (lf 8117360102938608271372) (lf 991351) (lf 991351)))) (node (node (node (lf 2483134469) (lf 9445881521099733975230) (lf 8117360110635189665818) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 1008913530189774888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8657575997) (lf 131954818400286) (lf 8657575997) (lf 8657575997)) (node (lf 15772459235) (lf 846775146571595802) (lf 15772459235) (lf 15772459235))) (node (node (lf 13892968591) (lf 3326223) (lf 114361021104176) (lf 13892968591)) (node (lf 130303739076749) (lf 123158725681248) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 9371810775139363586092) (lf 15906480269) (lf 15906480269)) (node (lf 136904835899593) (lf 1112518863621029958) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 102815008776339) (lf 3342663) (lf 8707863110767084290118) (lf 102815008776339)) (node (lf 846777897163571364) (lf 1008893188150919198) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 134155184283858) (lf 9298167921729048674362) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507057660081) (lf 891787500392595464) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1297089473536049180) (lf 3416479) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 68723839311925) (lf 8264898035527627112476) (lf 68723839311925) (lf 68723839311925)) (node (lf 8265136760400524181660) (lf 9372081019704308629600) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445854497302812360888) (lf 9396142092) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 9597689991) (lf 141304359002361) (lf 10335666202) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 131952938418187) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1597507) (lf 1080962877890134056) (lf 1597507) (lf 1597507)) (node (lf 130307497681061) (lf 1062947929356861476) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 114361021612168) (lf 3277089) (lf 120958896275516) (lf 114361021612168)) (node (lf 12819226767) (lf 1008923970718318603) (lf 12819226767) (lf 12819226767)) (node (lf 14966972615) (lf 1080989266438029356) (lf 14966972615) (lf 14966972615)) (node (lf 7449960547) (lf 135805524623468) (lf 7449960547) (lf 7449960547))) (node (node (lf 237581) (lf 3195229) (lf 237581) (lf 237581)) (node (lf 1564823) (lf 1116987275789402156) (lf 1564823) (lf 1564823)) (node (lf 8120967255) (lf 1080989267780206656) (lf 8120967255) (lf 8120967255)) (node (lf 2007251) (lf 6936615359831718608908) (lf 2007251) (lf 2007251))) (node (node (lf 55528894341157) (lf 107213659242536) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665309) (lf 900818891990007836) (lf 103916399665309) (lf 103916399665309)) (node (lf 105785658228184424395685918) (lf 12013600776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816731) (lf 990868891218182156) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 10268778631) (lf 141303956250817) (lf 96768029491236) (lf 10268778631)) (node (lf 128655344107682) (lf 878307492533633076) (lf 128655344107682) (lf 128655344107682)) (node (lf 8486466154191170060422) (lf 1135017068535447592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 1044938479656304700) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10182981059645553131524) (lf 3211569) (lf 129755660517446) (lf 10182981059645553131524)) (node (lf 106114751783081) (lf 1117018065000661092) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027432137) (lf 1026930677881012270) (lf 14027432137) (lf 14027432137)) (node (lf 1639378441399468076) (lf 78074452492296) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 120958896808090) (lf 3457383) (lf 120958896808090) (lf 120958896808090)) (node (lf 16711622837) (lf 125357748584548) (lf 16711622837) (lf 16711622837)) (node (lf 14967087323) (lf 1144030867007455316) (lf 14967087323) (lf 14967087323)) (node (lf 8121131061) (lf 8559982881516640485388) (lf 8121131061) (lf 8121131061))) (node (node (lf 125906229502117) (lf 139651064201342) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401697948) (lf 963880281889751068) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338141) (lf 846775145632071692) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792886373586534460) (lf 8191093037137563779086) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1204359) (lf 9445872513899808129212) (lf 8117504219226196017166) (lf 1204359)) (node (lf 26940786663433) (lf 131951999082526) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819325087) (lf 9372080982320913285148) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212113) (lf 1153019920293822476) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 918828892453707908) (lf 3326217) (lf 8191291207615796346916) (lf 918828892453707908)) (node (lf 15906218149) (lf 109964250579008) (lf 15906218149) (lf 15906218149)) (node (lf 1695939) (lf 7084360466799689891884) (lf 1695939) (lf 1695939)) (node (lf 132506789404901) (lf 16577790056) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1269787) (lf 3309885) (lf 140753058660456) (lf 1269787)) (node (lf 417811) (lf 954848893110747164) (lf 417811) (lf 417811)) (node (lf 8043744303020015894674) (lf 1144024268595511348) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826438291535) (lf 846751504118808584) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 122608365592719) (lf 3539315) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026805) (lf 138554572472444) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890978005) (lf 1144052857240010876) (lf 123709890978005) (lf 123709890978005)) (node (lf 2040055) (lf 792710507613519884) (lf 2040055) (lf 2040055)))) (node (node (node (lf 11074117765) (lf 70927023841401) (lf 103364428267546) (lf 11074117765)) (node (lf 128104447402149) (lf 1116999921246863400) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744829) (lf 9371954882630858309662) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 990890334647713818) (lf 1876069) (lf 1876069))) (node (node (lf 14026924173) (lf 3277077) (lf 129754184122416) (lf 14026924173)) (node (lf 26941189316623) (lf 16107765955) (lf 26941189316623) (lf 26941189316623)) (node (lf 6376005711) (lf 131954818514988) (lf 6376005711) (lf 6376005711)) (node (lf 136905372803241) (lf 1062963873282097232) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 981886983952629915) (lf 3260747) (lf 8707854109065387671632) (lf 981886983952629915)) (node (lf 1098981675319574692) (lf 109962438311976) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376054855) (lf 1008916280579457088) (lf 6376054855) (lf 6376054855)) (node (lf 141303419117745) (lf 936823496666382344) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (node (lf 33538661785629) (lf 6862963500321660567580) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976408625308) (lf 9372081021903331885156) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056315) (lf 8707754992490189996044) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134610055) (lf 141304358969585) (lf 8707755000186771390490) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 1135014320024813612) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630403) (lf 900825489865179176) (lf 1630403) (lf 1630403)) (node (lf 134706081079461) (lf 12013928496) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 221203) (lf 3227941) (lf 12617367612) (lf 221203)) (node (lf 35737416622125) (lf 131955758227542) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1144046258291195948) (lf 1712209) (lf 1712209)) (node (lf 16846266603) (lf 6051162634893771505672) (lf 16846266603) (lf 16846266603))) (node (node (lf 6241361933) (lf 3342685) (lf 6241361933) (lf 6241361933)) (node (lf 2023575) (lf 954862087250280500) (lf 2023575) (lf 2023575)) (node (lf 189124053827670) (lf 9371981922920320254016) (lf 189124053827670) (lf 189124053827670)) (node (lf 2023603) (lf 8117206980551277395980) (lf 2023603) (lf 2023603))) (node (node (lf 88255274414891845003001860) (lf 107214867202106) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100906021021) (lf 9297969746852769595420) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 990890333439754248) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072701) (lf 8707908114877520871436) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11342651529) (lf 9482770506747171700928) (lf 8707655926492527198244) (lf 11342651529)) (node (lf 26941055082509) (lf 1008913530995081268) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 1080980470076440616) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608413863) (lf 13288529990) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10268893331) (lf 3326257) (lf 122059750096976) (lf 10268893331)) (node (lf 132504104607919) (lf 1117019164512288870) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206729) (lf 1144024268192858158) (lf 15101206729) (lf 15101206729)) (node (lf 139104127639725) (lf 6493947543058389352456) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1302559) (lf 3178861) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 139651399745662) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 1035951073020133472) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 6493992581253686394892) (lf 7852433461) (lf 7852433461))) (node (node (lf 8412490009117514285188) (lf 878300893853155356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 1144024266984898588) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 16577036300) (lf 6510338129) (lf 6510338129)) (node (lf 139105067180253) (lf 7674638246268285353998) (lf 139105067180253) (lf 139105067180253)))))))
set_option maxRecDepth 524288 in
private def p41257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256e24784c3098249d479b895b2036401c3798159086626044d888d302fe40724adcf3702fe130493a84bf12b64394873819b2082123c379897f135e23140a38f33892212348fd495b898249d425f849120c249944c389671152256c79980bb24d63ef24add061097e49944c2899112b649e48988433098249d44c089b111ee0bb446991371e6e05fc92e82231f7a426425a803f03660514942c29d013d418679b817f098249d40cd906091af264446b52819362255a830c4c1091e44ec83086f30866052c4c089b111a6407630c81b89e6f130c2608f37203949e624692809e6f130479b90e8a137017c2a74f37898249d493c80bb21363cda941c61909d54a063099270a4ff26148c9859aa137130493a9279097610cc247913b0de626044c289b1132223dc48e82e905da0af410e82230172426c00b802124fa0ca40ac83caa4fb0a740fd527b8aee17c293cc4df05b612ec219926d136223dc17482bd0172015c06c526d891e2604379926ca4ef15dc31085f0a4eb43a4142913aa4e71e2c40d527182c2166a92ec02f24b949be30b84eaa4db3efc24888a324d7057404a52698b0604f2933c95b132225242755265891e44dc87282850de5498e0178092a4c313ac176925fa46a252a92ec48f248d496e3d287a10be549663d287a10bd9495e0cf8425017149560e1802aa4a70d443b48684a4a300bc038524f872204fa926c1492456037c8fc48cb9322232a404c1c304f11ff63fe88090ed9466e112919aa4970a6c924c1c303fd491e91d8092a48b1fb4147816924871bcc8b58094a4831bcc91fd22312b948f61938325005548ee8b586f2a4731d141158c72888b11141b05237897e130488b523592ce23f2919c94d12be138c2468598a4630064917c4b7013d48b62599190a457022401a8157012148a61058678a44f184c2755225806a025c8b586f0a447259c4c3522186fe046a90fc4a3095217ba90ec1090a9946fe3d08421237d20de3d08836a4370c841ba833aa43301bc456c8ad135e22524a0c9410929485e049921589c6484e455892312992e563cf8b94a42301c44dec9a111311ef63cf87bc922b24544de520f915e48364d88980a2ff1e7c8bf520b870645fa904c6bf2401481e20d886508a50e2e18d838aa40b0d2c1a381a0a40726fc4de52018f3e0e043db51ff8ae2064409351fd86ae114a8fdc0df024d47e609391f7a2de22825cac6c3172947d6289854ea3e70d6c0d051f19262268445851ef92c226bc4a1490593522412489c9bf122547b618980d4a3d71aa48f4c2130d0d479e329876ca3771e7c1c091baa3cb1e7c35c87b6a3c71e7c8dd51e18832114a8efc79f07021e0435f87b6a3bb1ad4101517786f2106c188844c921308c41a1917711c922464488908a3b71e843e68832922b26fc4d1488f911e24541c448e9932e23a28ecc707103d269e49389a9134d475e3c4881c867f0c8419f51d58f9a206a8e9c8e9132e26aa8e8c32106e20cea8e7c7a1083620d28e6c9031349069e21381a08347068c1ab81a6a3970c343a551c9836a471e45191c59362234a8e1c761103147063c6881c925322444944977932e25da4ccc79f0f0e0ddc3db4893912626643a74903936e240a8dfc7d9106d242e449890b068525ce4df8972a37b085c34451bb8f021eda8dcc791067946de3d08425107146d60a98f6ca3670c8c3d087d90ed90ce61908338867b0c8419e51b1a17e1f9485c4409881246be3e3838986360e228d6c7cd106946ae37091a9838609ca63dc37f18f52d5e5ab855916a131ee08281188437070410d48bf932222fa5d8c5130a6920862be813c866f0c8419b481f90421d4c40f466b976231541d48c5a8ccb1e7c3c18b908c771e7c63d44558f46085431d8684823b19943aa866a822b04741a5811488a311541a38450a34f31a4630884518c946961bf811b06b609728d1cd611b86210c6e2497b8f1e1982433c867083620da224c37f04bd1106224844106c12236446897aa3430d542264c8b86fa1ef2642c34311e226a4487447588be11d2641c79f172b0e043de4539972a0d5c41c45318a621d5c29c48f3938a265c4794b958f4215343b1883284c3084c344425b84b60d241304b9187021eea5c0cb8117122e442a98b9499030e0c3de4c7b87061eea5c7cb8f190a322c2a98c80971f2e3c641855518f92e3e2ab855918f52e065c08b8f0aaa2e0a5c0c5570ab22e028cfc2170c6a1a128cec7830f69466e01b827f012646661739197914626c447b5195914e464e4c8895aa3231b84255518f83921db28c6c2a50e29238e4b388e2a31715fc3b6518980a2461e16280a8a2d300dc8b480938112024a8c2c72f0e29460e1119181809601c28bfc7810f7102a604580a8a2fb0dec229517b936e266a496c9af125945e61a1890122ef26fc485517580a202a265ec6711979216e21387cd10b545ce4509171935e22b28b7c9af118945b646389b1115d45ae4c38967115145a60ee88a511bf268446f51678c8e1bc242dc7a10bbe216c41b51658f46084c1b0516388421f641cd408586fe04142a782510232135c02e808508e945861bd811aa2bf085c345515d84261a128adc30522b3026415d515786ca0c640eb83b3065d0946082854c848309441208360a2ab0d941cf843c8cf318c433c41ed894e07960f281ed0055) (q (ReplayFast.packedGroup 6 0x32063cf8c80a33b1e7c8ce4c8b8f3e322a5c8c79f1721467e3d1919e84c31e8c130447988be11e2238c45f08e120ce3d0883290771e8441d48358f4220d228fc4610a3d1eee3cf87ba8f6f1e7c3db47b58f3e1ed241cc7a1107103ae19380ea8f731e7c3dc433b86420cea343c7a30d0d457e3d1915e8d171e8c34546838f461a0a8abc77d22ad45763d1915c8d0b1e8c34246898f461a2223bc45f08ed11ce22f84728c7b118c31e42518f4a09422a5c7a50a9515363d2854c8aa31e942a8475f8ebe494a434c86923bd264614f91aa8ccb1ae43324965932225928fcc089029e037c8fc809684cf00941338140a61b0a4c8d452d7852607fa451c8a313624b5a985c8271b894ab62bd92aca4ab00f492a499392ce264a984c29303f94c1e4138728a60b1f4c13b530180b24c02981c66d0d914bf604492fca603016c1b052ff8da61ca2478c6710d2d0b2e1a1890f135223c416552fd805e4bf244fc923113d4bf604888ab9156248c4a684e4a5f70af413952f98fda166a97bc04b24a14bd630781bca2f7012c037420586861d3c8bd890c83fb081400d81fca5e706541b052ad8af21db282fd2ad20bd095612a8360918f26c44634c5d8dc63172978c36100c20b5405c51c58b3606f44abd1c512ad4bbe3d88886a5db12143645043a0863dac0a68fa4a08705240af9042a5d7225c73ac9b1114539ce7398e7506c14ba60f7825aa5cf118425552e580964b8e018806ea5c300bc95d52dfa1ae1f9487051638646458a64bc5770b6d32563eb8836991b32546468845192d4b7613284aaa5b7465c17452d985ae0d8296bc89700dd4b3620c92cd03510e6e191841f07354b560ae814b02c23dca969ca2714960b84522527f891e12343f6927ea5a318542cd52cf86460e6a966c34b0895153e3d2854ea597183c88752c991ae06ca462c8c501e226bc45c52c788660ba2962c6e50ed94b0e14e92c1838609da7e2c16302ce3f1247fc92311fd4ace00b92b2a57f144c3b6527fa4fe1bca95ec52b16a14aee11591809337266c3a752b981724ade00f8142a56b00840ff52b3804207ea957d2990ed9028e95780a2a55b131495652b18c7e1bc2957c4c7097a4412956c4c722854aae2958598a553140c27f8d408147028c86952a782924a960c292a38c0606d2950c03101e14a7e9408944930326044d88944a53b03c445dc897113326c445d44919342226447e40a3a1ee028c24887ed21e149f68b0837b21370d5c2254075806201d4820c2ed130f22644d088f8892312444c3501d914e235c0de4987a1f2132c87944918922261c805500781ee22f64d088bc8923401c05f84909d6f08ac47ec03100e9124682080a30fbe401c30f84ad0aee16d42dd81450976124493e8fbf08660254454896711fa0ba415e901d1d6e15dc30f85ef0172144c84d527d81461f7c803861f095a15dc2dd901d24f94a6e0e18200a533118c37184aaa4fb028c82090070c3e12b43ef85770b7616d425d85ef018649f294bc6e5252d49f628984bb0aee496c290814502e649f42198491091e0af417488f711f226c44d08981114622ec44c86f1012a18fc771803101e203e406d800906520cb40a1806d1f0a08740e1826303f94a5e371876ca52b1ce428252939e664a460d9928f918a26bc468528d82b24a12945c4eb251306f4943c94d11b7248c46d51f58f4a47d2942c433037149f684d80b8a4f30dc42255275a03a02e292ec2e90372490e15e817f0171417e82f9139898212fc89c5007a00e43e280ec19b02e5401e26090ee814740740519007099e43a289dc0312133037c077501b804e12aa7f9c583027d31760e48278930f133c87c40a382b2028a4adc03f25092476231876c81474074051828518b9028e4c3901d12b6123c21992430192497415e891d099e028c7f989b113021bcc89d4ff38866426277cc29d23512476247901b1df21bcc4c089851362264447b891d05da0f2411183871fe60a74936c1c304e14976219848f05d223dc4d889810de63172921c433091e44ac3798981130a26c44c888f7123a0bb41e5821d06520cb493651378c0606f2894c1c303f5261e0ac9041203a12442478c5d0de6261c4b388a9012a3d6c2678fc098bb406c267913a923726c448d4c5998ba0e7c62c50e786f6112a872c5fb0b35417e89484cb2259407682f901d21ca132c874501d82b2256c80e905f21ce05fc05f9136a3f700640a051378866490c247912922561bcc4c089b111a6180c0dc50e3895209e282fc95b203a438c0ac901d12b6417c871c0bf21c5417e80e895b091e490c873817f033610cc8fd913720bd47ee4ad9243091e4974248848d23f549b684b9265807e070c93e51fb92fe26bc46291faa1cf256c80e92430866439a921c2852485439e4ad90e724c949ae2c18142a4cb02ec05f8f30a1cf12ec24790e724bb1bcc921c0bf2255439e4c089851362264447b891d05d20bb41e482bd04460e1c05c80bf0042425c14e8270a03b40740ac81571f454076248848f203a439c7d18287248540762479041086640740bf925d1f7e44de37991371301497682084330922025445191379362426646981b2a03b410480e506193222472820c28505063efa80ec4bb0922123c93689b111ee10cc17482bd0172015c80e8ee324863cd280ecfab24ba43da79bc9231155) (ReplayFast.packedGroup 6 0x24aa26c99d2426024aa25c56b122151260d582e8a88f0b9c0559445a2e223d2a21c6210b7551068b894329307160c0d448df930626f446f943d03b950fe0a2895aa85f1e44a17543d801601c2a1dc7df0e3150e63e992cea86f002403654118b025042a1ac89f128150ce02884c9014d24e64988938a86322dc9e7542f83ee0ce2a16c2c5015550ae09e809904e550a625392c2a30f133c8c354278fca18542ce542586d21ebaa10d42101e1508e2dd85b70f161f3c3b65421801201baa0fc891065d507606f93e6a8371f642108834a833486498754178afa06a420f8140a82b25b43f853d7831a17f49eb5413809600c498b934f00dd504637284aaa81f060426780ab0e4e50364c988b49e670114799540b806201140378897112a231c8b88f32a813154c234540783024c3aa02d3d30155500e02293d8a8030a5c04f53ff89661c529fec10d0aa1095636986f08487090c12a53fb8e6a1c5a9fcc57724594fde265890ea7eb230c4af411182224b629c7c1c3271d4fce0bf838702494b6616a92d8a7e3146c2a75333a2f6012c2629332a7df15dc2da45478a8e147a9e3c02f278e45ea9f6c1e900554fae480832e8e9f24643a753e9868e06929f3c1850ae2049a9f2c15726f9018602f806106c14c5e2639316a5e7066497953e38da212aa9f0c56b0302049c94781b4a68b15ac0c09345024d4f7e0108200846f242c4728236a7bb4bac8bd53db8a5603c29ecc18d0c064f5e9e793d5836a4f4e46b88b2a79f13349e74f3383023ccc05353d181be03c29e7c18d014d4f3602884c9030205249e5c0a722e6024296bc1c325ad4f261149180a78f225c9e2ce7524554f0e20e82d8a77f12dc9df53c1896e0adc01f809ea77f0a9404f53bd81224eee45f88a6a77319fc23b53b784fe024a31ec1c90c794e563c39394a76b14fc2334d7b8ce235ea9d9c2cf04e54ec6266819101554ebe13d8270a75b19b423c4467898e19c423353ab8dbe1b743b6539989664e62985c7ab26154ea637093a19322070c13b841d05b20d2410893a0a74f1e4419f53a581be053c4cd53a38392199a9d0c1fb03fe197c19d539f8e6a4e764058716a7374ab43b686df09554e6638a871910161d229cbc2990e294846908932aa72b0ddc3dc52f7a6aa02a23e1c7c325ed4e4e1bb833aa72347c48ba538f853e07fa9c6c57b0afa4b3a9c5d2eb24a14e26370829904e54e1e24888a4a70b16143b6538389661c44973c8110ffe4ab4973876ca703053c99a537f809600bc0b2937d914602423e1d2eb24c51b6e3e189230db54dee73a8096a6f320143b653778966202c3885375915e39d404a537386e61e4c19d53719076220a9b7c8a1012d4db644388850f9a20ea9b5c4210fb220ea8f3c65923cd4da631a8684a6cf25dc1a153658a2615329b1c7310ccd4cae267932aa42348444584495919612529b0c2d313214d7e1b9833aa6bb15ac095535b8a92044299fc565267d4d6679b8090a6af1cc432d8714a6ab0af44c85353883a4b3a8c7c1350b0a161c8c782768d371a6c0e88696a6a31e2c40e534f925a22529a6c0df2697054c09353498fb60e6a085c361020e042c0155347a2e2029a9a2c8cb1166029a9a1c78f0a6d4d063b38668a67f17dc2cc533d80ba00aa99dc0eb00554ce63f286f2a66f00cc1118070a66b037c09353338a7e22544968468a663253c4ac532f905a4cb649189c2a65701148c3532989b2018c15e80b8938f24644e353278de64c96249859aa63b45bc2b5931d024d4c8e0b28094a64324344e1531fa2de15ac095931d8026243a98dc56b2633037c09553178ce211aa98ac99312694bee97d9174a62700bc04853118ae22682987c045014d4a4e1439262a4ab0a1c90e5253808a01ba926c045015148a626c80630171489673a921d806a024a905c05123ff14fc23451f9858a45d28aac191133644e600480a6a0bf1b4c16287289393014423449bf808a26de4509171015126d602e845f24a926c6046924c935f051c94949a981124892042c5130109268601a91f8933f12f497e499d897a13924cdc08d23fd265e3cd922893171e4c29a45398f4214e233cc79b0cf119ee3cd867a871b0c6c1c645438f3a150a3d7c7970f5d20b63cc882c90571e644154125811a0492095c08d025504a6046812888cf1164233446b88b211aa4bec68f1b2d049e04681268157022c055432f86320cba052c08b014902b604580ac814f022c053446988b211a249dc40122a902460448090812b022404a40978112025a495d05f097a44e248cc92b123123ae49588ea924726a449d490d93522432490c9231241233649188cc9187248c46148b7924622da488c9b1122100564d8801491bb26c446e496f932e25ba476c99711d925e64db899a92db26dc4da4967936e25b2477c9bf11dd25864b389c8923f259c48f4511934214424a9c9a112f1253e4d0895292632684498490f935e243a444c9af111124fe4d7898a927b26bc4b0474f933e1d3a49dc99d0e9d1b6e4be86da8a23253c2884495927e125249cc93d0929244649d8494921f24e424a434392220d0a486c90f0685222e4868342802b222c00a4889911200528bac4c9011645d28f5c79f241547a63d191e8a3cb1e8c8f551df8a3648728d6c7a1235946f61c091e4a3571e8c8de517790ca45da433c7a110cd))) (q (ReplayFast.packedGroup 6 0x5744022911b193a08a484895cd1b05574630d9122ab9f21246a155cd933246740fe52b5802e4ad2ae5c8b513261ca2ae4c02108aa11d29e4c0332791571e2639588ab8b00f496b55c38cda19c487b95c189a211f4adfc05d08e956f631a8682ab7709c4adcc025028156de261804509ca56d6a2f8070ab672674ad7c94724a326f49714c9da242133c0178c9d030241540bf9251112a45c49e791150b0656bcad8c143004a09c2ad7c58322460e44a6890dd0be210dc9545181809646049a79316ab5b466404a55ab8fd20f22093c009024d56a61b98336ab4f058494255a5847a07040fd55a382aa049aad0c2b50dc2562aacfc65f0cae1db2acec4d91296250c4c9893d0baa17440bf853b017211e415e866d0e55566e33688230e55542e2fc950aab33122c26884888cf7082c318867aab2f1304273501b872209d21cac587072a406a4e4c4c91391550630c9540ab2b197c32b92acab270a7c9605591938620b2ac7c3350ed9563621982eca863482c0289431126d4d2e2b5934aa5f305842fe856525f1538e0ae8096939324b48b880511392029c29d94e2ab17070c1c88276ab13012c235558780d604545bc5585850e024aac1c43b2ab556063ea8834aaff11ccabec5132af704342a655798cb61c4a8cfc69f233d55de0af95758b364d669ac895eaae7160c2a280e90a3d55c625786230e661412ab7c6192adb5534275556ba3ee0242a2ec5770c4251729dcc5db16e9019e03393b8aad300d40489567a4262672224d22106b61122a3ec16d28f9488603f9220aacb066c0a144e98c2e13a2ab1c081022955862bb84d70bd9557e024890aaabb4a6c15d555b8c3606f2aacc94909c5555e17e8272aaab48540485553808a4b8a5adcb5b163555461968b1896b72d6c0768b6aaa9f056486e554da8be23f2aa5c06309b211caaa4c1050a9d551e1ab8347023555164b389a4aa8707440e983caa037406c0a05541808a130ca9fd47300dd4f7e00b93deaa7b11aca2d84e4aa770c242285539804a0802a9bc53b2a6b13244e4553380962222a98c191261d54be10e88fca8db058c977c289012d329e2ef84271071327e7f890150c8e404a5dfc4b502e2027a1dfc54d17010eb61dc83bf075a342a5decbbf07522ef41cf8bc087532efc1d183a9193d3276022946d00e12efe5df8c9d076a329a65ad07f1f3932a640392ee994b54bc65a8ca5073e32a2a97d52f194e0eac64f552f874a0edc64e4d3da1a60a1485a41039a7e350c2ab8d3c81ff040c07f802aaa5b130c05452198986011490c80a8aa57089464855298cc20a7c33355278c8e3eca8aad16f22e213348aa48cb91962522455c8ab0125549632992acaa4701140288ee2aa43042401550b3864a07249565085838600f41004f918f260cf27bfcf7f1f2141d6147828d20e941fe84290b3051241fa842c28304fe4212a8fc27d1f195476403878f0b71029602280a4aa371e143dd54a98f8252a4a8cc7f32a2f25b44e04b7396e62dd42ab8b7aaa2b130c05555138c8e31baa88c051099202b2a87c6871b1154362ff950b897e13a2a84c03d01064a6aa83c22b044a3c52a82c28705020a147c054258eee5092a81c8911375305e3498c16aa03244c4d954ff8952126c04f94fd803609daa7cd4f905d13dfe1458f7ea9f7130c27254f9a44a23daa7bc045294153d62bc8534a8a70ba4051923528a553ce3238e48a9e30ba4a229174933745b44cd54efa602021aa76c52b29bd53ae36984c1121d4d1e0229347114153a641e862ea9cf05fc29d85d6a8cf519c27354e5850e1bcaa71c17f0bdd538689c8126a9bf0594a5d91950b31537690a922aa9b7159425f8910a9b317d42dc48e591de2392a6bc05108d516e62dc849b0b7d535617488f711ea39d48b8809300020292a05c1472815503e162940ea9a705241438094a9a30e5c1cc8834a98b39d48b894c50121533e41385d4a47748ec04b534d8ad64d32a66c2a529971b8413b54c98a564cfaa63c8a9116a024ca62c001014d530e24e849b072253060a0802504ed52fe2718945297b39d4a5dc03528ed3cce02584689173051c06f80f1117245c48b78f32a9730e440a054b783f607fc3588998972320e441983470ea61ee238dc6c317211c4e389849d0e3552d610b8684a96711b48fa835b0d0d1f3e3e787d1095552c605981a8a95f1acc33054ad882220aaa55c0170042080aa27c0370c8e513aa54c7c11055529e42c94a5884a46b2a51c7510eba14d26c9c3f124353636097839a9b13362463a8c710d1e31ba6c4cd8d0d2a1a4c6c44d8d9b261a446c654a189861394a3480a8a93f1f3441b549d8e5e526e2578504a1cb15948725499806e0a340495497898213928b4c64722d152564ce946922e9524e0259491a62e523ea2d899ca91b0aa404f548b82be5164a315489884e20eaa43c61109c1521636887df0e2d520e251921f0bda109c41a548191d2241aa3fc57728a951f62be85b6840b0d94102547b9e6e48caa3cc02f28ef057c0485475937a45eaa39d45f09c551c62be8140a8df1f7c2dd546da68e2252a35c4a90e2151a645b894ca8cf243c4a154658302029aa31c61309c551864a184e0a8bf227c4a653e5805e4f92a2ec80b0b69516e4988946a8b3484c0485457a53e1672a2ac4db0bdd514e4a584e4a8a300bca27c6f122d6) (q (ReplayFast.packedGroup 6 0x440c89090f7278a55fc80a55cd850605a404a557f8982014464e90bf058a02a4aadd171128626729e2c0411e5616fc05d8fb48b7f4f142df53b7806e4eda10dd32b22e2250ca4b409b8cfe086a020c09b1f6a5734020533b8afa52e2020c0412c1a440a98cc0931cea16fe4a294968083580c64e90bf01363ed4aad911b0456010486e82832b19010604d8fb5005e327485f955b223608ac02084d10b7d0106aad9609193a010440787428083140c64e90bf01363ed4aad911b045600bc02085bfa1ee46048904041ac120104b0b96132bde4c64aad84ad08be12ac2bb82bd193a42fc89095c9058a09e480a83db00c616fcabf80b88083585cb0995ef26320af464e90bf2ab6446c1159609095a026c7da802f00d6129c254826922421d0c8c082c50c4a43dc80a85bb0b6a018c0b780b908e60104289810d2675585e64e90bf01363ed4b09909104fe556c035825b2bde446c1158c42ac274c6415e8c9d217e556c88d822b2c1212b404d8fb5005e070c14d827104e612a437191210e864604162880f0c4a43dc80a85bb0b6a018c1eb897b0a02585a98ccc9d217e556c88d822b2c1212b4b01809b1f6a00bc17582e7085209ec13f90910386584c80a84d522421d0c8c0880f0c4a43dc0319619263209cc13884a90dc60f5c28085b512f6585e0fe915d08e94c66b049603193a42fc04d8fb52ab6446c11582eb08520b9c13d827f2122584c80a8743101e18940179121230243dc031845f09aa12b498c9299095616d4a5a826d08f20fd42899616a633026c7da8c9d217e580caad911b04560b9cb0482eb085209ec13f90910e86203c3129619028a12a42b1931909222322b0cc4ad0b7616fc1fe85792c2f0cd429a5613ac264482b0ac8150ed9584e022809b1f6a327485f955b223608ac0179210abdb15dc26995eca49f15f40b7924eaab7327485f8739224610ec04d8fb502ae48ac45388d72ab558461b092d9071e09c2b07c22304fe0bb2b06d49722415826886809b1f6a327485f94bb114a26f4b048eb72235582e45289bd1d6d5826890809b1f6a52ec73a89452c12525c881560981363ed464e90bf2976229c46b81650e72448cb03c615087606f2aafc0472abd5816031802aac0723dc73a809b1f6a57d60178157012157ce198824d03f557b630f85f0a633070cac5827720aa0e1c98c55e38506538aadac27d2b19026e64e90bf01364054af9804524a3494445849af82a2060421989aeaa631334a98556da88a0b9aaa7c03f2be926be4d781b327a64c3a945c2a1013d112616291208233133c890409b81364a2c82a409b993a42fc08c8145013617d40b6816b221a437421981bd11ae252405f8448a517327485f8119028a026c2fa80bf0132440caa790dd08664a2aaa7c14502e244342b584490062037c4a2894d2502226446388db0b3603bc98d81bd0fbe0ca41c3842907e9046608c84b512b655b208cc09b0bea443408c80bf089225144a68899118e236caa795ff007e027c24d8c9d217e17d40bf95e32b6a437401881bd085210ec891886f07fa0fe4194838701de4c6c06d813d20a956d621992f4aa9f0a7408c409b993a42fcab6803f017e440c04d954f02fe56d488686130892253446d95a72bda4374afac2b3013d56d6aa780b302fe026cab68c9d217e256c0a2809902e205b486e90550866037c0d988d3118e04941c3926caa9f026c05f91032ada00fc64e90bf2b6a4434aa7809f028a05c486e84332bea4a2aaa7c0bf22060264159954f2c06181c30e91152246136c2bb927710b216eab01cc9d217e43742198ba917d654ec43885bb0aee15f488a818520a956d6ab6829d2b69580621981bcab6b327485f80bf0892251c4de894d11b655b401f809b013e0514881861300d623f497a82e3022a2d4a224d2272205026e05f910300d6327485f8497093612d404d809d221a184cada95e3178a00c4b0082e318d6112403190f6ac03184c5918c9d17d606f41bd88d70226481c4a481050bda542c88a4449964600c40358c9d176e31ac22490f70d521b0423a55b5817e440c25a910d0c2605fcada894d11b657fe0ad81b4ab5710d4ad5556da12200cc64e90bf044602fc881956d18d643daafec947250555b605f91032bde327485f9091044601ac26c806308ea55b430c8c6d16ea084cafdc37f04ad55b688185f52ad957e6a2f84eaab6b13ac8814c6b809656d208cd10d2bde327485f9091044601ac298852b16e231ac1bf81192bef0d6c12b55efabde1404afac619220556d6ada899cabe74cac89055efabde4242af8c375066d57be64e90bf04461404ab69102abdb05140da55dd81763ed406195dcabd71864aed559d80c6252cace899309261c8aae5d5cb015157a6a5d8fb4abbf0e5c13855d580a24c5a64ecc9d2206575427295df1f6a57a47958947137a02f4aa99014abd3577c0638fb4abcf037c44c80eeabcb0e1c9614611898218443f49487253f4a7c2cd5419808a5062af1c145028e056c82a910d104212d400c809eabc3129c01555df993a5776aeb9102abb7573427555d98c1614ac6b64c718ce231c2aebd5d32bab130489055d3ab9a1392ae8c04d030e029aae6d3c5128932762819121019a3cac39e911b193a504c87b4c9d86020c3418a8501019a3cac39f91230e7a446c18980cb018a3ed480a87ab09a2) (ReplayFast.packedGroup 6 0x4d4ab59c78f0a69571e33895c6a70b161c9c2535384ee4d4c13956b1928a542ab57c607097e4852b56c7ab0ac15aae25988170b795aa600e802903f55a9e26d80b8ad4b125c2518718ad471d4c3b08666ad431e940868360ad3f1b8413b959327455a7649f8942ad37053c092530789964c1a6e0c671104e3702b4cc7890ccd50c608081168e3b123c38e5345829a4d128c7c4a9231d4f860a693e0a63f023498f531d811a4c728fbc15523ed0eb6264943087530eb41d4567d897a518aa27c28d289d49160449244810b1e9404241c5855607128e6c0312cf90da61b491cca417132490554e3805e538a45cc031117141d61439074a963108ca58535b80ca4d6a9abc2ab26ad144622d8510ace30a7cb385673854659cab19c3692c65569601e95a4ac53101cb1454d78992535a33dc6910cf555c62699570ab170a6cac5531b82a64c6a4cbc691132d495e26d9256abdf12d4af74cef87c633bab18c3e52c61564e37095928c7b1b8c31e4f9186ea3e426c9c78d1b255a5e08291f4a3bf1e948ef51bd8f0646f2b4ac4a30e2d270e25989c2ad27117c25556478afa117cb2341c584a61cc401e865b03fa07fc0e081c50e26202cb4a80212d255a5623f868b272a1b1ab49c08723d61b3ab48c4d708be4fe2b47c43b05d15a3620b82d8ad172514a7d5689902e59dab43c5650ba55a160bf8142a323117c26884af232147be49e85d48e3b15942fc871d2a1647bc2ea56838f2219829aec31f06364d72b16c03d2c59401e80388a4ad031ccc38b567f8c261662b3ec31f063203bab3dc86b23d559e625e9588acef15f40b785bcaceb0a541c782d104e159ce370838f04e9587600488d3113203c28c4c051099258748c45671807a093c0e1966f8cb607fab36c7b90eaa1e0c34586c8acd70e0c3dc5213a8c6484c99156698c3206d2b33c4d108e5232ea8688cb283959960148272acc7135c25556618b4212aa9ffc6e127fd157e29d855eacbf01149e7565d8aca166ab2dc56d2cb3224c4d987f2acaf12ac48ec461123950760a3941c913f48cc44f88c328414f460a393d0acab1e143da5653a50248342cc84930de1594631f8254a5d70a3498c52e1805e4b849759584ac9f24dc44f92e2ac9b012c8ff564b8096228449691feaab3464caac547b8c1652ec0b2852b28f559263708272ac8f1344916547d808a4f929a4c4b528f904e609c9348ac8b05f409f56438986518a928c04524a2461ab20c5130a954fde2b293f6938f09fc04b47cb89ae1a0a206c40d0f960e244e3882aa39b58cc8e69424a3ff13148ff52d58f8e1fca821d2d5208558fe3c9921aac7b1dcc34a963b86de1ebab1cc913235d545ea8b87f0ac6f082411856358d7e320ab19c777065d58c61b8962f8f1a0ce2436c86d06fa45fab16c24703fd58ae3c087b4ac53210c3e0882cac4f320c100534789864d1c98955cba2e2003405355a3899e572a8fbc56b2b4647dc04a56238f262ec28e7c787239d570e026804f12194f8e20c844ea3a3037c07b51cf86ee1eea752c3770f0e0ce2677c79323a1327640687169387205c38b411988be1184aa4404180823cac4e181190186405208cccef222a06348e78fb50232448c3048ea5193a42fc21d8449015622cc46b81570371473e4e1804101923caa677cc9d217e270c0208f2b19de448426782c5015622bc73a922b01923ed2677ccef21ee0144264818120aa160c0bf89c309a613ec28185f11046046464e90bf2242534416281432b96009c9f14cef830241542c1817f1386134c0508c9d217e0464891843b00823cac22f861b2b86448416284fb0a0650442f891cf19dd578e1bd8116ab87134c23e805d08ea160cb0f84250a0617c208cc9c300823cac39c80c309ea13ec28090152bc6570c87b805d08ea52d494c81190302063482a8583222904664e18c9d00823cac06195e30e7213d428095c321ee572402e8475296a18e4b0f841d04ee09ec89090bf202a0b1408c911b288e566c112843321220a6c86e55c3938632740208f2b0186448485f901502321ce488d95c32c45578e4e19121193a42fc0208f2b0186405408c87392236570caf190f72c474624458893129ad578e4e1850109ea0104795805d08e611d422f9121193a42fc0619015058a04640648fb50a0613ec39c911b2b863a8c75396230c06183c88a910d0a8a15dc9f1940f0e4e41544c689951cea22dc25580a90c720004a1195e32c4b05bc86e5623938614040208f2b2242327485f80c3202a0b142818cf4ac430bb48cb8094ac3f085c16c561da3e24c5a752c0411e561334752561b916e25a2b0bc21304b157761f38450ab3702aca2282e8a78b497c1744ea5abba4052750c181029202ac4578e75118e02440018124866300f4198824b03f5270e88180411e56327485f8ea51d4244843a28747098220f49e2805d2bba11fc80a82c52b364434a3189451296250c73a899322e2461c055804d009e585c88a84d708e611d42a4866d0d521cac39384130db220b44e1890d06c652ec7da803b022e021ab0cc2e706d60ba2b0bcc9d217e1304162818d0155584e86e82831f69566e0208f2b08fe327485f80411e56577480a82c500ba130430c84e71296250c4c99171015605fc0c6911509ae49dcacd8474ac130a845df560384fa4b1aaf7c1712a9d55fe0b6809ea78b)))) (q (q (ReplayFast.packedGroup 6 0x1c5c38986dd0ccd3b5e76a8ed706c161068dc83f4b07f043423c569b81be5a6ac1ec01b271160ee40b97a0b073176c2a65837851a60d636989a8ac2b203cbd04803900658528a5c613229544f630a913cb0670a5413958319b2e36443498c72a08f05240ae9046b05f25ecc16c7670a695ab64c181408c2f185cb5642458c1a5ab211dc24504760d82aefc2d12bbd44e60c09139269560ae4a3926eb0530f440a1566780ba11f4b33582786b60d2408b4ca3865a328ac12c30d062a32aaaddc3912b75608e1c88142b04305fc9274de382fe378ab49d30526a55666acc969309115eee269861f2f75607e3c0881cb03b0a6438b58178e6e605ac0dc7e921c960660c28fecb02f12bc9cb5815895216f2c09c4c120554c0e31f9302b023071c13c58078492601ac07c68b0d8d60362669418992f187c64b580b88fe11cab45ce752d1560261689672b00f196c96b58058ff21db2c01c4b3272d600640b84b30e315ffe15e821d062d533e26785710322533abfec63f2a215fee0c6943289d35f644c084e8aff31fec44157f7870650c2bfac321064a07eaa61d4c328854cee0b7933aafe71894441450f8a1e5962adcc391203609c425495b8afe345fc3dc87850b795fbe23d84d125295e0e1909782afdb05fca0c579791fa5e5cb6157eb925a2282223c73b088d5fa60a481b5238e0242bf3c16f10415f961699228afc7055cb614447888e0c5abf0c83f06d15f7e3f3843707955f76191832504f15f6e3ef83f4afb31f9cb9a57d7af12264cbeac94b292d36ae6d58dbb10a23562be9c99904015f4633486caaf9f1e4490d57cd80ba11dabe5c2bd2dd95f263b18818af8f1954ae257c5803e11cabe1c3d904ed571633e863caa23091cae24de3857a54426f0cde31bc20d82be0c6d30ddd5efe0b190d48b2f15942cb474189fa1d02b7bd6f7292d5ef61498276af7715dc4e457b98da65ede3f39246af6b18fc96b57b39146498abd8c79f0f422212bd7c6d328a1228e02288a2af5b4e140a157ab916224c490557a9af521e2436757a98d9e1b3431a8668af4f018c23952d182be4b42b7dc149030a5bea968c7e525a15e965bc850316e95e8e3cc879b0e455e862be816f0b754a56256862525293ac6b688eb0a58b09e462e92c4a7df12b430f93eea6df053cbc0936eae27180cb89579f8aa606d2bcec1490369038e0719658af37057cb2ec5fd2cb95e66290880f2cee1274ac55797843a0ca40fe53f3a4524fcc138565ba7ee596abcac1650fca48eabc9c56d121d5e469799228aad70524ab5978c8adf1b642b7890eaf1f15f40a1578d82924f9abc5c7890cd146668cc9584af131304bbe57878aea15ccb2c57858dca09cabc1c37106c15e0626596c4aeff054c078575daeba4c6abbec6d30e4d5a1e29d817f2d0d5dee305972528c31304a305779aa1a516c8ff577793021382bbac6710d315dce3598486aee321748d6576f928e5432bb6c21104b15dae4c086f6aed3105c226509982960cb484c57678da64fdabb2c7ed12ad5d8e9479710911f223c4455291830a4a44a0e576188e65d7e3518478aebb1b44af2575b8da6131c48757598da6131c488575790f61142baac53f15695d4e29f854b15695d460a593e6ae9f235c47d574d883620e2ba5c1850ae21752a39d47322f55d262458474ae8f18fcb985329a58e4ca40dd543da87a0762ba2c49d1df15636142958cae8711e429d85d2ae8305349f3573fae16569ab92c08d2e49510e2bb9442ae7b18f4956573b8876209c4295739850a5cde3f697358da61bcab99c63f24915cc610e9249807e0a74924572f850a1fb4993c161264d5cb6b1e972b92ee26aab63c08d2d8d5ca64bc8975132d5c9e1f68200ae4b15aca755723876e0da2b90c0e500555c7e1a38116a3a7474c11a571d887618740dd571b86420c9410050c98c26432219bc1eb06e60fb419b571989ca5c5e92f82e6ae2b0c8419287590ed21984100424b849608f41b057138a7e174a963c285258d04de0838136ae230614b83570f90464bfab86c6e32d055c2e174932982fe4ca2b84c19b249d5c1e0a59284ada31364b685705865a0f12b81d1df00554cd60a39334adfb15acb7e4957837a255c2ce49219242262207bc32901ed5c0625a96ff82da256ab7ec14d0b3155fe25a957eadf710ec30481b8addb070cb7656f9811a15aca3196f7a9d6250ab7ad463263a250ab79c4b52de305b42be85bcaddf05640de56ed87220a6c13848c5a83a051c06f88c48ba706142b885d2892b02342b88495283953feb7682eca4834be43f69240a3f70a841c8816b298653fc8fd809eaddb483447b56eb904e3592b74c16d0afa04fab62c08d2d895b9e8ef89b4adcb10642254137883e04dc0d256e388760bb2b70c1610bfa4be44ab9284adbf05740dc56dd886e06e2b6dc057007a48f2b6cc05700c612229f6c1f927d95b5e190832504055b568af847b0d095b4e24d84a90e2d5b463d187a500c611e2274c4c109d14e5e3709396ad9f1e8c23c56cd855e270a9cdc4b327355b2e0af933ead9312cc38884a90b695a5624b96949e67131c79956c7897e5b162b8890ead874b8c00480eeaaf31cc4abc56c18ae2061409456bf8dc20b4c13a56bd8dc20b4c80d56bb864e0c8c0a0514b8c0e18748a556b98dc21c42b5bc4db03360bcc05c56b58386) (q (ReplayFast.packedGroup 6 0x393e871926b114238dc4c1814501220254016803704f64cf4c248e4e9c6f3904a4c8e3530920a9c13d8e3702ba0252935c4c322e2630c93598c7014d49ae93598c782fe631a935d0e324d6631e71c978f86460c9cbc7526b80020d3c1a981a11306051404888a711ae59a2765c323064e39049358ecab187438c26194bf1d19438e6fd80c7319e45c4c6698c70986438c6ef804531864c3a871d8cf0986634487180451bad438e8b8832506460c9c05380a902fe0af48718142b1a3631c6e795af808a56bcb2158cfb19a22544a198cf2c86554c6ef58cf818e37ea0f0c03903c163366fd98c7316e031cc598dcead775aecc65c9432c85632601d933cb18f0d3c1a9811f034237ec0a38181068a0d4c063811316220264192832304e20c0459c58c5b182397ab5dd17122de44e2706c17f06460c9c6f48ded031a050c2c18e0c93070d3c1a98323064e04ec4c196baa883510445058c3a79e05fc71f4ec586460c9c0bf8181031a38e49358e949c7f0c8c1938e3f24d63b12c60c32506460a64a6558bd852661261239848b17762ecc5e58bf8fbe166ac5ecdfb0c32055cc5c84c11d5162ee05e8e5ea6fb00bcab5814900124df2c5cc0352aa94cf6192832708be4cf2c5bc16d314d62d625e804b2b5e518ac59c0312a8162c65f883ab17c162be0b798a6b15b1dec96a58ab857248bac54c0df2689629e2be96bab14b0c8c19098a5314e34dc1cf8d22b14f0c8c19083a5076e3432c52c3230642344469483ab1aa5628e04c817cb14304e4914589f854e205cabc539b8cb24e6ac4ec31706920d54227585d845223f2bd3c14930b95c0e03184d908be122cbd395c92e055bd60a696f4b137001c00694ea99531cec2a485450cfa19fc654588d91ae4a8ac41c8d1036961768b7978130b3004c9f357f98ffa5f8e44388830f6620c41b04ca988821884654876d105e5fe2bcbc7df248d5b0e14797d8a77313649dc97a68abf19b4349855f08f15ade0869145a6ca16f231cc6390d0908b645388d7045a06d28a0c7910ed908b60bf97e4813745042fe91448093030404d84c13106026cc4080490b7e3eaa024c09b0092130436980c105b6136403195d31f6637f46fc9497128a252c4a3894d1cea264c4de88db25c623f4003800d045a244408a848b16f25e9c23a8619060219b45ba92292d6e176cc2e56b78c0e130436997890e4610442e688272abe06d40dd892502b210f2024c09b09820304c41809b098200c42df84e5128a251c4a6920d113226f446d92e311fa00240248f832fbe3e8448496c3028e3db45e593f382b63eba484c1d3039e0952024c047009237e46fe868d05b6072c9f98faf02b6184c48453f38396011c0248df91bfa1a3416d8619121205640a38fa117963db2484c1bd036a0dac20289088137620404d90ef30b203047918fad245622848b796b7054e055c9f2800905a6070cc4693f320995ade0ab86d321aa0a3c4d4863f2456229445e89bd02ae00bc14997968137620487780c11e46026c7d64bcb85a60bce14a95ba8137030404d806305e6055c84490fd051a0454298852b30d22d4458f90ff2d6e05d2179c02f0da603045e5908902ae48ac14688a5114e26f445e88d7022a0bcc82680df01de23f40e989a885e7018c0b78b152d6e0bcc87f922902fe4a8a5e5c02f21aa5efc04888a5137a22f4844832d2fc5026e7d6809b310243bc153824902ae48ac16988a7088e48a446b910702fe186c0da48e5822a2c5204dd0d501360a3c7d64333866619740fe409b849243540ac988105b60b4c0e1930d052609c437290ef24520e6c19181cb0d1a0284b6880632452026c6c6819b25e64dac1b18baf17762f2c1048411059223941185899873e06cab58c0372899549632c9524a5db196c36e81ff03821a2c976426184c256f422a81fea9b7536cb5858978c8e0a2cc4ac2552fab488cbea55b3809656cac49c03300dd620605e9880b11f21ec43885b4b1036204c478facb123066c05c588fb10203049e38f22a8ab160c0cd9454b10f1cd4c475881b10e62040608ee0a97f184ca5f583b896660eabb7d76f2c99623e4058712b11b0b4c14a839104e1258e0c2941d0ae2258ac45c29516a9622626d93f8b10f131cae95311830a4c42c42d1df104151ce30c9472b107574c770588180964f1c7d6987fa5c6517ca4b587d8b06066c09e518180664602b5ec2af2d7946061149180927324e4b26587b8fca5f02c3cc295203561de1c8817cb0eb0dbc118587382ce1fb42ce55bb8afa05bcadd58718f1a0cfac37c52b163d61b69d59800a64310c4990586bafea0aacb8a48cd919a5072ab3d567245561a60b2932330cf4654a645865817a3eda300c4c7104e18042ebc53f0bad5afe14c96bead5f0524b578090b0c700dc97751ff800247fa4a4c9492a15618632489698c865962466c5d3119a25a29cfd76f2769125e2518497273d617eb57922aaedf24c4bb7585da4563ec2c2dca4703a6294ac1bc647306d61668808fad2112615e3238157306d5f7e01c8159065a03ba490c9212fbd61560e98368b0a718b46d841e1865a0782c28c03500723e0ac27c98104a9613634c895392a6251ac25c2d327115a662318499094e1c5cb4c8714b09300f4bfa5843acee1e3cc214963918e258c2ea584782fa04f2c22c14b1f4d3dae0ac8f6ab087) (ReplayFast.packedGroup 6 0x502ca2c9bd117a50821c5c7c70fe254041c559438d2a074cb91590386e658bac80c32106e60d82685c85723b5333642f991099970f041d78d0a985713542824c2787324b12612cc251996309c2e78cd2984b333461285c5185533362e385c91999343e1d083bb0766343a8d1d9012346640c6b2594186920d6c08d591da79e51a4a8651838066460ac82c2230456423ac80c823320962b64239900adab0eacc5648c58062231210bc2172da9417e267905eb19b0df4c664333849a0ccabdec1c32f7955e61559578a9630404a5853f1821a6472084c10927e13afe7068ebea8a71b9ca29559d89965672af3c1592bcd50860189420a84712a4a11593f8b8218244138aa51aaa20cc2bd993d8faa12aac9dcd03236e36c2c9cc88d113964de3c493eea6e707fc9b98202a557182c95558e3897a638c8fc5473897a51cac9ac4cd011645c4487800d279d5d6e22c975aa68b05542678181263a2284a3b800100064d12aacd5590b31254e112899d0c8e254cbba53db800200249ed5933a30e64c6000992f801264b60ad93dab2570604b3458df928a637c4a1539b8ca64e6ac94c2a50e3154fe30980312a7d649e111956eb24b0114c3f5923845655baa9fc4bd2a7d227e018860b113d648614081dca41f095490791f8b23f10ec87054e58da653928cdc2c5233522b64568eb6a85b133ca1652c9a59222ca032c06501ca11cc0868820b23b176c9b252c185364b02c8dc03701254c56aea9315323319c436984c70e4d645e1f3991587a209dac89c52b21715c9eb9381feb223109441a590faa4e3e0a83fc789238619a283ad07520fd429e13f8287214d63e6c7c8040b21b14ac7d7590b8ed6153ac84c41d04ed64168d199033209641e21182d8b207211cc815905907e358ac81c84d1b8d640641f88451aa563fe1a9876b0a9963f617b83792ed163ee7d580511eb163e6146828720ed63de0208f9305023e0aab6d56d01515db617d976ca7af056c9eb5867a9760594c33564f8096593cb2658f5842e18e2c79c947137a554ac78c4332b3563be0ab98eda39248aac75c43703795b4eb6985bab1d31864a9f5537ab4622c441189312a6e17b2c73c17d1fe5598e2c1845f2cc5639615c8bbe913f14ac44f58e3a2e263864a19462b1bf231c8b89138b1bb066c2f858db8c26518c4a29281241a5cba968c287264622a4453922323264ce424992d0b1b3183ca7653dd805e4f74ac258d782b65972c6ac4c128c5634e0178096b1a305acaa7545d89665172b53c0572d4d633e0c09432a64b025445488a72446464c99286f4b19b21dc35887b6ae472134b915481865e520411a58c78d4a1ed43de875506921a12b94c79b0c625ca2c62d8c5050609fc84058c5a1620a2483b58bb895e140438b4be18ed61d642974bbd8a56435a1d4cbbd07522f845e983a117a92f861d983a717c162de8c3946909d53f4e0ad81571fa55ece0aa8090af1f146c08480eaa91b00fca46568b8f0a1ee2b3cc1131d09523ea479678ac0b0c94191829304e1533603184d908e938367518e0d136e37ea706cea328523832a62c325064e117cb024925aabe249276ac2c51da948963818ec493070c8cac9470f8dc25f72089c70f1d46260c08982871c1b383491289449c1b525c7544113822637ea6f4cde903023832387d26b0e1d4f1641d887ca5b7497cb47470f9cda1c3c25e898308660c94370832304f20af4a1493c509c91c3e387898308660c94370832304f20af4a1481131c0205747b5d2db01291c3e4c18433064a1b84191827905b60d3c1a2844b0226532c059870f1ed653140b9978f02f95316191832131622f527b5c323064e05140ae814b027637b2387c11313060b6c1a7834508961b84762843329960c9419182790166117c26c83270e0e1c3c25594c502762fb40ae814b1ed5532e19286e1064609e41a7835105b153162d3817ca85309ec762526b85463b1619283232995044e4db81133192260c16d8ea31cfa12f405d8e27249a3b1402882a1014e39b445a9235258e39061628ea88227260c720926b0132044a935c9b72851044e1a9834502260d4416d82571c92375c111926b1d1a2c4cc5b81471c7150a61a2835113060b6c720825706a63a8c7248dd70502088c0898b3c9c8300fca14923d053a3902a22c29d249950a619194289c83260c16d84df064a0c8c7205347828e59a2935c15b162549361a8834f064a0c8c16c827098d700c41158c6aa1c72db40d68b1a9c9f379c1118e589c8309c405880d69c7f0b14a504e37a88a4b1a4dbc325064653324c1ce5f3176631471384c321c6260c0c0814929f62514a6289429307438c7278051136e260c9a38e3f1b9d260e4db90e32d1638dc04a8145130538fe2618983028a02544508e7522e2251405393cf02fe5e3ca318e3e936f393c02890e309860c94191827b249a49ac7208de5130661240a28e5704e200dc15e89b7012149ae13d828f051a375cc248e351c8a260c0b794bf1ca5493604784df00d60342727d0e31c9e49346e7802f2a81493672790e30986260c0a2922b1142229c73a917111ae2514935924d268e5eccc61c17f2cd15ecebc794631bbd4d1e01797b2a4d737940229347279e05fc765524d84f6130c147926b02de4934a5f8ddea49b130c1928323249949ae19283231ba6493692682bd04e1))) (q (ReplayFast.packedGroup 6 0x10c0524c47acf20d441a7834506a6311c62487391da238bc6f082c5099e4cac022956d115e669473a9263288a3842624d4cb2cf2311c0218e271bae02967548045058a669c05282e904464cac45788b51cea48344c99263189210ec72d4c4998921b4c82f8c4f1c3e4ac4a964c4f90865cd2624ced91c2a10d401f90dd05665fd2247cde7005e491c04987e7115239e491a829b1c9e0bb2052c045069e1d9441a8351068a0d4c47b88f5241a45c499580a501523b5c76d817f091e133499c8ecd2bda3b22623c0432cf2311c74d872f0e7212043b487592fa21d641a287b8988f59e40358043007a5354bfa870319325c540e58351069e0b643b28759068a0c8c19087390d62113440d8c53188e31246718ce919e233cc1b3877b18c9311e1918321188e0dac6278ce719da3424683839f0eee316a627c36b06460c846278d0519d6339410583a50ef65202627c32306422134b9190e1074a3382623cc47189e5c8c6284c5398aa0b846298e79058a388a62ac34f0eca20d4191832118aa35a468b8d6b1a62357c634836f0ee231961d58c5b8416520262acc5518b635746b385030e4262b476d4c5b84120c8c1908c5b1a2634b41b3877b0756520262dc771331a20fc47589ad2c753156191832118aa316c6328c6707565f8264cc043007a0a6cbfa41ed99f2326467e87030d1e33da021d679043a010c1a2835104be5f6cae08eca80875f6cb3c87650eb20d441a7834506a61afc39c872f106a646c0218ed71cd23b6c0f6844d103639e421a87e70a0635acc568d6683db0a6c92640439cbe59e4bed86b50d7e1b0439c872f32360c840f684d108ea52ac021834f0eca20d410e8345334e140c14d844d1c6638c43b287591036388c21a87e7314a35ac4228d66b34f0b14267956c83db59e4bed991b049e0d441a782d906a601a41928323064e49340f68278b2370d441a282572b820874765ce5f1d52389c7658e7cafb71aa43af55c38e0e20fc557559189821b4c4bf893f2f46262447f9171058a417c8c380ab05d25864203989b0b9a570c3e49590aa03130436997a322e20b1482f918701560ba4b0c87c1080e626c2e695c32b21535601e971aa633375c01893191bf5391672282231ba550f6bed92469dab0e24a8087f29d97014426482c52ad931661e1943c98a70c8c1908c5906460c841d283b718a53566c8d8e489a733b5421d94d502fe06040c68eca9a4f3564693839f1a716696c828351069e0d141a98de1044a3742a96c03f2e3536a68b8952c9a9b35344268da8b347055c7da599f88c6129c33386690e5a667acd0c461093216ec29b5363a6c619a2ccfc4990e2e19a2ccec41705fa114accbc41705fe114a9f9c41b10c2114a8c5c15727e533460ab8cd0a14f1f5c8c54cd19eda054c7d741c1807a0702664c035332d331626b848697872f0c6628cc919a133162ca859319893e268538fd505023e22664c5911991459636791650d8908f601d8bbe838308f40e0599b807648bacccc499094e1c62ccbc16529764eec07c599590f6114acc9c3b125a96646502802ab31f020428080d8823701ac08d598d86de082411a598b9096210460e5989804a09e2a87c68d2a1d362e30390fc92fb25f46c54dbd9b7a437260fc845183d661e6078c11107e304acc2c0c1202507060e081fea08f126425285b69b7b411c6de5815893a6052c22c29324d9411682298451eed41160a4815d2089660e3cf87a110f9641e32d86cead5b5ab496f90dcad5b1fa43f3910c982f306460b8bb88277106409d4dbf908a212c6df413b827606824bec97d1b2145860409160980f301c582532586ea045a6dec14b1ef136ee6de8dbb108236a209dd6ad0275301e34a8a3c975b16542c98ac897530a3c3f69324974f2e9c5d48c050b9e304a5d4c5c90b8e301a5d3cba9174e17145d6561388da153a5e4d613050a0a1c7d04bc3978a2f242c78bc2aeff08440599906abef0dfc910807f2bed54d6018852b2efd516e4ce945b2a69620e0c091553105660626195d2afd300bcbf4597fa2de2344951597d9166235caff597b895217cc90f84250c4620d2cbcc4bd317165de261894528c558760c693d92c3a4a8abcbd79727dd65d6084813cb01b0634c065973a2e64f3acb8c6e1053e564c0e187150e2e197c32b96930fa624743b68585095565be2be995e8f6b1ed48ce87810e2165b6a3c815f2039632e2618181014f029c8b898cab2d70634a16590383d6640a9fed3fd23be152c28c8142b2d31f5441941e38e5a078ab40c4af2d01659e10882d8b2cb1e4c1014c85990a0b22a2bc61328ae518ac02c777284a5056a0a89a4a87b00cc47b88f911ba26f4a1e53ab8dc209d20f1c1e32756201432c871283c71c5438b86590ca660120edc03300d900160f1800503b5658e3ed93529aa7191c8854d239a460e7c6a959618ea61d84334595f88be1344255446fa3be00ac237810f0aa165761aa834704ad656e1508272ad77130cb5d56578ffe1bec4089656b11b05349525461b11a229a9d2d4eb28c14cce0179332a2db4e948b69530b2b351e445288bd137a055c2959420b04705fcc1159578a562e0ac27d84f2b2d65560ad889eb2a7063495159518c3e653e2698504b29b14849e8594b8f162ec2371c6e31005652606f956aad6b1b84b5a5947804a050a28ac5170a2a) (q (ReplayFast.packedGroup 6 0x31c438c4cf1901a1d22676c4cd058a209c3954ceb868e0b62674c2a52c91339eb99825499cb1cb49ce4ce3808a4842670c2c512fe26249119591127e23fc4a5905f05d22124acb4cdb81fe045a66cc16331713356400876c880b0c642029179193516b62d69660995f0df43db413f889e4f8c20a813e8217108c0854c9b8ef60edc1974c998f0a59aa646c37f2bee01fc91081cb06b60da4346825e8f0f1e1c9c943778f0e0ddc19e410f821e548231dcc810c761e044414c7187be50e2633d96923b61c5a632c2b902e2205cb694c5b898613047b34c558b5614ba629c5a90a5d314606f93e0989f0c244434c4dacf2033472f4c498ad653b24dfc323064e160cab24769805e5ecc45288bd0e83037ca9a469f904e258a331c4ad32a1010e34f8e5f008609ec762866300861d041408e488e831d0434f804304f63afc70a80bf24991d063318043050e09fca148e568cc7010c13d8ec50086198c14380408cc71d04331804304f60c9419089bf0d6a1da410149bf808609ec192832103f61da601f8dfa8cc71a7c021827b06a20d1412f86628e83072c3a0804304f600f4bfa824f137e3b3c1438c491c211d06021827b1d8a1d04346869f008609ec3b4875906a20d146268e67051a390c331825f007a1984b6b4c4d8e821a3434f804304f60d441a2832506460a1c13f8c4d1cad1d06346869f008609ec1a88345064a0c8c3a089bf189237bc626d24d04ee198c25396db04bd312634f874500861a7c13d8351068a032412f86631c9126fea1480428e83010c13d8ec500821a7c02182811cbd1a7e021827b064a0c8c62646638ed21d64190866103f9123e03184d92e91097626c80632a961a9c23c40a5afaa5cd2021c043014a0304754825d1d0a02f498c425d80860314052cea900861da43b28759069e0d1412e848f0e7a1cdc39f875f106a1edc05298490cc60104756869f19aa336c66c8721108e326c17f8cae814b123c02187371d46010c24787590e7e1cdc3b280a5052a206a052c043091e1cf4627825d0e6e1d643b486630d3e1cfc3af95c11d5a0c1c18583450f6e0d3c3b2883506a226fc05287412a1e0a5473b40a59b5602946a649bf891e010c39b873d0eb21da46278663060e0c2c3af83450e7e1edc1a78765106a26fca798d8909fa62940528eac937f0c8c1908ed30fce1a7c693448f80860974089848f018e3812247c11304ba010c24798bd1ca1123e754804331823afc369832506460c8401b848f21aa0a5413882ff2879123e01b8ea90da6010ca278c51248d09760898ea90086312412e8e2d1bba3814267802f091e3944c6089bf1d7e0a543699247289e4354628cebd0fce1cec76049bf864a0c8c13882bd137e498a247c113189209747028ddd00860c8c19082932c0a6304bde82fb1d7e1b4424781fc989f0a4c021425d80861cdc0208c491d521b4c12e80430e7e0c941918dd71bf6389c756802f24c6133c02288a1248e45c43f380a91cda0af4153827084bb0d44021873d068a09743af87590e7e1edc39b87690cc63a6c2808d88989b0c041384c498226010c0658e8493070af413c470f8c8e32ea247c63f28a1010eb3c848f0e5e010c6248ed10e663b6c1a287590f6e0d3c3b288351cbe1da41a889831cb209643338ec524d60894a878707089a13f43874043acf2123c397875f189e010a624c34f2cf2123c397875f1cbe010c1a8834506a602fc0618c51189231347594c49868a0d44b3c848f0e5e010c061825f0a021ccc3ac87b70ebe48946c4470fa34e3234421884d109e36d2247c48f18923ad43878e152cf2010c06193c71bc9312672f870f091e38540219679298a00b462487391db210ec04988a9114e48d446b82e9057a48a40bf81570365312602196790ebe313a247c70f091e31246fd4c519c220d441a280c30a02372c12f94cd045631c47004c49acf21ce43af80431892313e28094cc989b4f1c6f04c499cbe010cb3c80c31bae00bc94988a5137a31248bd8eb298934b8473e448facf2140c2474c4791524872247c345069e114c623870f1cbe010cb3c8ead09aa0d441a78345064a0d4c191832108764b4490e88a9114a488c91a88bd2d1e0bb415e821d01865f7413886d1093a12a424786f30de23124b6187df0c7e00bcb078c4d05364a6c73980170b7664fc93a90d8989b394c72298af0b6a653471a4c49a5a210ec1928323244648d4a7296c304aa5a3c17687df057a030cbee82711bbe374c24e84a90b7616d4c57829b028a14846e78dd1012a00dc0e980df200d311e6fd870facf202fc021469fa9e63a6a0f6c83f156102966df8dba8087397c1a8834f05b259e43ac834506a60294623868d1c4e3904021869f1dae1ccc3db81ec8d3f010cb3c80a5188e1a7cae08e2706a20d3c16c91890e1e3ad2021d67900860294623869f2b82389c7208c4d01921b9c34687690eb2198473e94d50ce23122626c6e70d1a0d441a782d9064a0c8c6268c5104f21b446274c5180765c52626c6e70d1a1da43ac86631cb208943238c4c989f3864a278e5929aa18fc37889891e6e48720f6c50103d91a7e0528c471c4e375c1158045334e3aa2052ce272cf20d443b4868b0ebe1cbc39c869f0cda010c05298c929aa312476c8d391c29312675482c5099e1b4c393898d1cea35646fd40a59bae59e43af87390e5e) (ReplayFast.packedGroup 6 0x1982482c15b1f2d22463c7982e90f329c44268a6e8a6721648d643ff82ae056c7d2405980b25c821dcc58309b6637217bc2f71a2d0cde43c966a852322444a841e9821a60e20d0d639134504c60a69992825f140c8e540859b3a351c1b680851a3e06844d588e916fe0dd40988cc3025e0e74a178d8f03d2367c1de83a517fe34cc19b95f118f2072c34a8dbf234d07a61ba839d285e363c1b68d9323b258bc5ff8c7903960e8c34a9210825f04c466180851a3e2dfc6ce8d8703d20fbcb1f812e83d304c46618d9d010a347c0d089a512da351c6c388511b3e22043b890e107aa0fb46998bff0b264b52098cb7f1b3a021468f81a11346244c6a38d8710a207a40988d9f110243840d88bff07ae34cc20091ae8263364c09841e987760ee46cf8d9317fd06865bf8d471b0e21442ac8d77158a0dd47c881a118f258f46c781e903f2336a0d0c557052235f2042cd9d1b0e0214097c5591aed02166ce8d871a8e214409785571afa2dfc9128085034231e4148c07f18f506866ce94250d1a1ddc194836d05221a4c6c78d9b1b2a1e3c31a919f19fe239c4938905065e072c33340859b3a351c6c38b7f10a204bc2ab8d7d020a5094912877706da021444889bb0362183c5ff85332442367c4408c7925aa43841718d3307b6330a042c2db0d1a2b1419781cb044a31e41bf9617010904be6a38d87025e04c60d88bfe825f26b44948d9d16fe4894428836d0262239c0d7843d127633fc61c83ff1a66040409741319b3a0db43bb9225134a240c1978b7f10a22b1416d81af187232340808c7905c2073c6cd8cff1986108c05994b1013203540d084d309f604c496e412f825e02cc0d05225876a0edc5ff8d9f0a6715646bb85570b661e2c2994c71825e107c63851d987de640a476c7730f5d0c0e1bc8303089514ce29985131af9239e201843c85e3073c1b442919a3e074c6ce86950ee60dbcca18d9f05e2239c14842f19b3a347cca18d9f03a61a543b9836f073a0a461978369120e20f442888e91b0e366c6df8cff0522330c17a87071b550a466ce86951a3e074c1b48d9b06de1dcc197890710a2361c476883d05c60bc414886e71b57140c3a342f185e2351c68f81d31b3a1a543b9836f23b20e746d551d985e2351c68f81d31b3a1a543b9836f11ce36ae197890711d2366c6df830119fd239eca18d9f03a61a541b783b5073e0ecc5ff8d331986098c67f8dbf11d626b4b1e883d10a2361c6cd85af23b10bc668f81d31b3a1a5431f836f043a0bc467f82090462239c4758903135a58ccb1e883d1b5648940fe908f062a1b3a912c30b1b3536ae1ce845085e3347c31f821d1b560bc40fe4dab882e074c6ce86950c7e087484786cf05fe36aa90ac37107c2112a178cd9d0d2a0bc420b8d1f03a636ae5bf837b21ce114c1ce8daaa42336fc69991a784c633fa8c2d1bd0e2545f616e9636a2f31e0cc6650078aee16ea76dcc8b16e5282ec9e883480c3018405c470981da27722f2c9fb13fe074c50545e190ca5d3418a841b10ca45f42f2845306960df43848edb0a02401c2f0850316e5401eac0850309ea17bc689846132be153a76dc31510ca401c76d470990ca0c5438451738efa074ca404ed982ae17ae0a38f6c8bcb106c18a886508a60df48be8edb07d20f9cba68835194e17ac2f285e90ea666845c04b6396ca155c5b145eb8faa1f5c18a88652e9a17ac76c500785461d1a76dc8652a751c2627d87089db312ac68987098e121d1a76bc37107c21132769c4fd1da31acc2414ecfa40a5b92766c03728d93b2ea0892ae86d7130cc6f84e6846f100c104836b046d3b2639987149aa744346a9908a9d831cb43fc87109d7f07bc8d4474d88660574b10465189a61344879464d8c9a1d343284ebd99d6264275ac2b530d93ace26192169cf33414acf4e779b5a36bc4268d4e9ce748549db48ab850e22aa734d2152b09399e15196489cb745c4369890f001a461a72cc6e10546270a238c7a50f4611c2720c2a30dc248b472098009caf1cbc268847b2935394eac29173230d36de6da8db7109a3552728c80d0e5a1c4a727c4af230939161a583470351390e37e870b095539062bc84a1273533de14e81c319ee492271ac5852b3d38cec8a809e9c630dc41bc82009c5f129c01484151c5b105c13c4e23894e126415c8e1f9bc21c5a70ccde105726662702c3d704ed38066f082b5333137be3c5852e9bcf1fe4402891c9bcb19c45544de19002204c48e4ddf89261bba6eec1c705aa592267cc2a5096e1b8438c803f2782564c0e1924907be33e2671c2230066338a6e9c7cf24e5374625a809e8bc7178cabd4dcf883206a26dfc20905c208c2053c4c3014d36ee9408911290a166a6d5c83d06d1357e01994729abb160cc23497f850e09544bf898922e23cdc8c380012b09356602e847f010d125e14c84972459353614090b09a7362fc38c4d31ad261c5a696d55b2865349e37084b70955345e1bc821104ad344e26984fb0955266e4cd953099d70844675825e9a1323f445d95349a0f0b14a4a4d058dca0e4c9604cfd89a615fc25544f189e216ea66ac4af0e5e196466a8716983b1464acf4c0f8a8a18a25f9cc0f17de2fcc4228bea981f33f460e8849181d33f64238851182533e610183730f1a0cea67bd35f040533ce3709593132212dc9e0865b083a))))) (q (q (q (ReplayFast.packedGroup 6 0x7fa60ed3552929305e73c8e0097fb2ad45fbc11913c92f965648ad1158f118422f855713ce55245634b5d8f1219820fac9f30aaa27a20f3c1e703ea00aa4cdc34b23f9228e02e980a90d745c497d4857b1620e7c1db8be48e1715ac0a992aa8c771b841c882a30bf7651c13b45e787220a8ca6045dd8cb63eca277c4db0a8a65ec9144327886e5bba0fccdbb128907ce19380e92b3d05ee1a4833b2b49034e32d81f9007a122c0f987010e1a1bf476280d3101a005c38584d132be30740bd41f38cb607e401e848882f711e43d1997081a700fc32d80d31f66034c0bd865b03e6059488541f383f2196c069817b09de3a6c01e801d0dfa1c2c3ef910b1d3e447ca5d81f3114e179c8c984ab0f9e4394acf857f222513be069803d0cb63ca20f9c65b005a228c80940d38bf621ac06981f902f6007401686fd0e161f7c27784ab03e6158c74885dd10ad147ea5d910e83e7007437e870b0e1a12ac0f98ec50c7507ce2fd870b0dfa0074255856310d6034c0f9817b007a00b43ef815713363c9428f8f26933705ec06981570f121c2c00e87cf103a1bf425585630bf621ac0f9802d0fbe315c42b9109209e42e48b680c5201d215e30a957483e705ec0f9803f003a1bf4385870d0e02134c255858302ae215c7628b5c90af1e8c3cf8175182d034e2fd803f0e1a3b140698dff16b9034e01f8dff0e021c3437e865b02f63b1443585fb01a600fc00e870b1f623ebc4cd84ab10ae18ec8da499b89a256f47db8dc11f55215e01e803f1dc21e2438686fd02f63b142fd801d0e1612ac3e7863b103a3db442b80df018a266c7ac486b807e21ac7dc4b5d803a1bf43858bf690d717ec00e86fd0e1621ac67e84d30f9e3ab4757959e90d705ec88c87cbb0ce444231dc7d11c6917ee0fc803d0cb6122a2eec1651d2107e638081f30bf607e431d886b0bb90ffe0ac83fe8c7717ec0f9865b0dfa1c2c3808bfd0f6a60c22fdc5fb03f205ec01f801d005a196c37e870b0fbe18ec3e58b5d1c22384c7e48bf799fa134c3e7959e96bb44042fa84d309563f4c2b195748f9705ec32d910a8c7707e40bd803d007e00b432d87df22023ca431d8ec722921f2cb2791328f97005c37e870b32be1344662463b8bea3ecc88985652aed07e601e803f0cb61c2c38081f90c761f2c7948fb3220230ac8899013008a2ffa3e5d94f220118ee0fc85fb82f600fc32d8fb328f6442a2e3c5c70b9235f228fc5fb2ae912eea5e892e83f305ec0fc865b0dfa1c2c38687890e0214c425d879f0f761ed4436834b068a20343fc959f0c76147c86a87cb0a5643f23e5ccb91a320ecc69d451f803a00642828cfd094213442a8851e8c771c04386870b0dfa07e4069817b097621b432d87b50c7620343e585312bb11f2e86b8b4f16ba0ecc5b444bb82f614c40fc81f3007e196c38587010dce60c425d8bf71c1a35c42958faf0f9644242ff84bf1a3603b4c5c47cb8f46007432b865b0dfa1c2c3e584ab0f9e15fcacf4cc5983a11ca63fc5812b3d2fde29890fd0a5635c225dc50509a256f20bdc70103e631fc0bd84bb0bbb2ff4c1844bb82f6177463f87ff1016205c01e803f003a196c37e870b0e1a1c0425d857732a212ac26b8e9f1d8a567c8808cc5134e144c5fb8fb302c6436a662c5b7028a3ecc794899f21e912ee25d8bfd8cae196ca5a89908977196c25d8bfc99873a7cacf4bfd807a444c794964f21e912ee2ee84bb18fe1ffc01e803f005a005c32d870b0e1a11d423b84a10f4a3b14acf85130b6e05147d990131e52228e45193128bbb16bc00e86fd0b5a205c00d80190e1a2ff42ee88212d252ff640b801b0dfa1c34b4984bb00321c3437e85a10b5e46a40a0841d027a16a45fe81a9021a147a5fec5af0b421ffc37e870d314e050409e959f235210741af81a8897731fc00e86fd0e161c0425d8c2b09aa16b225dc80b0cb6467463f881703e61c0466184db09b256f4c1884ba97ef2fdc5fe855717f1330e405865b233a31fc0f9801d0cae1bf4385870d0f121c042558ec5255a1e8cc188e9e991b438414190c28977196c01f8fb3223e12ec889910121b6181466c4c7f8e1a1c2c37e865b007a205c00d95990afa5a4a5ebccdd19be211466745e789aa1364243417b9016196c37e870b0e021ed2069c70d1d8a034c3e687a103f200f40f9801d0cae196c37e870b0e1a1e24380959f0bce05ea42bc03d007e196c7d98ee118ae3e4a0bdc7cd0f4200fc00c885723b6522441d936b101a202c42e97ad191a05ec82183a9182e436a2f3c7a1214e33f466284aa81a71c3476280d303f207cc32b865b0e1a1e243808bd681a71bf4385801d0f9a1e8401e81f3007e005c38687010bce46b41a7841b084a495cacf831719fa034a42bc85723c60d1c8d645e79016203438587a10032195c3c4870118fe0c8c8d990a732e2179c298851e98ff196c38687892d3d2f5e3e687a1007e00640e58d0b23b6522441d936b107a2034405885d2f5a32340bd904330622ff41d4836917ad315e380822b03e61bf438689c303f2315c32d87890a6231fc0768bb907be5a7a60ec7a50fa23072646c3550d0931eecc4814098f30a1ccd382c5000246625ffd97324552dfe3e6878110ae206a4d3c5b326a10c461bc8311240d239e4d388e692a3105c17e90e692775644b9a433183860a6c19849278f06) (q (ReplayFast.packedGroup 6 0x1e843e692e71bc2470410186831476020c12d51cb80860dac9578847108a49d495891cb15c94ac6231845f0f461a1c6f091a186924682957c46308be2c0c8f48a42a4eb118c22f8aa923d228ba939c70108c6117c3418af29da748948da858f0d1a118c22f92730d060dac22f8aff16021a544258af315763b4c5725273a44a46d42c7868d02760dac9268aff1f222c0451d883f06f2481c581524d88c6117c34152258d1a118c22f92250d0e0d243de52439482210c52152258b1e1a3464089eca42317642a551b58d1a163c231845f15fa1a1c1a482fb236932e665c8b048b1f163c34684a709321ed42c791b5a36a2c128fec38105f546d63d5836a99d71e843e6891c8b1f33ac2c7868d236a66648dd844f0a0244ca8dacceb0d1a04ec1b58707236a1e9c8fe844f239713f43a451b58b1e33ac34691cb236a44cc2274c9b86ca326a8e5d1cb056a1c1c2c78ceb02760dac8a48de5086a4844b1a844ea4234844b1a8b0aa42313f41b5963515da2ab44209177161947f63478ae310962be28f8c4a7093237841518718a39704ec346858f04b633ac8da8083089f113c55c51b5ac6a163e675868d027600a400e845f236a1c1c8e586910d262bdc55c89992caa0804241869115962ae457c84a5093213f48a48ae30b6a08942c7908aa3971a3422f8a310a02120a8dacceb00861a3409d8029003a66640ff91b5239628e43478a3f0f3e26648f18de114560df40eb8a2f076642028e5c68d0d221a4c57b899923c62a041be81cf154e0b8c83b51b594a61a445134ceb8e0633ac3468bf70e0204ec1b587490a02140c8d38a41147e212c51b51a78d262b028ccc58f141144ce22f8083090d3f26c628fa11f2609f47c14ebd95822b0c41f8ac499d746f4380870300861a3409d836b094e00a4230845f0e9244cc8a48ceb1bca3af47e4827f04ee0e4c8b6959f210e19c4849516d88be3a043388eaa9d7b04ec34680c9017e3af412d4ceba2921a3401482831f92032467480bf19d5452622f90c10ce242d2899ca5f14ba293442584fd14a14396231846122662a6c55783b3108e2a248728b0ea267118c23083c1077620fc53b8a8d156243963c891b2a14f3e945204fc988be3eac3388fb69bcb117c869867121bd2fde2318029003a52dc3c18666827704ec01483012711113e3478ac082772fdc09d8fc908be118c341836b068a0d3c7368e7d1d363aa422784371bc93f2624c8bf705325a647e4813b093e65c27e4c45f08c61a0c7408e9f1d5619c457e4e79960a2bf465cc69314790bee253849923c61edc3c1871082772fdc1b582fb1d3e3aac22f8e810f421e7c1af87a3094a127c013867115fa2bfc5818737107e211c4138b0115523a5c1e983eb24b6620409d42fb97ee129c0148cb91cf23f2417d98329f233e445804fc9855e129c24c8cb90086378438c84630cce1e0c3c8845f0d061cdc2418fc89fa7297452a8693144d21ae253802908be43d4880998529f621ac4a14fc9949a28c45608a7915761a4c0e7908e9cf30abc253849917ee32e40218de10e32118473c4fa5945e213451f4f9195fe21345544e23953e2b044268ac299730abc16d84a7003a117cb4c96cd197261ac6268dd71cfa59e4746821d0096032c6fd938b28f12fde1b5873117ee388c9358cb89c47129c24c82af0e2e1e7c3d08e2316122c144238aaa9c470f4c7114bf78e620dac5fb834d06b21e7c3d08b09160a211c2278aaa9d8f28f40e98a849b1f2c1c582884d15552fde39884a7093260745fb96791b1d3b165848847160938d653f884915152fde71a98c117ed38d60658731094e12649ab8dff1c9a39c4144829914b5363e6c78e23894e00a414c82769b1f1cc424c84610fa6479c9cb4bf78e620a645fb4cd99612210c5834bf7894e1264014846119b10dae1b58d8f17ee4f1c7974bf788be43ec5fb836b2ace441a5fbcbf709fe140c55f4e1386f266725fbce130c1e2fdc8884e13956e14045754bf7894a126400e8023093e384c240850517ee58d40438c9923d616d25fbcbf71582387e2ab8ab49c27118422f8e131c3e2b044f285572a922ad270fc01d0046320464180869c271404708c08113e137068f898ce9b3b479c3884d95a4864a126c7c45f21f535f6109868a9a671e34100436b86d63ee268fc3df04ed346e1718abf1a331aec51e4d179c0a07ea685c0ed15410dae1b5910701920dac8838d0b017e4062685cf2f08be43ec26484a5004e00c4a059059283205fc09e816d22220454298852b13cd337ec79967c86d70dac86180c7017a129c014845f19be43ec7979019009609cc15e94a099bf0dac14b90c299bb337452583a714ed33761d0839f148d0dae66e82db09be342c1b590e108a210cc68b8cdf153d345e870809902b2280a66fc2db094e00a400e845f149609f484a8ef91a2e035c0419671145e52dc88f91ab19be2ab268bc45f01765dcc67c436b88be43ec25e801d31ca62ac888816b0c26518c82c894706d626f480c80bb25ca3cba685ccdd05b6137c3a34cffae5a265a66fc693155133760898cdf19ba3abc7114cdf99ba117c87d9123097a13944a288c719be129c04c817102d6296c888905905024c6caf2909499bf126400e928a99bb0b6c870845108662aaa66cc7150e2e4c148f34cc58022076265cc4a709320abc70f4c57ab3e) (ReplayFast.packedGroup 6 0x74483b4a7bb0b6073c0e88a8094e704ec72f8e631bc242c424f849908c6129c9738ebd14e600a400e83711c6229ec83b4ebd8276398c72f858f217a129c014846123ce3af438693049d7b04ec2c790bd0cb2021c1b584a708c600a42308ec51dae481c358870325ba3af2903c36b010e163c09d90bd1d8a2afc76bc13b0b1e42f4230865906d6129c24c84630d6e1acc38b8b05160e20fc584841b23663b5c54b8a85075642c415c83e71f26055c5074ec5953e388c35b8d8e9c331adc5614e019c463b12043c13b23d6398c22f90b51cbe163c85e808706d6129c24c84372162481cccc87111c32380413d872f1f2641dc86090b7006e131c30e9216a40f0dac09d91eb0b1e42f40438429240e388e35986b11c45481e2c7813b23d642f404384291d8a0daa8f5c43b06d53b166c786b7157d1ae6427885116151a969398b0b10a22bba1d0c5030e91021e2c7813b06d6021c74f8e9b217a378421a90da810f0bec09d836b010e1a94190878d0d723b1448e87cd0fa647ac17190b107422a644238a9ca3d747ac52e8707160947ae423920714c13b1673184351ce11ae6253802907de5f0a352c13b06d61a9435c8de10876397a35cc43b1cc51a9609d836b0d721a9417d821d13ae04ec1b584a70932118c24f84351cc641dc9738a7a977b155456c4a7ba17214c453d408785f6087409d836b094e12642318461093e1e7c3c0917f272a47ac1a289d71bc24b9c2978087086a42e483b8a7b8a560cb453d40878f021184297821d003a008c5228bbd010e1af45674a45a1623c74111908093af00a400e865b04011ae672f84351cd911364248a3d294e290a17dca4505f645fc8f5838113ad0bee2268a450d720dac23082fb294e1094a4f8b0510a22bac2ec8adf0aaa314c56742fb86d60bec2268ec525c24bec51f86c115814bee4238a430d822b12970c4a709321c549038b049d8b1134522836b0e023b14522870d05f6196425384630052118496ed1b304ed113622682fb145e2aac96ac6c1153d4ac63838aaa9da70e048bf4c538f16314a522c44d05f60dac7698a45255f363c3608e22a4eb2c344218b0a9da7113417d836b214e28f435e8a308d73113435c8a2f094e00a4139827923963b4c3838a3c9da70dac7699242a3fb1e7c253849908c6127c3e992e7303d1ae617d84a708c600a424f97dd04f2472c8fe879f0d7e1ae452293830fa6607a8fed1cb094e00a413c8273089a0dac8fe8ed3244b2ab455895c3155547f6253802904e60dac8fe9207161a2c1442187071615481e4268847161e1c1c58451fda39645de253802904f23b4ea6891629d0b109c8d64e2f86d62abc556883f10962ac46538aa4948b129c24c86bf0d721c424fdc4370d4b10ec858444d8276129c01486a506f229bc17d86a5089a0a8c25384990e2e1ad4ccc444d8d4a0de409d84a7005238bc22683d307d209da352c13b0052007435289fb147a010c3838701144e28e40ff96311456075c7268de114e528ce7068e8493f71a9409d89b9869a0d143facde108a11a9609d836b148228f43528a3f107e290c903837b13ad1a9617d813b147a29042c786e7094e126435286b106fa28ec38c8a390c621de4325896f137229cc1be839d07ce0f3c4fd8a2d0f8e1fd42ca968b14650bee17d8a451da645dc2148c16a2ef0dac6c791fd14793b4e52282fb0b1e04ec85e8e9b1d3e0dac6f090db086a305e51e8379155529162c7813b217a3a6c74f836b148a305c6f087070e02436c91284351495305e5228c1733323b4c8de8bf69da70dac2c7813b217a0bec8bb999908c61184853837308762ab453b8a4b107e212c1e08ab1154a436c1fa91bf236617643c78ed2a2ef10ec5574c17948a0bec60b837f13ea0bec5228c1707020dac8bb9273155a212c5525273909a213c576517786d6291417d8703182e0e041b9858f027642f48bb846308c210d43f48aad14ee442c41f83c307562ac45018a8d0b561e548d951778b1e0a8c86d4c1785f60dac853838313ad291617d836b06fa0de451f8a45148220fc52185e105f60de41be8a3f06d62914520883f14860dc4515858f00520074ccc8a2703f60f04b5190db3222472a522c7070e02489451342fba49a163c09d90bd1d363a7c1b582fb1bc2436c21a8c170e0e1c049128a2714962954c7e9177223a29143908a60a44b163c74d8e9f1bc2436c24f849908c6129c973813b217a00a400e827d211e080cac987d32381305e1b5858f027642f474d8e9f1bc2436c21a8c1715553b4e55085551545305e09d8a73894e00a4537d769236a113217dc36b094e126453782fb0e2e363c717813b14e30a8c2264a6f9da6163c09d90bd1d363a7c1b58461244a29bc93a9273086a305c86d4a6f82761d242c7911d244a42f41b5976d04b6030cb1a9013058a29c4539883f14dd49d62c7927531fa264293ace9b1d3e118460b527386d62ac4557883f0f7a2ab2912c58f223a04ec3a490bd06d64894188843b14ca0b1480989910186096a912d9112eda1f64ac951cb894e00a41518272a36b105413c4ed38b1e04ec85e836b087628bc2288453332e59ca2c7c46308be1a342c791b5244a3b4c93a927323961a5455d91e9146149d6231845f0d062bfa8e5d1b51da61c0438380430b1e1a3409d84a70932118c014801d093e117c93986952396))) (q (ReplayFast.packedGroup 6 0x297c09d836b094e00a4544877d0766455c0eb8907210225bc1fa8b0704e60e4c4eb8ccd160218c43278ac30d222e54921464b8b1e021c2538029103e1e0440c87d307e609da2f0c0412122075c52d458f8276021c1b58a030b1e1784508864b109e21245098a150f021f3440c464b8c9627fc2f093951421192e504832913a61784508858f010e0dac014801d190259ecb358a130f06283c02086bf0fca08042f2908a8bc3163c09d8a0306d621445048a0f0bb3140c317458f8276280c1b584a508c61184011849f004e163c2ec8a1110a2211c5048a15141e1e84a53885b0f9a010c05c813d13f2200c48e91630f1a28044ff839f207e060480245d98276280c2c7808706d6118c230879f0bb228244248a0f142a177e021880316fd176609d8a030b1e59ec4e9458f86d6129424c8461142616f44268a1108171e1429a43cd8f1614d209dc4a700520f3413982fd02750f36184813a847300a400e87891a6508d646d8940827704ec2288235079e08e4229837b13e10c2e0a390348473129c0148e2c846b114400e80290276129c24c8e33094e00a413b83d1072208d209dc4a7093200a400e813b062a1144719813b062a0a84228413b86160dac25280270472114409d95dd079e0fa40a08ed91426284441f85e1142904ee205999706f20d344eb808702760c2c11c845100860dac014801d079a57cc52e858f14be212c41f8a5114c264443a384fd32c21b2a2c7c46308c2177a205c08702760c2c11c84510086118c2308023093e102c05c841908a60d342c783cd14ba176452f85df87d6200c8c589fc8bb30dac425883f14a2298428185df0c59163e2538029079e09e2205c30b047211441b5844307d203542f0850308150c2e253802906fa665c2c7830b04e5163e1be9997094e00a48da8452879b129c014801d05f64b041e691dd03f5110e253966485ff177c8df42fbb1f263da11cc30b094e00a417f8272827704eca9d84a70052555c228813b894e00a4c8b813a83db2bd43768b06827704ec04384a50932007411c809f03da0bec18a8443061e0c6c1a18caf23c61e142de918a8687301c57a431b88c600a400e811d0cc20cd40fd42fb847204ec253802905f60c6c1a1999d04e50d0e231845f06920de43438e788637021c3a142fb93320df48f183fb082a114a0f6c08703da0c545074239810e0dac1f482fb141e04bc11c42fb804e12941e7814105423b6211cca0f1412284c2f08841142907b63a18a0e8277021c88d813b03da0c241f490bd04720a847d94239810e446c1b584a50932055c9688a0f221604bc2dd41ed894e126400e809f1f66055c4fe8287051a42f484782fd261904ee2538029322d021e0f680870276472c22841ed810e04ec0f685d908a107b62c781ed1d363a7c043813b0fea098c18d81ed010e04ec25384990e2e1d242288263010e163c0f6823905f6087400e83cd225264140618f288637021c20b858f03da3a6c74f813b06d6129c24c82d9069246846f082a30bb247c438b839322f26444cca840a83db0d0c18d81ed0086021c09d84610c960f3c20a999908a60d341c991e68c970d0c2ecc4a700520a8c13b440b88161764578883f15dd1766422884b161d102e5858b0d10822bb21d0c3cd04ed0d0e09d8451010d0c6e0f68043010e0bec10e813b0e0e1c041a1963114f639343fa41ed894e12640f687110cb21c5c043813b08c20c6c20583a123ce0d6453843a187421142205c08702760d3c22943a1894e126438b83cf094a1f7420d84528637129c24c8717010e04ec24f834d068a247422883e705720e5411aced9141d07b604382fb043a04ec0f683431372021cb18823905f604ec52d8a8505ba073c5368e491c9a3784bb441ed810e04ec253802907d207b41be8a6e83db04ec04383e923420bec10e870d08c6117cc074087846a0a8c11a808705f608742c7813b06d62aac02181ed1d3e3784ccc8aaf17ee2ab442583a1154907b65258aab008608742538029068609dc0f68aa723e207447264235893208d400e813b010e292c17d821d06360d0c7e4809f04722aac16e8a6513ae2aa43cd80430b1e1b9c1b584a7005209dc0f68aa70e320744318864d294e5a4c3e991fd1c8e424c4b58ab12afe269c556882521162a843b98527112507b623184610d621c0432c8aad155e46cc0f6434380520074b37431b810e0bec11c823514962aac10e858f06d6129c014801d21b609f484794b703fe09dc5568701070e439211ac235133e0a7c7528a81010e0dac5578aad10962a943b882fb06de1e5c5398aa7244a163c373826313ae10945468aa9107238bc18d820b0c62176450c864b1546102c4b780fd06852a06043836b046a0a7c75291772449275e231845f22bd267e04392b0846b021c958808714ee0bec10e836b094e1264014801d046a08044eb87030f6a363a11ac087155e0bec1b382a50472163c37384a70932117c5398aa70e22074c847908721023e0c326872f07560f0c4b8909321122a344cf88eb04c608d41608a6494e7021c1b584630e06363c3c18ec52a510d06090903e847308e409d858f217a129c75e849914e61c4439790b733320d041528f92868309ec22f96b1216908e609d8ebd14e6666414f9076846708e41a0823294e73af409d808705f629cc9588aa7043a00a400e81ff1496) (q (ReplayFast.packedGroup 6 0x16bc3c086330f2e2dfc3fa9209146e212452147f59da628f23f0cb0910922baa3cbc79f04b2118c23086e990060d148bf463384661e042c782590b5e0f7c31f82f5010e0dac28587651c92206c1f98a7a8a171e043cf846308c2200c48e8b7f0fa638d40e99081073e2a444248a9c84670f7c1198a891586142c5ca8a408a1709640e9850b211e1af4583450b894a12643469655160e142c2da423387be0bd412c858f010e0dac2528499109e1ba43cb80410dda1f9c31985b514fe08cc34696548c67021c02083df0dda142c3268a4c84671de422b845f03a6421c8408c9b02de05c4483902f30a23e0c4b788e90876023406f80970c9e08cc45086332a651e5e3bc884f08be33645428aeb0f2e0c641db81d30b562b7c8488e4b210e420464d8acf0a121f840b88901120e224c7c188e90c8210ec9e382328dd327f417a836b109e58d451b850b14610f7e17a82590b1e021c1b583df08c616bc2ef978b0c972b8c4288af68bbf118c230879f0fea2b8c4248af50bbe2bea1efc2f506d60f7c57c884d109e2bd457b8ae31572142e22f86bd09fa120a1efc36b010e047409d8e0085eb04ec043836b08c60f7c17a8669023a1e2476242f584b2163c09d8aa70c96142c55785af0b662a9455082f5145e21a449342f582762a9c2858aaf010e192c020804307be09642c7846308c20bd41f986e9100629ec72642f58276163c12c850b155e16cc55085af154a249c1ef813b0a162abc2c782590b5e2a944128a7703a642043258087094e00a43c0881b0fa62a3466e827905ea4562412c13b010e0dac3c68ea510362ab43e688451561142e043864b008204ec1b586ed1496142c556884b104a2a92285c13b010e192c020836b0fce0f7c12c858f0a1658d4517450b8a16420475285e183a629da285c0410dda292c253802902e20f6c5288f83243a22a491a830d20ee260c17443df8b1e00a400e83df0a16269c2f083f107e6080a4d3c58f00520f7c00e850b2e4e0e7409d8aa7010e01043748a770efa27e455687d9942a320a374c3f107da2abc3768a4a8a1704ec1ef8aa70396273412c858f010e0dac22b845f0fb22abc3bc85e100821f9c3f086ed0dd2434c7358e6f1496269c556884b154a16ac55089f903d628bc34a90db0a162aa43538a9e8a1719b431886cb0c9e13f44b590d5112612f4285946693f32a9c0e584630052007422f8a77040258cc8f28907155225bc34786310c9d269e09d83df134e32044f049a780520074537899fa72a08022f0c13b07be0dac6c7899f272a17824cfc029003a2664b1347d987be09642c7813b0b5e16cc5528aa1155604ec014801d0fb2156455691bb2fa51f6609d87d9124f156455647d98d7a2a7a1efc2590b1e04ec043836b08c60f7c3ec85af0f12206c55286610f9a2ac44228aab0d622ab23ecc13b010e0dac23187d91b1e1e0c76286608fb304ec043836b1d8a2abc02087e708c6436c33087830f562ab21efc2590b1e04ec043836b094a126423183df07e60a9c3258ec512f61d2c2da84fd153d0f7e2c7813b094e0f7c3ec83d725811f66557836b094e00a400e81fb237a2ab441f8ab10fb23afa1efc4a707be4b0212cc58f04b2129c09d8927134e2aba493c13b010e0dac493899f023a2a9c6a987e500822aaa4cfc36b010e249c4fc96ad027629943fa8aa714de28bc0e981d1133d29be3618a9e94cb0dac043892713f25ab43ef813b1b1e4b5409d836b010e1f7c6c780411f4a29447628aa694a31bb40e9899f94960fb453b492786d6021cb5687df027600a400e89271b1e267c96a8ec52e4d267e1b580870fbe04ec6c780410fca267c885924d155219c4887492786d6021cb5684630c962854493836b010e192cb568029003a58d4b934a158052007435886bf2e4d28261f68e048c9704ec55545e186d600a400e8ec5153e1b0c10042598b1e0dac043864b2d5a17841f683db14120a6c12c4a098bc20dac04387df0276363c8f5830d236109661b5808713f21fd412c8af5150a074c4fec9d7147927e684887e52115275e5ca8abe933f117c87b87e521e11e5e230845f2421096604387f506d6213c02087e5211609643cb8d530d7a29e40e98a308f2f2b8c3cb86bd15711e5e043812e84b3129c18383810d7e0964bb698108bc3021c253802913ae267c4fc83810bc21afcbb682728bc31fd452d8af50f2e1bb42f08a8493f3021c3fa89f9147a296c57a86ed03a242424fcc0870fea0dac02087e5211627e43cb86ed14f628e24fcd08b010e1fd4513939514f5275e1b580872d5a129c014801d1a2e0dac04396ad094e00a400e899f237a3814101499f86d621343ef84a70052267c93a464b894e192c2c789a7810e207c1f980291a3d192e32589a693730dac5858847161e129c014899e934f0dac5858847161e129c01486b9133f1f6413949418f2219a23ecc4a7005264443ec82768d730dac35c8aef0276363c412c0870c9b0c346d5464b8b1e192c3268941104a0fb475248259282209454480870fea2be452081d3211627d464c852b15a51fd623187f49283021c23189410f0638643304941805200749ca8201104b2e54561464d8c9600a400e864d104a080c0ff89990d7e2c1a412c029003a46f49ca81fa8c9b163c04384630f2e19343fac7830cd11e5e25380291c0a3a92326c64b15f2) (ReplayFast.packedGroup 6 0x54653d8a391456075c51341218242274a076c0ed159d053e231845f15764794518413b86aa20e2097c4610f2614da090c70913cd021e0978145024208bc0a7808705ea04ec298823282770dac043813b108627d40908087029e2a240978c9907dd04ee0978121029e04ec53b80ed13c232645504087829e08bc090879f025e051409d808706d6129c2528499005200743c083d902a216dc1838c9905fe24743e9834110d21ac4100827913c2177c285844c86831f8455542ff80861f842c7415187b204843cf846308c21ba41ec85a9024259ec3c0814f025e051409d808706d61294013881b0fa605040a8917f028a009c252814116b60bfc4fd80bd240905460ab8fa102a23db2183c3d9024204bc0a284a5093216dc64c89ea85ff051401384a5027a2d6c183834113bd08be0a7813b05fe08bc53b8aaf024204bc0a2808706d6118c23082f52d5a0fdc8d987851a150bfe090812f028a021c25284990f021f346758819068a5fc2117c121025e051404384a509320bfc64c85bd09fa08bc020910d0b2a2b3a27ec12f029e048417f8c9915120fbe0768ad285ff27d4097814502420bd4043822f008227c217ac4a50932118420585bc845f0dac09783bd029e051409d808725be0ff48c582ad087646c20a7d395024304ec1b5814f05ea2ab4557883f1562506c097814502760bd41b5814f155e2ab44258aa5107e2ac417f80871b1e01043f287e7024238bc50c4121951a0514252849908c2048481f904f045e0fda17ac08706d604ec0a78d8f025e051424c801d0d4a0bd4326809e85eb0dac0a782f5283613f40a7812f028a04ec1fb83ee89fb04bc0a2836b029e1a9417a82ff04b10fbe097814506d6053c35282f505fe329c1f7884d15320d0451143ef95360d0451242ff894a009c0a082ff02790bd693a884d108e2c3a12cc145094a12642308cd1045f262c2de414f825e0514043836b094a009c117825906421e3417a814119d613f44238b0907de33440a789f687df051424c801d013e0fbc18689fa89fb1e3409781450276126400e84fd013e0fbc90d89e089fb009c0978145094a021c17a81411db1096609d825914ee13f42988aa10aaa278408c8aa289fb0dac09d812f0b1e13f45588845154a16a4685458f80862aaa27ec7cd0f4224743c58d0a84b30dac2308847079a09641ecc087103e04bc0a28499003a0f64043881f025e0514252802729710fd60a28499003a0f669458cd084b304bc0a284a5093216dc12c8145094a009c119885b027a458c183834114ea03b4547434187460d02183ca1701da287212cc4a5093205142db846308c2009c40a82330f42216c8d98803027a010c71c8a2102422a5a119cad501da2a2a117c12f02760dac5568259046616a4568822f025e051404384a5004e0bd40a089f3029f1e3419081450932118c230837524360cf4401954f1c76053c6ff42f58f1a1f4c1ec881a846711846f78087103e04bc253802905ea1f4c11983ef04ed0bd65688087025e20643c6822e84b31fd457687a10f9a249c021891d0f161e34119cad1045f03b4543412f82760dac23184610b1e096417a82330c660fd4097822f0b5e1fd43d087cd060e2bb449380431006247411c824913f50c1e1b5813b0b1e096417a82330c660fd4097822f0b5e1fd43e687a110a22bac021891d04721b0455b422f805200746c792af1c460802097c3f50c6608cc0e582f50276021c1b584a708c60c1c33087530f12363c352812f150e2c2c93a836519364934c8889071f2221e4474822f1d7e429a117c20d08be0b846df822f234e01ac27e8486825f021c1b5863302760c1c23186610f12363c17a86a5109a04bc4dc430787ea18cc11982f504b2163c09d836b08c600a400e845f0402080c8f4874b109a192c6c78f9115f20c1c347843b2179192e428846308be47a42d783f30c962bac57283070d1e209486d474b87ea08cc014801d0406080431982f504b2163c1b5874b0b5e0fcc57689a7124d1d2e231845f046600741fa8029040247a43198aff15ee18c4543877d0406072c17a813b010e0dac6c786a516160c1c64d874b120e13f44b7844f0c9d0fd631983f48d73118cb4146338466021c014801d0f2a18cc4cf86b188c61e0c35886608c6718cc17a82590b1e021c1b586b90b5e2dfc3f046b98f2a08cc09d808706d6118c014801d0f2e1ae410047978c661e1a3cad63513ad18ce319836b0b1e1e5c119813b010e118c014801d2e4e1ae63c18e010cc118ce119858f0fb2275a119c23306ee08cc1fac2f504b2163c043836b0c660fd42d7878d23aa1fd2319c4a7005228221fac36b010e04ec6c782f50d4a129c014864d13f60f7e180827284670bd409d808706d60f7c11986331b1e1a9402083f516161bb43268a5c87eb08cc1ef863f0c66163c12c836b05ea1a942d587950276363c2318461109a211c5448b0f23662a6c1cf89cd0d720fd24e6d08103a6075c52089a714bd18ce11982f504b2163c1b585af0c66260e575892790a22c12319c36b05ea08cc2c782590b5e1fd43d085b307be118c23080431006249c4288a871306074c0eb863314ba269e18389fa930710dc840492795922bb42aa89eb02322b62412c43521791fd63fa8af1108e2bb23fac85110922c32319ca3710a228fa119c2f504b2163c043836b0466)))) (q (q (ReplayFast.packedGroup 6 0x118c230845f1d3e43d47949101217a1ccc28180bf0082447480982c523f222d491a92c721b61ff418d8a1b05d50c6e0438029003a0874c8282b3063607fa3cbc3130b862afc043845f0f2e1ce4399873f21ea3ca47d9804127ba42f23cbc08722021cec06c43138b862afc04384df139e034406c873b154a0c4c3cb87d8939f27543038abf010e20f44e78ab710de21d4431887b15862b045628a9f0ee21f04203836d0f5e268c901882b0fe60eec1de8a4d013228123f9c771010e20f41b687af134a25b422b8a810fe615949d2492b82ba0a3c04a45c3952e2afc043845f139e24ac39c87330a061cfc06190f52226010455b911d217a404c36980512ff60b1445795a30b8608ba495ca971906325c230845f0a9627545fe846108be152c55a8abf010e1cec49584e512862fdc29f90b493ab2afc0438619156e21bc43a886313a92fde55f80870e5a01044e7883d08ae2fdc437887510c621ec5618ac1158a2a7c3b885cb080e10cca7594a8992f2a5c230845f21fe5d4c8774c83952e162c64b90ff0bfa320a64bc58b0c26320e3138ab698ab129c2528029004e03547fd917528660af40bf942a955b0b845564c539a0a27e2603c6d319c21bc24eac87b010e20f4629485f957e217c04345e988c2117c2f49549180e275254bcabf010e2a5c42fc85f10c6270254bc5c1157e021c41e8a9710de21d443d8c53958a2b0c5608a9f122b1dc448a4c0793d606bc4f04bfdaeaa43d25fbc5ff156d2f96043873b22392ef625284990b762d6c8234afb95f62aaa5d6ca9b04f1291e5238a6c96b7021c230878b0a6e1fec48e436786ca0d9c5174b0f81061b0c2444b09905e153c1a9891c95f70b845364a7f8a0229fa48ac36d0f5e2454b144af1894a12642dd85308607007418483e701320c0caae45e988c2117c2f4854a825f129424c8cef0b7604ba577c3e731452b1e27f8ac6940f02042444591940e2b4c509859115dd281e5d69199140d2bb61a5909a9537126400e8a9a95c3118c22f89cd23d20d0a56cc46108be29ec5f2874b15da154caa48ae09593118c5ae430f81060c3c12f4a2d945a1a543488afe94ef1e2453b4a8d900e14d253fc6c1226529de2318a7e94eb2ab41718a3e94c7117c241848501061b1a524ccdd151a292453a4a2b88c65e2a500ca7714560b8453143b5803a0fcc04c955c87470ed44ff83a314e90ed61da839f14012b1e22f8ab381021212557cec715e92a26252849f105e17b24f4c77b1936540c3f843c193d22abc1e08a7693d327a454483b314bd27a61dd89e8954b0c34189873b0e6a1ae608e86b92d512a8e0b598aa95370f3c54d431b894e5a0439c831a930721ec4cf4885a40a50c21b5c983110a0daa54ec36722e52a2e5868afb151661545214a9b87a2027a54bc4a5093e23b42f64a6588c611845324a9180fe57ea1e0c329078227a217cc2f904e5279625289e495031dc41b694150f5d239e3b8836d11ce1eba4f2c78f334120963c48cea82332a7c55b8825158221441b58029003a008c01388810362664408c89e4904b209454f4a6790be021a50dcab7104a270656089e5156e117c2ac8ab32d2e387a412c1af14365fdc4f2452f8a5e20945488a668a5f021c41e877108c611844e0896d15022acc3c7852f12f6162c37387ee9523118422f96290b82152c2ef8ab50b9e286a543c4610f1e3152540c55517f929fe38094ae8d0f118c22f868694cb0c843c6876c94930ecc5244797843a00a400e80c1061a07fc3cb908e8233299408c498393062aaa53dc74b02332f9408c8559177929e63b9868f0f5d29ce1a68359089529c62308c5294cb1e2c5324a6f8f1633aa532c4610b6614da0e7c21d005200740fd846302a21e243348701150a073c52d4a51950e074c57b4a4796121c8457e4a3786ba0d446f34a2d95ee1a4c5794a2588c6117c353868294472b942ab8adc943b117c39687330905286613183891459285e8a490bc942b28fc3478a38941307dc4a049fd894e1264388942f0e2d0e5625384a50932118c230849f004e05041ca83cf13ae1db24dcc087107a118c22f8a85160a0da434691e913712506231894093f3118c230832122810e2e200838a93d3292c1db8a4693cf437483a951f1969275e3cf87a110fd273658289b995fa1a3c57a49a788c600a400e846104065b5cac7468784261abc343474b93d61d2c4f9486993d221a44f3499f90ee2194493c8ed120f27ac4f9855713d123b62528461093e117c2a5854f021a17c243cc06b091121a62a989ea90b71074ac9444f889e2aea412c72129590e263e38401074a0e2240dcb0b11da2be240ac1ed14b51fd658384a709321c5c52d811d0d72072c54283c106d11f86231876f0ef21dc43348af68fb3117c2438a308f2f117c2438ab903a229323cacfa10fda3eba3bec4a9290513f614784fc8e97156456345e78dc2179a384c6df1d811ba62308cfc8d630a74679437b86f66652352c315331d19861dd8cca8c9b1314b894307806a0c1a325c37b286118ce1be93f288130ebc20445e3895a325a2efc2f92efd16a628c85e28b2b106cbb8458f89be514a2b7d7b12fc5142e01a936e89fb00d4bdb444d806a5e521f7c49d28450f6601880ee868300dc9754307851e5ee217fc4cb0add0bd601990988467051c948422f88b25d620ebc14119a1) (q (ReplayFast.packedGroup 6 0x272c3f989148627046433682f103da072c17c8a7f0a02053c04384a700520c5443283670626430485b8341079e3e4a189c42907ee441417d8945129639d491a949906260ba21fbc429094e00a439082e911ee48d473a894b2932525c7d683cf85422a6c13b4367873a021c41e8a6107c22a2a189c2bd094e00a45d68fb685f7117ca4b84e5097a43e217cc087094a1264013881505f20bec187888707ce05042dd905322160534507430f861e046217dc11905f6021a17cc8150232021c17c82fb879e0c4a17cc81505f21b1c18281190106129c01482fb05ee09e217dc119010e221c1fb84ff0132036217cc119010e0f8418941ed873a0bc43368119094e00a40f6881505f2423c3638305010626e41b983d504ae084413c42f983da20541ce82f1029e19b417c86c703d626e217cc8150566046422f90f51f660be410e80830f863ca217cc2b3094a00a400e802704025c9c1ea814104b2283a0f6c2f10232021c014801d14fe07b439d830d03fe423a0f6c11914fe14041ce82f1029e129c014845f03da0be4843908920ee12f42729093128a19d490682552e6a09cc13c8779079e0f543278a0112e20d9ca0f42f9823229fc00e924a8463290c1708ab083db046453f82f1029e1294014801d004e0af40f681ff04025c9c159833507aa050411881190a02117c87c8fb72ace4412118c6d305f21304118949685f304642808043010e129c25284571d123eb4826891d0a161f7441790fe8463010c25384a5128a252c73a899325fe208c3ee8259123a02546ff41ed823214043cd8087107a117c8438e47211241dc25e909309ca19d433b89451296250c9069235132624b412a973505d2586497f87790f82101c327896b2406242c41680530a8211a20a7c66d0232129c24c84570052007422f827b029e073c178823105f207b42808a7f03fe09cc13b830105f6027c2978bbf02d60f5c0a890872112422c8179093097a5be2297c3a120ee0f06142908087430a2c6a642f984f6010488d86c705f204640418087094e00a413982f70627221c187c4ff14c50be608c8ea7008209ec04384a70052092412690bf04e609dc20e82f921ba112c4438433158e278217ccd05134d08c60a782f104f6073c3368087094e118c014801d08c208c418786c706263a8c75387fd21ba0be484883a104050be613d84a7005209f417c90be862709ec2538029062614bc1e0832304ed0f0613d84a700520be41e0452f862609ec2538029003a080c1248e6307434c14532431384f600a400e828505020e84101824d0f1a0c4c19d43a1810e118c2308e49210239343fe430f829e09ec0e782f1046204640438029003a010c53f804110b221c439d81ff061e0f0453a82e307422a9a1e0c08708c6118473190770ffa0a2c85843a1810e20f43b981d12c7a18c4aa2864e861f053c1788087107a28e451f8a43145e1dcc318836d080e1ebc4d589ad12de24a4327828b050210f2178c66d023227345168a7f142908c613d8119010e118c014846108be3a7c74d911b0ffa436c142828f051642f47d9908f2c5a032c24341cf810e129c24c86e71d921c6438a8a330e5a379c8b68e9e829f09ec08c8087094e12640a78231029e0c3c10e827b0232021c00e846114ee1fe40e78cb92fea196c66141cf810e20343fc811914ee09ec23096992852479c1a68e4d2c5e073a118ca1d0e2d053e187821d04f6113c17896a90462053c1898c5304f6021c25380290742275a189c27b094e00a4be1423184f6113c582414f84f60c3c10e82f12d52072c189844f029e082c043883d06de08c447589ad0f5e1dd43b88b07104a2b3cb1f8a71124d08c613d821d0d72113c118917d05b6346c5368aab082e49e2178c27b089e053c187820b010e20f42538463005228ac33489410ede2c14b1d89ab11d20bc41e0827305fa14bc13e8285212114bec3a828b217d0bc6043883d160a0bc4542431388c600743ac97f50cd10c3e13d8313061e113e08c8a7f0d661ae2187c313089e0c3c13d8119010e20f451e86bb0fea2c12227c11914ee34645644313861e09ec08c8087094e12641898717147a1aec74d8e9f1bcd0c6e043880d1cda39c46f3431382322874043430f84f60464043814f143a07c634684a7093232e438b969903e2021c4068a370d1a04648b68de51bce0c8c1a2830f1491053e346827b0232129c25284990d72020cacc4119957e021c42f814f10ee04620a7cabf08c6117c18d91e506261a34227814f0e022b220a7c31b157e0874189868d08c6117c8f2844f1582217c562814f010e20f456187c1138221ec2978a9e8b87021c3c881f1333d0c6e18d83130d1a117c5188ac1234e1a5455d95bd15710c6e55f808710ee299c08cc87502310c4e55f808706260c6c39d873f22010c6e3cb83130b862afc04384a709320c6c39687390082441479190b70fb208741119089139e0accaa796a907ae4b0a4e7cabf010e0c6c39c8313216e170c79187970e5a010488287d90446422486a8285053a293247cce890086129c11c891d0fa64b0a3ecc45f21de3c8c02584c70da6129c01488f921aa1f648448033050201b444e923505ce0af4cad48f988660a1417688f9137a23f479147d988be43bc025849908ae57bcc6890fd209a00c4046856b286a01b218dc7970626170c55f8043010e) (ReplayFast.packedGroup 6 0x1e24412891d06d61fec57740a38132021c230888706120f9c15d80a30cba14d2118c45f21ee04642fa84ff32f2440a0f8c0230082053c52d41218046117c87b8041004e05140a78119043a020c7958031009601c444b8e7531a63ed404c8a5a814b008c020814f0d1a0bc465c811d03de296a013c023029e04642528499004e1a3417880a503da0104564811d197204842de81ef158e2f0c88641ed85e2053c336811903da29fc3818fd283db0bc4346811903e232e4182808325d1029623096b2804f009c0118119010e1264231801d08c2117c0b38ea31d4e43dc0f68ac701022ef4795910d0062012c03788971cea52ec7da809f0a6216443fe90dd014a0a7484841ed8046059c7538ea3008219b40908531023211845de84ff0a6a1e3c5314167810e11843968167024214d425384990f161e3c3884167aac60462013c11908be281c011911b1d36021c74f8de70232129c24c81310a02009c388413188be120c08c40a5865a059c4ff40238232117c01180a50a023b42076c45f220243d4ab48fb2814b0464ab189f08147129424c85b515dd009e08c84ff13ca1d2a011c02705e20464043883d014620545828af50ee618c4011864f12ce2694b1e94250f5e28f4542836301060c140f58257328227c2011c02701462c1c40a802305e21b9c33684a50932072c05282db0576026407686c721b60c3c3f685bb221503b60518027102a008c37381cb014a0b6c15d8099141e2c1c0a7866d0232021c2528499043a020c187888715d616ec214859321ae3c9462c82ec814b009c0518b07102a008c17886e70cda046405280ed0d8e42c410e915b141e0ef45558c170106657422540a5902a021c85e830f189d028e08c850108be121409881190a02008c178845f014642c485a83cf05f625144a18e7522e224ac7c980bb1ff63154c6790348147046404081ed014a028a088c8ff258d029608c808108662782051c08702320204088814f004607b411886d308be1b9c28080a305e220f48698e6b21aa0bec052858f1296250c91a8993125a1ca4a80900501763e84a2691ff07ed08c608c8a7f004e021c390823110c6021c44085e9120d07b64c1808682230464040808714fe140401190df220a0bec4a59235258e260c088413182321404178845f01da0c344358486804f0bc40a787df004e0b6c09883cf014a2f92098c2f1004e03b474d814f0cda2c1452d830f06120dac5378a7a81db053c33680870e76296c18286c6804f008c07690df01da04c47548026826303b43ef80230dce053c08c8087107a117c882813114fe216443890c10222028c2c784e5085e10ac4a2894b241a48d437986f705ce1b544cb897312ee268c4e28a7910562c32098c66d14c60462076c7df00460bc4373814f0232021c076850114fe21c405283cf21aa07b40988433149507b608c85011d1229fc02186d3010e08e448e87fb21fa491447c8fac8263435415d809930e242240988263065a2802098c3a3154e178433540ed80460bc4373814f0cda021c41e8b0515ea296c318877301da1b1c51e8e9b061e58f44d5896f0c9e072c55796310f1a33ac1b540ed8ee6021c41e84a723b22a14a1289ab12de193c0e5915b141e04c452397dd14de03b2098c11901060bdc2ef8aab03562882013c1191d5613fc5ad8ad88047008c098802682a313fc0a0cbe115b1009e043880f029e12940138a5b07e60f74507814107e904c6043880f02321294231845708c2127c021850110de1ff474492591d223a5c75585f90aca27449d2402385e219b408c8087107a07b40e582f914fe0c4c0118be521820444098815105e2046453f81cb0dce053c1b68315134625cc48983411482289c50c8a288683265c57c8a6914a60e241318a92826319b417881ed03960be4011811914fe053c043883d094a009c57b8a3f16162974324899714a225d41f683d512da28440a08a990262415a088c2f102222ab451f4111810e20f40888151954e33fc5174111841a021c41e82e106da28e453c972b0cf1008e18981190cda0bc40f681cb05f229fc1ce814f010e20f401182bd0e42044452e8a4b14be4b4c4734111857a04441a082a105f6250c08c8a7f073a021c41e84a7094a126422b802904f20e441ea83db1eda2a2cb9288630b763eba088c2bd023229fc280839d010e20f425384a5093200a4150827907223eb41ea83db209a2a2c2f2815510c616ec87e4023823219b417881ed03960be42808313029e117c0a88ab313b2021c431811914fe1404021830d0046098c4ed4023894e00a41b383ed01320e1413c87a10046009c06a85e9016604421b3c9e113d606c44e94315810e20f440d87e10f5d05461898119010e220456389f702322b1c2fa83130cda0bc40f681cb05f229fc280839d029e129c24c8029003a0d9c18a840705420544702809e880f117c08c850121de19d474186e70e3e1b4c0e5814f0f36021c41e84571f5a02249db8037115222849239235121e1f843e082e92cb60fde043883d080d0c5608c8ac70bea0e740a78087107a0bec1a089451296250c9069235127a5cd4174831505420fdc203c91513e50fde22f8fab004e1704326862726763db21b3c3cf06820d9a1e7c1190a02021c880873b216d0d9e1ce82fb128a4834b9a8315061a0a847c943158f82021c41e8a5d1496))) (q (ReplayFast.packedGroup 6 0x9e2118c31d063e222210cc79306e60cf210ac21105de095a0fbc01d092d07d687181af03562c8a0f8c78f257d07b62b589b0839f20f431440f9ac1242c2079c0f9000603ca0d0d46932d5062ea2c926e82cf007410a82190055054600e8c95327a20da0a7cd872e9a34fa0a0c647309a2672098c4bd2a7904660a48118825f007425684d30c3e12ac94c925907dd04669ba98ce81fb1324ae8943322ea062c16540a39a5a516ca4a80fd014503b62088c84814b2284a4c40a3881e0b2a043c27907aa09ca014c5010e89009e1db89e8804709cc8d493a2803b021c011801d10ea046456389f0803b02940118119010e009c35b86bd0f6204bc051801d00522b7c57584610aa6262c567401d814a007422f83211cfa5c6c74a8e490a7e03b2051c12f00461e7c0438a8901462472097c0230f3e021c230845f0a962c2447640278046021c01388ed10c217a2013c023004e11842058868814b008c08c845f161d00a6011879f0232021c014801d08be1adc3d88201123a2a240529087211a14fc56f40a5810e008c3d881190d6e11840768535014903b653e8adb03a628d2052cec715c6154c56540a380460464014801d06420d143ac80430f761c6c35b8201155e3922013c119094e129424c80812b31008e08c84a70932117c01380a50046028c27f80ed0e221a8c24140ed8046009c07680868147008c05280a3004e021c44380ed8e5a4932011c0a50146009c08c80870046287444340238046046456389ec814b028c01380230636029455480ed06420c8c541839f152903b601180a501da2b940138087100a129424f8de719d61e9492c8b0315ba171474b40ed8046029457f8027010e1b9c08c84ff14e228cc5668de70f4a155456e40a5804e021c40586e702321e8c6f381511465028e0138087014621cc40580ed0f460292076c08701462174013880b10e621c407682fd148e05047558de681db021c0518027101a202c4398a73014b05046f340a3814612642538027010e219438880a501da118c22f86830046021c051886515f903b601386e700460464043883d08c6118434686590d4646cc57f8b0115062a543e383ab3009028e01386e7010e129c24c80a30d1a1cb438b871110fa02940f88166814b0dc425384990e2e0f844fe40a382620464043850109fe21f2013c119004e289401381190a02008c22f80a314aa0c3405290b5216e12f4a4784e51e2e250c49694d708d63fec00080bb289a3e4a052c023014a2c0401381190a02021c252849908be03b443d8ae5025e28342dd859321e243f4a478f250102267a097c08710f6028c52a811901321a944cf40ed80462bfc0528b010ee2009c0518a55061a046453f8a3b0a02021c41e8aa905c229ac1318a950e8a0e94200868d034258ea052c0270046028c52a830d023229fc0438a7710e221bc57280a5141a0ed46c989ec814b06c455440a3823229fc51d80410086021c253846300520074230827b089e07fc57981d10dda09cc7268b0106021ff4297402780460464013868715f9009e05180230232009c3518afc804f028c013846308be1b1c8af84428147118c22f8683029d009e08c846301da13fc05184810102009c4bd874a804f03b405180cd023202040648481010613fc231801d0686009c74f8e9b014a2b6448395092aba2d6ca5982f88147117c0518119029e1e8c09780ed09fe021c35181cf1cbe029456c8b5b10fa221c20d830315e1073e08c80ed010e13fc2308309110e0f3456c414f823203b427f802315fe118422f8a232a9227b2097c02301da046427f846308c2117c57e8687042e1a2c51e835b15f645842a7890681db046422f80ed0909048601a921681db384408c40a588c2262c56c402795c2446a011c11908be19b401180270242010487b80a5223603b4881814f14121b1c041830503d63cac85f909100964cdc4de89472c1903b60908023008203b40138119010e13fc443812f15b1053e0a781210046010452d412181da009c0a78119010e20f4253849908c6117c0f6812114ba297c0e787173176170c3b886b30f22289c243866704160dbcb1d806b0396474a090c1ed0232021c09085010e6a1cb488e8a17220207d414f908e83eb0074a4b89451cea4edc7d98099277d04860138499094e03b438881f7274e009c24c84a701da1c440fb812113f21efc3c881ed0642021c00e839d07c20fb4c55839504b203b40118087107a28445018a811425048624c84a70e220d348dc40ed804e0c843368087024207b44068de7069a3a7cb17872d0cb603b40e74121804e008c0a7866d0082029488d8a5b141203b68ec86c68147122408c4027804e05140a78119010e117c05181ed0242140439680ed090e026404089d88243028c0f680270046021c25384a50932118409087110e2e07c44438aef2d6616d20f8ca8702322b1c4ee8099010e20f40f88ad115a61ddca1289a512da07d4c518aef02ea0e741ed8aa1023e0e2c54741f5810e20f42c5945d0fee1fbc1db87bf0f822a844338ad483e30464563808708c2117c3bf89f503e251742a581f483e304645638099010e20f4c518aef02ea0e741ed89e1023e0e2c4ef4121804e028c043880d1016053c08c817d0132558c4ec40a3804e0514011866d010e01047518ea7014a446c09086c703e202647da82310146) (q (ReplayFast.packedGroup 6 0x33947f886690096038a35cc4df090a2de2359c2232b69129625290c3086e42c2352c4b50ceb15dc26d83668cd302ec78840e3a12a038c9714631abf24cda071d45f24dd029e33a86310cd2029c0718f8300a2632c3098f6d1f6e638cc8e95971f263ec44a289430b0648348b88593286645d47d0817f057a1a1e14a83912b6119d605380e31eb2029c07186751f6d1a0e3858f6c8ceb19a43098631097a029c07184df0cea03047c984e7128a2264c6d89431f421164b7c86d31eda0e442f28fb10c4e4ff49fb853f15ad17962c1819b30a2179233ac0a701c619d476e8d5f1ea519d605380e309be19acc408eef1abe3e3a335c4df01b119a605380e31f5d18c605380e31f6917960a180db325916b61c8901b04ee02ccca345238c2613ac4a688db128a12f4291414fa3f6436a071c5ad01c6053c2f286310cd219ac8fd8675097a19e614586778fda184ca318945250248349934675818e42c2335c5e500a2632c06390348cd3031c83b4631897a638cc6d863100a2638cc6590568bcb1794327c0bb018e3fea2f2c4bd31b617c42f24631a3f6437a2f8c0bb0bd347ec80245e58c2612f4273894525021c2c05d8fea8bbf25144a692811132236c2ce80f3076e06f22d6c0e30bbe424402884bd315241548fd85ac8bc347ec86e45df829e113e05d901481c7053c071844e8b8747ec86c40e3a21a038c253c0c72171038e253910f1d163a3c1408051011612f422c91f9058a1b4c6708187180e669c45788b512221bcc86b86430c9207540e692350f8a47ec00a968f01c6413a253c2db0142129a227c45f029d078600881e0829f113c0a78cdf1e223cac02898cb0c263c047969597128a47ec90685931e3916b686e8161065a154e309852b2466230c079414f889e62d42a9814e8b270a2cb9b45918fda49c22a9c4bd08b2137c77b8f2d31025be4294cf171e02636c22bd1fb1e39053e22798b509be3c5477e8457029e3c6a22bc613097a138c4a28947129a4a0444c894f11b6154a1e3c5f12d4217b20c3d1f9058a38da0a7d8811e99029e0a78529030e03040638f5931f60eb4b2196bb014e3ec44a18f6d02fe160c8b89175057a18ec9c480251ab9061e0a7852908ae061c8478d5f1e51061e39880bd2b663c4477b80511baa376425b82b105b612f4a3196bb014e25144a18f01030e237448d917122ea0af40ad80390dc247ec9cb938927561c5c78e863f037e0e1c3ef832d03be08dc1e34529829e113c0638fae889f3c946af908a829f113c0a784570c261b9c25e8fb71f063e4cc7184eb1eb225144a58947129a4a0444c9235129e236cc86852923164aac07994572c0e15842b498048a530584ad39603267e05fc15e96a71f61148e9408459029a15acb7e842b0b36148c29486d70db2580444989b32c0e1fc222bc4571abe3b8222bd5b31dbd053e22b814e8b1f0cb429580f28aa7056c29592ab01e6515c2b096070ad20cb4c02451d8176402222bc03b0c2612f4a318945250211bc28e8553216262acc89816b08ad154e4a2889902c2644c285454181763fea28ec4bd28c6250c8b889451236226401d851d315602ec0b5846331c63fac01c852b27a1147625e9463129a236c309849931c61184264c0bb2009126623090de88df11bc83b414f829e1264847414f8992053c6af8f168a170cb407944c9897a518c4a389bd029e4b94786414f897a053ca31446188665bba227cfaf089e1184941444f889e442a255c4b70dc24632253d0a920fa341c7fa44a58866647a24cd0bd22161264794449f82fe18ea24cd67d28be460a24bc38707224c6c7b6446fa126638c235c0bb1fe111a6802845104fa32aa231d0172d7645d482b82bd23f60a949df90df27560514219827d070e5c12230c94322e2443c85c91f908bf02ec8074457adfa40d20a7c947137a044c0a78457230611844a389bd128a4a0430984b723061b84152845f0e2e3c9c3ef98d6829f251c4de814f08c2460c22b44619e5a638c77b414f8e5a251c4de894b12c225149408613096e044c26f845723063cb4797843b0dc20a9422f8f270c56209c0a788530d6650ea22fc6e11bb6136c1b783670ac6160c2bf8f0123ce053469c4457928e26f49728f10889f12dc85c908b1e4a460c111889d137a48d44a386e1054a56d493790d72222110e406872d0e2d10be940814d0ad610ac36d859a88570234a2543938aee07da0f3c39304ed007600e81e680b3007402c440f803a3902205c01d1c85101e00e8eca87ef007450543f5803a374a1f0c01d0b590f5600e8d1282170074085410f803a043a1e7c01d19b50f3600e8d2681ff007407f43bd803a11ba1dac01d31110e8e00e93ec872b0074b6d438b803a4fe21c2c01d24790dce00e87ce86df0074a08436b803a48b21b3c01d0955079600e81e4805700740154363871e0b5c13a43438b0660a49344341933a191cbb5431d9df21b44378431b82f60b6218ac4e5128a4a0438543138eb64d4a187ccbf01322fea184c42323e60b62182d96304ed0b2e323822505950c0e2b285f90b36464c4a442fd8e5a4dda17dc01d007e2644ac981c319f202dc0588d2700561f6c28e959e85f3256445e80f285ef1b8469842ad855a2efa178c03f096e0ac4398935704924bb2177c7ed0de649fcbbb42cb8dee00141db82ec84b3196c67c42398dc2) (ReplayFast.packedGroup 6 0x1a4345802b01d61d8c967984506021214366425984b226744a2894b129a483491a88db0f8618fc25395ef05860da49638285057a0c72161c2c321b91f0e4a5923509be57bc01f8485053a070c9248203043a08fc67b87870eaa1a2c362804106d256342534369ab663c72178d75d08550b0e30c8460845f029c16182f106d23d647d78fb71f661f643099597128645c4a19817f22ea0af40458945045e158c02898cb0f9e093c7b68687007a1f643099597128a483494087c28fb3638c7c947cfab663b823e1cfa12f6a154a253d5b31e2d0da61b484a68a7347ec29c471f80a254fc79644a78e3e443c3e18d07094d1f0ead98f248e3f403c80b871f018e12f422c96f91fd63fecc6d85e88e3f184cacb8947137a4b9477b42f1814e0b0c1788fb51f66029c16182f12ce2164626f80d085e3164438f82f1223a3ca4063901331c642f2178c2f122423cac80a98e30ee7031c85f471f8b221c7c812914d1e82031c68390ca8e3f0bc48a790271e86341c06390cc85e3137cb3882f08b23012ca9f910b00d6137c88682f185e2035a161c0a70ee60b0c38f8591097a116408984df1f6e62046ff8fb11f265dbcb7c98db1dc23db47d087bf807a070c1988797adda016496c4369839614ac1b4445788ae3c023b9c71f0b22029c16187728eeb0af4b8747738c26136c25e84590226137c7db80492df2565c6ff8f931eda252cc6d819b0b06264c7d095b31dc200f4b5382bd25fe208c2f981c305360cc416a810f2c211c7e05382c31f5d1bb62b480268b23029c1618faf316a3ed47d98573ace23b82161c5730585154e3f68ddf0b210da630c84bd09c625149409873128e253c0ad942706d2154a36dd7312b1915ce0e584bd0c32138c4a289472502253cad9857302b614ac2a99873284e0da61b485608ae702ec7924539a182636c86f42c382260b0cad982590d790b0e88d8e9f05f5094e25b910c82470eb47c540a7802a3e0c053801504a6357c7db84bd0c32138c4a589930da65e8c4a688db128645c44a288dd113237e409198fb1eb25de4c5b98cf286645d4ae88fb11f263db40bf82bd0aee1a1c7d0985105160cb436d96ee824737e425e861909c6252c4c986d32f4648d44a2920d12861b9c2c5845909be01247c98281309e1bcc321864902463ec429f9779000e0154029989b05fe15b44bc850f2cb2563496382210586222a287c83d104e18b43a38db10a72368a091c4bd0c32138c4a284df00923e4c6fc894b13261b4cbd1894d11b648d42c5850f02463db4b84871e82470a04c2786490c86483436986f31236023411787c50ae65964ac684332e0e052c48481230789143e30c84df00923e4c14084bd09c6357c770894b129a236c91a843b2d1e0af4b53817f0375094e00a80a70a1e3ed41d6861900a23edcc5b8f8304a63f647cd85770dda07dc7f046ed875a3f642bb861900a262dc7cd926f128625348b888db319e50cc8ba8f7702fe0af434383271f4d094e376861900a262dc1d68f931f623b84398857704a61dcc93781f71f711dce4a1894d22e2236cc67943322ea3db40bf82bd05321a1c18b8fa108525bba3a5d52506d5143e00a80a70a1e3ed426f8fb70e963e4cc408f588e974a0c4a688db128624f430c8fb10c9a3db428e871f88c23e8228ec57d0a391c6e2be836a8bcf1b8415198008a3b05bc2f3450f9eb207561da8fb481c705fc9a34015814e038c0ea850f0a3a357c00a46dbafbe08dc66240158b16005404584590c3253ec9d289451286158c44c9171319e50cc0bf871b018e40d40b691fb027a1b6c858471b8e3e3c0414b816d027a0064abf451d8e36031cc928f108a1f075428e850e8c9f09ec5df83a08a3b357c28e864f0c32565c4a688db007602ec35cd6090cd31184802451d8dce162c22c84df1dee37546ec8485022a620430c86b913c62dd478b95970e8e21ec9d2862110de21d41408943107a2da47938b7d16f6613c21982ff0ada1dc44b4450fab6619a47f841d583aa424c6af831f1e5911a628e94fa863f00ec1d694fb222e25144a18577113245c4c67943320ae05fc0b6813d01b65f7cb0490de83ab424c6af8f2d039b02ec80b40158da60144045845905020b148fc8187334e483cad188af116a07543218649039a1e64906822f246a0054b9a87c92d1e0c7c28740e3814e11a4071912121221d2c06386ed1e551d2e68390be8e530a8411e46db81b65f7a071c0a708d21b6c0718729018e045426f8f29090a1cc45bc472980a21c7c01d8619316e0a94abf84eb0a3a40d238fcd071e2d1c6e683907681c701ac08a80e30ddb00ccaa040e380d6014426f80e3090a18641d68b750c42423236dc6db0dda031c79646eda12643047968619075a00ec88b98e50aee437c13e8433065a0564b7788d311a2226448d91712fbe0f14c67943301b60e1cb4290568db712f436d90930066506490c8181057a0ac482b9389003655fa36dc06b01421b6626f80d68a3b51a4c67446988d214746af86bd20291b5e21984eb250e5bba35ec0bb1e550bd644c82f48a3b4244234c4b50dc20a9435e84691016339438b87350c321b5c275894d11b63ca405d823d0a3a118480146d7abf24b92234c4df1abe186415286d7018e02ec11e84c908a212947fd827d08d202045a646d7822a3bdc24283b50c5a2dd235ec4b5211e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48d416585e88267118486e406981ea00540b684b512b603d40348465011e029c0289491063e424a034c05100d23c5cc3f90c080d3014471f80691e5903d63e78469018e03d202dc1c300b503d6178846f08d203d40478465045e12f4a31894322e2149c01f81c3017640549e0805b9322564c20e81330056016c16c4527897a014497b87c288df11a40478465045e0bc425e846f23f602ec80298db1ff51326099802a88df26744a1892d097a575429c4469811e1194237822f08d212f430984e3128624b42644469b16a11a2264d5d50e3d11be07a808f08ca11bc11786d91c1a1fccc5a8ddb05f511be25e82f1023e62d429443c181d2050a195c3a1078103d607a832b201e02ec195846f102a3c948c0910e88df0cac845446391b61182195c0f5097a118c195881528c6251c4de93c909910cae23180f51fe20304195446381ea2054231846f007602ec25e9463129648d400a8ffb044a08c4ada901515464012237c4630d1a005425e84df08ca121c12d861328c6252c4a39235137a4f243ed8f1702d6056c1128bb288c711ac195d8b51e210c3ec9894908463191c309899d128a04c6140815b0a4d03d60478465045e03d409887d9018e443ca098f2483bf00c4c06413180a2524409880c70e3d04c625e9463128645c44a2891b00a25244050871f224200ec8498463218103d60478465045e0144a48910f00a204c4339899d129622344a288dd1132516c4a1949103be0b6c07a80512922424a0efc0512922005425e8538825738fc8904015897a0c3c00a877b017a031c779804b01fb00c4c744015802a01a60188051097a63a200ac01500a20c3c41584650ef6031c785949108dd00560288069061e04ac0478465002a2674a4889451296250ca2d81312066226446e888d0ce603d63ce917100a2022c22c80390c8e08c407e832b044e077c34e80110aaa03d2034c30f0ef601a405e8fea80d31ac418788610f0e1194358806b061e20ac0189219057a01a44c8906e8f0f1194358830f011e218400a477b861e04ac81a46b18d62031c1878f008d6304ac187903b1dfe1dec05d8fe900a240f4a4886b120711dee095830f08ca023c00a877b01763fa23bdd03d2baa24c4afe430fab660c3a234c0bd1ded0c3e1878469099302f40638ef6861f11a409585411e2d0b0ea099016825756cc09541bf84565632095c82b02560b0c0df8825097a1a34af784e5129648d4232814708d20c3c26486e72b1a4b1c10e82bd0d7b0a7492492652e1a46a2187c6e705b6137c2438f1d050a1d1418741bf905604ac0df86bd01761fea35ec82b097a13944a19171025606fcc6786bd017657bc80246bd897a0b0c272894322e2633c4a2882b241a252c91a812b037e563410e80bb050a339c80b41bf88ca01a4794412bab6611940478015097a0b0c272894b246a251446e920d0dce20ac26f8313037e12f4272894b111a48d44a288dd118e48342c580df028e11a423582810c8e08948b383412b6a001434e82ed09261b543bd884d085a3b5409543138d1a0b6c12d8f11044a1e1a161c31310be1af441595ef00964b8c44d88d705851af641595ef00d61af242fc31308ca20ac047801510be2186a09905690bf01ac26f82db08ca023c00a822b0d1a096c243885f02e2051c5d9485f84560b6c035868d04b6217ca0990de90bf01ac16d84330feb317c93e8b3e8fe30b6c1ce843308a2317a36bc6190dad0c6e943846086270c4c18d905510561fc405d8c1d1fd51fc6af786bd82260b6c3f8446f80d23c1a18dc3131e021194047846f00290c4e41584690fea0c6c35e95ef02260c4a18dd015105657bc16d84df056e035c0e195930dc2264420e831b26a51fd6232808f002a217c465886101761fd2430c0bb076a3c9a42fc465011e005477b803b2c123fc48028039044a0cb4ada95e711ed0c6e3a9831a90a7148407a47f58d1a0b6c26f846504b6541c3fa42f78dc2270c17b482f99e21c62415c2f10f9f1194047822f10563c9406390b90f9e117a415d413221d10be78886471e550bc6178842f018e62d4780481b870e4eaa217c2f1018e02f4b5d98b51ded0bc6217881b05e240d240dc81518d6206c412c46f1e01206e21782f1933a251425e845905e11fee7f580511c7e415a178c8c705e110be40d8815133a25144a5920d11ba48d421787fb037d1f8632385278a56594a0dfd055205e0a0432382cb007208948b381dd207e0b9c36882bd037e656a217c815104a10bc237c0bb1fd6462482b442f904a11bc4ce8945118e116425e842b0da2054c9ae856b096e1b9c4a5888d2502089430996bb2dfa1f842cd85270a5a0ae43ef80bb0e3238a431f97750d3219bc217482598d61fec780481b897a0c5481a4815811e119411747fb897a0c523fbc1c305ed1fd6020848718e50966112960921ba0964ada47f39e56524c89047f189be035c189c2b705f61b840e183128fdf0a0413e90dc8fc311bc4a59235044a56d426447dd89be119412d84870fb71f743ed90811e2210cc1158c5f18e65d5c63647dda0ee4f2478b47dba7920894ada8f1c8fb342e43e7d189221d1f0e028949122411e1e2438f2b023a544a366c58106cd0da6ba2895a863b136cc484259a4be4a0a034c259017a00fc154957f049257bc26f81c325ae499432e86550f0e0cec1a58349068e) (q (ReplayFast.packedGroup 6 0x3422287d3d721fd119621d86151a9d0eee21d925c87270ca41e541d583aa3cec0ea8f19044a3c4a0ead905218e08a483d416791ae581a0a0c28f050e42c2068d0df1796415a029c1670d150056ab3801509be075405080d1072600542f481d500a2022c029845902821b4ca4b96f7294225144a1894d0ac60af4906917111b650ccc67817f0c323db4a8886870c7e3e8412a81c58dde0eecb77414187260504029801508ca07147da446580a60e4c2f481d500a20054a488fdf0bba54421c9c5e903aa014400a839283ab00547ac81d50282014c00a84df08b211943738fb71f62620436986072a1a3e4c4a18947129a5e044a788db1eda14fc2878fb908c2156cbcc8fa088cb075402980151f6a3ec4232976f0ae5119600a8fb709be62046ff814100a65dbc770803d00ae070cac9829f0dc200ac9cc88cb1eda0e640f9430f89665a220eac0151eb2075400a830f1f264a0c4a688db1296264c00a8fb70c32136c0a084bd08ca56cc2308ee11f4214447dc86210a463b64b34817f24ee1dd4b5345238aee066ca2a816f32e9144621d971d037a05fc9278ed883ab00547ac8141002a0752187c4df31023eda118c5792b3d08be15a980082831194117814100a20054a488fb6828311941178015097a05047af9463128a2264118414188ca08bc00a84df028218647eb9881273e13ac7cb8fd112962534c91899311b63b9c1878fd532320af4b53817f03364d1c7b9430f8dce148a0a0d8b5002a137c0a084df08ca08bc00a80d9061e119411784bd28c6251444c80151f3e24149ed9490861f12f4a3189451132483494086130226014c0e580150a225cbc187803d1c3a3ea418a81c306621e5c7bd4141b1020502291c68d090614c4c868d711ada1d2443a887b10c621bc41e8d731a7635dc6ba87a9086658a43e095168a23518c4a688db128e253c4a288992502184c0ad852b08c2185c0de80f32556515c2b489e8894f17e42cb43939c7e3e4a1a0c29f1322564c0e093c2844f0064a9c40ed8dbe1b32053c5190a9501565a4808316f1014e00a95671f06005405380532302559c7db4053814e015425e860b09c6250c4969567002a014caea8fb6814714ac2b0405381da028c0539567002a089c00a80a72ace015425e860b09c6251444c805304630c3c7b34053814e015425e860b09c6252c91a89451132014c3739567002a08c46fc8dfd1f6e3e4c29182252b6a3db47d083910bc908c6232834101da029c02a84bd0c16138c4a592350b16014c37395670d1a005426f8fdd1c16383c7cc86270ce2148c11295b504623dd486c91ab05931b84164434180aa12f430584e3128a2264c98977885930a8c80d42319afe020c643405580aa03b6ab380151dc10156029805501da559c00a85111fad03b611880512ef2559c05380151f6e5754498982b01d908c6ab380a7002a089e7c991891f6d03b67d883931f710156029805501470304051405581da029cab380151f6e4e7c02a40ed814e1864275894b246a559c00a8f551ebe0894ada8f67044a252c44697750c7e129a051d567002a3d6202acfaf076a3ec2029c0ed00a60054ab38fe3014e26744a28899061d014e07680a7133a191c4a5888d044e014c16d80550145014e0768053014e559c00a82311f3d050629c8eee80ab26744a1892d1296264c4a2920d097a19c4aea86d329220504be0987b32321c8c02a87e3082220b447982c880a7559c053801512a637c46f9805281db559c00a80ed06823bb4ab380151fc60054ab380c11eca14460289491014d0d060538341014e191c4ce894b111a089c051c0a7133a250c49682db2ace00547778e171c3603047b394d70ce6028a113c2270f5a1a721a0c99d129622344c98945241a250c32384bd0ce24e7c369949104aa5f04c8c88f10e46626c14587ab0f521f242089519105905064ce8943125a252c4c984bd0ce21b4ca4884670e46172cc4d40edaace029c00a81411f3a37c46f98f9f00a7191c4ce8943125a252c4468993097a19c4aea86d329225dd4c8c872300aa014c11380ec8283559c00a8fb5014e0894ab38015133a254c3238281068205044a2894b128e385c70d866f241a237491a888d05961bc4002869d09261b543bb87ab2cb214f429280e10a211c7e4a28e7524a91ac685f851d206917a600a8fb68aab15ec1b3453981823d9a053c4652ace029a294c74b27fd149e196816301e5129e2f38f5688d31fe443f433b8dc20bf218fd24f1ed90b0ec3b814281eb05a4c0d4069806a22aa00ac0f500d2005401f831e802b01a405e80f500d20cec232808f014e031c00a846905863bda234c57d096a031c23488b1286605fc09e846f80325002234c9bd12625754aa98f2c867703d40b68014863f0aa4abf801485e3070c14e803b049e07fc932865d067605ec1a382d92f0a4b3c936406980d20bc42a082f1094d0c4e00497de85e303d400a816d062600ec9df80f5002a05b4189803b1ba209ec05d8069096a256c047846505e2029a189c0f5002a05b425a895b01ea00540b6857d096a023c26f84650626029c346825b063e1d2440585bb288617d4275894b128e48d44de87dd154600b495d8f2d273e3c9a18fc4df08ca1a342438c73044a64147884313811e137c23280a70d1a0c4c12d848724710bc680a899d128a252c7f8920d11ba) (ReplayFast.packedGroup 6 0x54e0ab8fd702a63dea04dc1f921fe026c41e813f0c5618744b3462b827e026c0fc883d0c56187425b883d12da0ae485d843b1a9e1b8438b83eb07a653f4c55413f83f243fc0fc813f1251147e7d890bb1ce6423209fce590f39026e0fc883d013612cc28f82b112c6254c86c843702b2249c2be816d291a48c44108539213e02f4722832d027e2f52493d0d902b2031c79c914320ca249c0d9818112d1249e4689171124e25a605e902092c7026c0fc8e5921b210dc0ac861d251249ba28fc1f90a3e43fa493c4cf280d147e0fc809b124e20f428f8929a1b23ec40ae80350315249e0fc892721b210dc30e8fb102ba062c937802f129a3c9c46d80c110ee5b7a493ce59013707e441e809b0c56249c87f8929246e44240ad84e7181a25340b588db31d64362494c2b1096e48dc884905102b602342b58ae91b762514937492783f243fc3cec1f9222e13047d894bf221119be152860582da15f4ccd923101ae208405a83cc8ae75d8ca0e43178ae206148f788d083f320f431681f9107a182418b9105104e15cc86a8437124d15ce88284cb12c6413428fc62d30750c5e0fc831721aa20f431590fd0a3e058430280c71e4615cc05e900c8ae70634b2f93d30ae5181687e81611f5a606c4af8f3711b6618c3ce908926c2403218bc83d0c5607e418b851f8c1220f485b91050876209c4934317907a18ac30481f9055e0c5c4139104862f20f44938db10852476c8db8e77230a0c5a0fcc83d125219bc28f82db0c0a20f40fc89678c5a25c44b641f98cde147c25b82db0c0a20f43158ae715d225b415c84bf0c0a443c2b2948702b607e23b1d96910661f5c1b3451f8cde0b6c28f80d5002a12cc3b18969002a12fc3028e732a1a252c2e88961210e5cec3ef89128ec7617c7db451f907a18aca868763128a209c73a851f1f6d254e31689709253209c31687638c0a20f4494466f8ec6254c302883d12de209c4b38f930cde18b44b5466f9ff606344b98451094a25b46178ca70cdd25ce0b882b93336035a4b3c95312de259cc4080bd12d312fc30289691f55259e30289530ec625bc41384b3107a25cc158896692e7209c302883d1eb2063472c8fa1086e249c337974d194e30ba337cc410cde35924b8c4b318c925be7db90c1018e3cb401880bd301a405a3b1c953107a18ac4b5876292db11442528d4e92d7181441e896b1f26430425b88271b62249c63382b9094925ae302883d30ca209c49447638c0a044c41e896b104e36c43d0883926d620cc8db84270ea61d8461e88772f5a00943b1496b897e181480b8fb7221e43040c680c71e5a65f4987496989ce174626c8063104e12fc30289430ba2567449e82bd0cda48a4a7384788e371c6c82b496798ce614a4a9c4bf0c0a53722e8c4d900c6181426588271296250cace8993127a19b49838479092617424a4c015216925062988da09253249c6d8842923b62e4473b49279b625d346a746cd806e1b3248ed3bb0a4d14a614c85289237586ca67491596ae2d4a330c661122a21444248dc4922b19846b288451ac1211e6a08d97108e366a2bdc4b3095215ec2bc959f0e21244e370829f0e2d216e42d9966922335044278d98921f5b44bc8432b85b60caa051c60f01451fde14f87f68d7b264435e412f8aee04ba17dc9b705f521364268a8091cf213447348ed8292620a3b1c76311d924362598ce483e31e940f8430589520c12483c8471229079e37281e684a712d412945478afe151a482c65319a923e625992e691e7022c72d48f18086595a11bc2e1046d1d36141874c880b0d9420248ed8eb6309a277c76309dd103e935840e91d7128ccbd454781ce151a126d39522fe09340fe48e98eaa1d8440e4825810a209445548c3908a350a455cd831a7e211c042486199a221821d8cd6317da0ec4695483f9b0e361441f8d82912717fc85d4889ac4616d204dc09b0c3a182489e4881831a606243bc877202206048284877831a06147f5481b9b5a206c6d74871b0ce444a435c57f18fd21a61e995928137452c04d4867933246f48944861981a30644288bec90bf266490081fc90af181c864482dab1605d2415cdb11b5e210c6a74825908a573a40dc83f1b6120567e290d48ff72bb4af147f997da2f8c1cf8bdc8fe732ac65083b719811f765f68bb905c22f421d2c85717a62f7c1d28bd48fb7109c0a847d9b30e662c60f8c1a8f9f36dcc568db3108635423e4c7a52d9d11a6234937910fd1f1e1d58d231a6d0eae3e383b7075634a23e3cd0d074a3442347cd610d1e356a330cdb11b5a211c6a743a78f8e32943308d15074e34ba3e3c4291a1e32923e1c7c3068e10548dc83fc8f870fec1fc837123711eb6409876c8d33089434c47a9a3f6412a253c4a72a151e760c6815d0ae5174629d85d08f2f234c46888c722e253823c3c4a508a21dee3168c2c8eef253446d8943031a181c8aa81b9207e10cc81a474b80124f2a366c27f1d6519ce26196432916250c0008da88cdf39149f1465fa5b6521a30bc60f18a117a61a4844a8bcb00ec55145dd857a206a2e5c34b0a99129e4a29281094d079e15181e68b2f0ca49ef45738c125b7229ec65f0ed914e6259833f0f2620442de4525887608ca17bc4b3054a4efc00d82f6871b043c2a8422184420b8448683c50796245c3e3838c8a47006c9df451181be))) (q (ReplayFast.packedGroup 6 0xa0407e8069037e40347418e870b163eb404493b7115222849118993031e06241ce899908fe4414a6684cb0da60954a72866d0c92190c39188292cb2116cbc9418fa1123eb407e8069276e228445492231d063a1c2c590ef03120e74882845901120a04bad82ff04aa53942b698608313422415d8fad21aa057421993b71152247c91a922305023a0c74396030e9a32c41048371185244140c78189030a09540e9822086e34354b728371194506fe03480fd127e00f449c81bf110124e60c684cd1d063a1c7d6896d050e24e2440c4b5014222044ad496da4563eb249fc18d099a4224140896d00764414162959b086624fa4b6c2811d063a1c7d693b71273531c4509235132645c410591048487181c22f410b8c5a25b2033c47f00ba00ec2be816d2afe099c015805923be03a445180672f9a128c3d1867d04865ba413c8e450215090e1cc839726d61db412187b1100e3564873887e9253180c3cbc4cd0ae2052c3cb48f3849e35623cbc7972e0d220604c8880898b131449c406981fa01a488691030bf223cc313892891e7440c4799015220644349418945017639d4af448f3a21a17e422f9120892b619c886445f834213aa09bc001230d01a607e8069026e1254a86894322e22514463801521e2362c22f803f038623cc80780630056443c06d86d313060a1486b91fb209e0614b6393e7143e05140598368930754344a1910f0da60a744a5923514b2613cbc0863f209e49248fd821d2b1a435a22fd50d1286252c91a908b0502117c79282232b1a435c8fd82a1209e296452b857129d6443a22fc45f2a1a250c8b888f3b2d6443a24ac13700d203f424a88f32a1625144638943007e12fc0e180d7134e018c01580db31b6260c86f91fb2e82415a4d3c015097e43e4c6d86d321a647ec82581852de923ce05d8015097e23cc80587a9b1b65aec3d490d291e7542c4a288c7097e26d406d88f331b640148fd887726963faa479d50b1286159425f88f2892b03f409b8069092a542c4a189a7130715942fc8982934f3cb44cfd92721252676c939086892b02eca858945241a250c2b285f9097e23cc0e68ff12e720a0424a48f391e6636cb5d896fa1be47ec82b450fa12644740eed91d0502077224ac99d0542401209bc06901fa43f4287896f007e0a740e19105092a116452c90ef050a018c86a802b23f641340c28a1f016604da24ac6d30996267c1428494933f1b4c2659241092b43548fd8495209925be03480fd133e4222287c96f1e4643f480680450a1d25be03480fd12de02ec806496fa1fa17f4050818d12de43548fd81a30c4e30f24cfd0fd0bfa0a044cf90d50c4e0a84667499fa5f2257491197392209106e443841b10f9265e00a8faa80d3265c07e80691f5e17e47db86d30c4e2ba457394da933b296452b93a480d301a44cb4999a1123eb48809857220917362e688f2932f03f47d6986721f9262e8ef88a285970a1416545cda0be1734a1649838c4e2b9c57494ea92ff0894323992083bb0894323800b00020772034c06901f925eeaa5968724511c7e25f871f09cd01a625f806892ef118401a937b11a525d6115938731a525ce323952a92df0634b704881aafe22040d18c2892d7477c015482d905a05f24b3c6030ab525460ac9550927f582486a48f5844623f2439c6c51afa1b3a35ec02f2aed170e0ac92a287873914a1841bf84f60a1411e90d481fb42ec88a88f501fa0f0c88990ff01fa3c9c11585c30d7a4424af790d9037e48d44a59497222d1af6115954d244d170e08e825b12c632421e1c8f521fe03f44a880bb078618642e189752bde436421984eb24c2252c10e9235258e0af435e45c38c4e170c49f90d88b870e7480891090b865aec82843c3823a18644b18da70c4e18b44ba8cd70132305415090d90866355c57688731b720f0c5cc93251a49258e323908c92a303f4889493f850a25aa49dc26b04c662841b3492785c606f247ad0ff2bd63ec209bc13724d914de143822522d1147e0228e3f222d104e9a199650a6d0cde4a58927128503f685d841321fe259c4b1851f066e40a426188f51e8e011407e8f4691eb40a48a882c508fe00ec30c88f5215657bc12790d91ab210cc67d89511a8123d68149151058a582486c867bac065d3c2304337a1fe147c4b1896708260cdc06b41e183c25f7a19bc97508fe25bc19b8973058a19ecaf7824f21b24b1c47b88f5241a24fc12a93032f1119ee2618e55127613944a5867b128525ce856829d197d0cde4ba896f08fe00ec8168ff712e657bc12786190c7e43646ac8d810d9e10cc3d883371a8125be88b861912dd25d613d8285047a43624b9d8952055147e28f90fe92e30b14bc4496f8502565c4a2894b1286483491a899320223a4ca80973492d70a7466745e1ac0617824b4d0d92d7647ec82e4967882643fc4b1911512ce57bc86c8433002a43cc30c92831296253491a88db2651259e05d8f27324e42324b1c41321fe44548849117246e636c88486130c4e2ba4bbd89538b864142494c1151725104e87f841301a9249e49d867ba46a264ca80451f802a43ca209c0d9002a43cc26c88a3246e005487991df0c3226d428f420b850e1b4c16284cf12fe31e48c3905f23f250b4b0c8727041619ec026841326cd0c4e18981da8f3b57241de462bac164a4a0fcc03527a1) (q (ReplayFast.packedGroup 6 0xa5c3098dd51bb23c0422b8161032e3c9c2b299770c224a0479782670b363cac3ef84b70dc24fea0cbc297002a3c843098ddb0982160c26b83cd1e56565c33b894505164a049068f110aa600fc0e1863f2bbe065c924445b8da615ac2609597274a25144a1845d08b64a0498f859b235e1fac3f1874e92db160c1e6495b856260f491746798cf240120cbc23b032e039407f935a905f20bc796493f8aca64d249cc52b16e120be21180bd105d246e370966286670ccc3b6482fab5e405a2d6c29927550b2615e82c888871b4c92244238b16462ca3d889f1dc10e6615186e1088509de25b82a30dc220bc255424b8b0616b20e4d26b05461b84164839104ee00940e381c905b25a341ac8347084618ecbd6849b1026610438c4111ae720b14088898883e7070cac9803d073201640f9824b271d016e9e0803d00b605da47dc4d706dd112625f844891030a0c14390dc90530cb40b180ee8fdf17fc88b4785844a511a3bbd51d29e90b2e165908a8e970054878471f82424952375c2870242024a36ac91b27610486454812111411ace435840a8d330a0c7b545d5a32e4eda2e1c28329f11386162931485df0bbc93f8493253e13822b9c0151ff9143e2be924f02fe0e4405582bd18f5138e9bc871089bb005487c44cdaf625fe20aac15523ee000c3a54463807a23ca22fc037138d1126261981285cb465c172442788364f121b8d4410129019e07c8067217d062694795fe81fb170c85840f981fa019c0c48427218642dc2ff84bf06e242e407c806309b202ec2718943129a24f446d820b206a06142e9974b254a06ec29d8823029610a4aa584792162122c355880f10fd082e105817f2cd205648fd90b0841712d426c857d06ce48a413696e881f3109c03390b901fa062485b85ff041600ec7fd818d2a1a253446d966902b203e2213c18900ce03f485b84bf28c625144a6928111b64be4c4690b1078b47ec81a4371929242da133c4cd0bfa159497c826712aa1b4cc9a4267831a159497c816112aa257c8b8893d326a236c9e795d10156175436a81b9009e52b4208932084173c5c25f8ffb31e6138a0c4c0671f260624c2f80fc8313019c85b40698f4611da033c0fd00ce440c0c4806923f6232c82a406981fa01a4033910321ba181c105857320a9082e881818902da162c129895b04164244c938f2a841705b42c5825312b642443f790dd086612fc05d9015031a1124acd4189a206181c25f8fb5334662e2033c06901fa019c0c4820b04ce0dc48fd88cb20b10dc68fd83708763649c8174371aa1a250c40795ef054204545cf8b5513de1bac14096c7205d099e033820b01fa01a40c480d704ce181ca86894d11b60f144a59235128a231c00a8427028a0ec40318371007e070c01580db27ce580481f4371802a0dc2213c6072a1a253446d83c5096a256cab78223148a107eb88902e878b3c74b888f0084cf082c0c4806700d203f413380d687631184869426784ce05b400a84b512b6181ca86894b129a48d446d837186e255bc1108a4486e3421c35990d284cf005478e8f210c0e54344a5894d246a236c110d2c7057a48a40bf928c841703f403480670312082c8fd904d2bde422414081710542051c5e3420ba1aa10cc10582332099082e0b690d508660a1479184b512b6422411182ed21aa10cc47d88d70c065bba0dfd90518e5062603380d8824348d44c991710415019e09080bb00ce01a409095ef096a062407e81bf10ee5434a1f894d11b6181c3bb9285200906fe03481212e02019a090c067031203f425f81210bfe139c4a288c7037e0884133941d1ed9099e25f84e7128a39d41438ed90129088600a820902261efa104d6d11d0106fe38f8f5908be3eda090c18901fa06fc09041ff8292057481f41bf80ae2f2425f85ff09ce25144a5894d1cea48d446d8015037e136490e8fa1258e05646ca41219792062407e84bf0bfe139c4a688db02423d647d0818d2519048625f812080cf019c05d8067031201a407e8057097e00540ff86072a1a25144a589431cea223449e82091f063eac7b684d90ba614ec23c88a30cda3eccc878698841339cca69902e83ff07fc00a818f097e4cecc2886071cd23eac26c8fb7309e262cc8741ff897e07fcc2885ff09ce55544a684631f4107fe25f85ff09ce251473a81ff02b23e820ffc92b1ce642020dfcfab1256434a033c0d5007601a4b04818901aa03f41958067034621dc6148099175606fc802814b1fd506fe25f85ff09ce250c4a6917111b650b482b970721bd019e0c480d500d203f4033901904864492033c03b2afe15f40b6826700b2044c03392cd03520d64213841f084651c413c80e9252e201cc0a878510fd019e01d957f0afa05b408984b5097e5ba4410826b01d20d9c26e81bf0bea139c03389451296250c90688dd246a264c0ff8ff1200a0b2c80941ffa2e212fc2e6850e837f05b42be84b526922a342dd418f85020a1c7c14189837e403405d818901fa01a40df900d1f5a063c88284cb0da607fc826814929a622848b798592d8907fe143816f02ae0a6c5e3418f9f5a0a1c01e805721aa10cc0ae8095115222849119235123e45bc88294e504aa4b1c3a687df0c7e0af410e81c3210a00ac0ff832901b60f141c3880909465e3405c904d025a066490a83b0831306fc80680bb2112) (ReplayFast.packedGroup 6 0xc16d848f11f6598c13b845526a5027e04f84d9079a12dc152956f2da2000c16d82232116423484998d50bf220bc4a6909511b60e640f18a450b0a107a04fc4b7054a1b8426f800305b623ecb31827726a6006c0bb809e8cd70b6c06c45d1ab5e443a24bc4972b2503de06d80f68aff000c16d866a84ef5b4415c84b709ae03b413b83cd1bba15fc8f385bda6d2123a2c8c2a30bce103c6ee93688a8f1b84c94441dab2626441b5841d271914e6b8581b289d31364b6884b30dc20a9427442a98dc20a7c154939889d34e6438c95c511f112ae2b198be888f10ccb9f42778dc20a8c26c96d1096e09dc1e684ab0e32571412e87d10a321eb21d0c5e706d6341411843338f321e6c395430b900e101a168c3a931c1082e4c58ef0834f135c2bb85452ae6151cab081a70bdd06e623c86a708e5065e25f90ba81f31b841b340d18966262a001c0d11e2e03440cb90b9066606e407c803f2bde42c4731800305f642fa001c015216a43042609497000625144a688c711b60b44105830b206a5d4485d42d1a92e253446d861921860b44274827b1ba10c2ea4b894d11b6252c4c98619002a42d426c84c1041640d40a581b502fe48a43ba927681f303444a480d10666065c85c81b901f242fc19984d901a2065c85c81b9061642ec46590350afa0f32185c0d1032e5a4485c42d1828a05c425281bc81f3430426f86e70982525c4a1894d127a236c16890bb1126174407c874504ba14ec10585d320690b46a4b8947137a251490690770982000c47e890911320b440198447074247ec18583d8888f15dc44c920d096a5cd43ef88530b790cce06890c1324a3fea169c1c31a0a0a6c19996108553070c14f959306d6103c1828397271906e606890c10982574c7c941a988a212945b740d1888e02f406881a91e523bdc22381971e4a3cb41548f2703723cac15882d3007e55fc1efc8cb1e010b4e7888f291e5a06e479582b10dc2232c78084570afa05b48fd957f065a056429c801b07be2f720dcc607096a1b4cacb991d128a250c006920d2d8e3c0422b816d05a6523478841a98d1a03440cb8f25088e12d426f8f2d055206e47958731013606a479741b99dee3c9c0c68607098612d46ea8dd90da6565cc8e8945128625340058001001a013446e917111b65b1c0558f0108ae05b4a468f1102b20a2c19681b9046e0762154c0d11dee065c79284471e5a005479082a92d223caa154c619096a565c4a688db0b223c4401f82a9291a55fc0a2992b1e01164630c9597129a236c14b811504823c0422b816d0b2111be00a8f20888f0344237413982725a44223446f9e5a16fc77041c58da61864acb984f128a253490688db038909060c09346832306442b885ff0986022ca8693a52b96250a068c0d1017a03440cb846f0482005480542418e96005412090f70062005490c940b057a412c0b6895a88df03440cb824104a6260423790150562045430c889f007e55fc4c4489f85623fc444f90130e6226242be816d2afe48c400b88213006266440b983b061e5a549f8976093333fc4802853912a126267f588cb2d224042237c031098650640c0817f131205b4237882093134154b4888769303094c807910d056253dc15e86e119d2006c04f81452806502c8849663209d24760c093d5280d09064c084b53166405c2608031292e000c30c8945128e25349068899137a236c47e891d1fe25234af78145200a03bc12081bc923b5f7c484900507b20ab40a3801926763faa092d899024916461458159162914a6145984e85a70a2c8b34241876e0eccb9a418b82924c4a068c19709be59e42c8891d1312062c06880150481034616984df09b2122c06895c930964482223c4d900c65f94c2596bd30121154c1f81a482731364bf296bf02720daa169c4d909be122cae4984b09be130427289451cea4c4c024814902ba41545e590dc8317247400a818b048316fc87c418b923a26240c5801504121364068819d2241034601786192fca090491b9117242e4df414780d0848318640bf819b2fd2415a0c5c91d1312062c00a820909b206763988528831724744c4818b005e5f940bf8999222a5abc82a8bcb21ba0574a30931283170054104802f05a65f940cf819d033609044d38295088e266482a91230292062a4d3c4c1133236f497e499989be01224c4c5bf221d247626f8faf1f6e62040248fab1f6a12cc48e89891f62181c27585d11f72262e40587350c21262625984d909be15dc247836731ea18e491484df0c32122cca093b8923b137c7db80491f6a620448e8faa93074b5cb4191289303403cc92910e923b1cc4b4882990dc204fc4868fb88e77247493144418e761884220856e913f57e4c2e42d1828a0f62083d24f26760b4408340698f4a01a20d4c80b0c21041e08381a8832f065ccaa8f168b1b05342c6482f8ba249ba001c003001263a22b0c56109d51d3e3aa91c28e3b477c2a6858502790c0eb5d903c84cf05841818266875345c41d44695a4ce1c2a1d4c18d075224fa308c6e130390ea638e9514874b0ea437f83a48b1b5bd40c1845a8ac326043774553b1aa251c4a789bd128a48344a1860b113e14ac97188fd0ac2626c34a858d2f8110ae215892e86071f94181445dadfa108e9fa93d085f3056c17c9872832f108c26f9679105e655405e8ef72d76)))) (q (q (ReplayFast.packedGroup 6 0x3d64acb894b129a264c46d9789057a0a542e8d5bb04823db22b0c0030182316c2e6899700ba135c3e486d3022618647ac990f2b2e613c4a1894d04f615848b888db0fbe09047b6816f09ca4cec1c880e9302a4a5c3c983fa8b9b000c06385cd1f6d11063ef84408b9b07142e6455b8ab623ca0e2c0031f420714a8845cd9f6e1734001805d09ae1f2408986191f063e842949597051611fc45189452b7e1524906867f2e6a5f643ef84411f7114a630c8f83321e14a47d045cd8006031c4cb458da1f2014480b457f9fe20cb4802455b848e00f4a8882932f9e44a2211c52b08461c2a2a9c15f08664074ae6451f83025e72287c52b0ab513a6219827d09d10c6e18d84e689d3089430c926080cf137c033410b8c9e41e4142908280cf019c41e861d021513960b7850e88df3e542728fa288b7056c4a191710a5611bc2ef800108b51396162960288df056c4a19171128a2264295992d0bbe002422dd1872161115e44c91713265111ec61868685af4aac2ae81bd0b3a15a442641b9838644a407fc0ff2649027e22a93b326d1001e0cf82d72451000e003846f000e027c0018f2d0982139479381b9088e3bda0dcc4df00060b6c06c845b000e1394793860700c6136426f809f0dce000c16d8f2d105e019c3a281b90a761304a868943127a174c780857d128a48344a59235096a115c0b68285258e5cd415e87df2d6e48a2272c61900060b6c26f80d9000e000c04f845b09ca0a041428f112bde3c72272c0071e5a027cacb894d11b62514906800309be5cd43ef82db09ca118478e44e5896a1b9c0b882a128861d1c08a8b5488b7001c792860b000e3c940018007013e116c770828724261304796445b800e3cb400180071bb2027c260959731b625144a188c708ae060e0a68182888f54341efc94b1286264c12ed1710b99086ebec8336838b18fc0e2418389821b4c046935d08b6060c98e4007800e15fa102c031253a23f20f1c2850f59001e2c6821b040a078c03184df000e122c1d8954a83c7137c04f86e7000e000c16d87450916078a110c82f00cd081600182050442525c4a191712656403c0018007013e525c4a191712656154c80942218ba2405a102c4df013e1b9c003800305b61d14245954b299a19b40f1803f2e061e64beb82bd2452176c30c8d8083c70b6c12d81be800f15fc003825d0442078c10283df008a64721efd5ef0006027c80b90052a1a0a144a39895137a18fca979248840b088412e81e30ba2027c80790172a1a15944a1989b30fd078e001851f2021001e12e8221000611240f1803304460f7cadb8003044600cc04f82811c52389480b85ff2a1a625493097190c6225144a186430c92100c160800b000e0034023989b11ba076417f856d04090f7e001901119c6445a1d8c03f053a070c38c425d802a111c12e90f90bf20f7a12ec2210cba088491b800309ca251c4de88f5044248dc001809f09ca251c4a78943127a1cac22384b505b61b9c26f908d0bfe20bc033909504ba14ec4b385d30a420ec49a4886f2de1111e00a844721f213a48784447888e088432ec063007e070c4b586d8844315fc00182db09be035c32e86a700c6088401f829d03861b6438cc71900550886353865d04421caa360c6c116790886260800309ca251c4a689bd11b60884b8481710542045447e82230c32000c817956f028e249c58a4221898213944a688db129648d43ba86190006027c11090808cbb197410d45d1808a000c71f85d083c7078c00147adb1b6058493f465d8d4e044cb688003013e111c3cc99550c3255bc10e97c70db249242a2863f0cba613c3b682851a0a435a3ccd955221d111e001872b324e111a3bad9270005111e260809f0da6000c8458e471c96182cc6d908123f6111c1d8472b933e000a353c57f0b1b000c00a858d21f226742fcd5ef0006005404f82db1a7a55bcba398948b1b0054caa90f089d3130404f86d30006005473f8e7b0c26636c86991fb2096111e046858c883f443ca859116813f005404f8f21013e005487b8015013e43e420f8015013e43e42608015013e3eac27289451cea57d220fc41f013e000c00a9497128645c4995900b013e005474082fa883f027c1efc003002a267213bc58306cd027e26f809f00060b6c06b409f813e3cac274809f1c1a107c13b8f2709b20f342be83de883f027c70684e92da20bec13b8f271e5a12dc152882f1e5e3c447938f250bf2000c16d84df0c4e111c12d8f29044a107a223c0030e5a0e64667827d1e3909de13b96911e4909deb68827705f63c4213bc00309be3cb42609463129a236c4a592350c260b6c13b8f1d04fa111a274c09f1c1a3cac26f84d92da2000c16d8ee109d251ec79282a92b2a0daa274c0031e5a13047708f111ce6182c79296910bfe3c9a095d71709d5027e001809f09d24054022812a89d3027c8909497000613a404f911b04565532274c57f09d200fc03181c300560a7436c86a70e3355fcbc746d980c61364aa584790d5e1a8c92446a7813e655488645bd89b224ea274c09f0006649c848409f813e086e00182db0db1078e7f8821b2125027e2bf82a509be000c70682db2da213646ee83cd013e13a4a9285bc813f15fc70696d105f6027c0f1923700065b4417d99052a9a139220fc4df0916189c30c8c6c83c712dc15286e109be) (q (ReplayFast.packedGroup 6 0x253446d85ff08c10646846911312c60a04c4a9116830704c40c184df05b600547d580551f621d141108fb6830704c402a8fb11eb2090c7db413180aa04c40c183b110ae42ec0cb90b909ce251494092f9078a42c20c1c4df0762224c0c195ef00cf1d140334183832e139c4a288dd113242f4001803b20ee191c327960903c242c2098c00300aa3e4c7d880c11eb254344a1917102623ebc0c18191031a5aeca8a97cb1ed906467d78795321a129a0c1c1311f5e01547d8950d128a48344a180031f2603047ac85ff09be04747c1990f0306189c49f96bb1b4e1b447b6830130f1060e3ca84471f4104c602a8fb12a1a253446d894322e2000c7c980c11eb204c40c69515057a071415385d0826301547d8950d128645c400180c11eb20634a8a82bd0a520a54add8f6d03223eda089c61303c5015615680550262000c08982ef0c16060c18d80bb002a082426d800300ae3eac23f88a31f6e53342a285490982565c336867f0cfa636c4a58fa113265e2415e82d3063a61442118f6c86370bbc0c1800301763e4a0c1c0030c160c6c20282bf00ba135c23f84750cda17340e684c131b6565c4a288c7128638a400185f103063faa2e6c4c32d76636c273894b132625c44b7440589be035218dc60b1f263fec86095972d76251481a928123f612f485842ef80063ebc85c8619002a43c402e84d708fe02ec23a910f201e19b4acb969d12e10afe00a900b06361ea2098c131055a015415f800301760bbc001860b0b9a13ac4a29281241a5cbc00a820902263e8434a87bf1ed90afe02a82ad0262173417785c10bb60ace15f91fb0c160acc34a8fea8567000c15f82b30c1613ac4a688db128a226401e8543038626d419880db079e14c40ad852b325a06f45a8800105be528215fc60b09d62514940920d2e5e253446d894322e2226400a81cb0006434c8028e6f098657444da80db02b614acc9680f32cd2515c0de8001080a0afca5045db802a072c7ac84c329f6636c4a28943128e22648b8894f2ba20a422e6c00305de3e4c2a080030c165aecb219035128a14c494084bd216205acc89815b0b272fd40408b1e85df000c7d786192506253446d80bb048342e4807846121ae47ec1204131855a01542c98003017617343058131217a423c80982812d760bbc0a7c14f20a5020e00182a123f640bc14082250c8e31140418cba8263000c2e6860b09d6251405d85310bb60f142fc8ff1193e04c22fcc11d054247ec2fc43c58c161a541e245db8c1614bc2ed45f9ad7640d4817852b0502191c66345db8bb64014177c7ed02c20bba2edc4c32c8619dc4a2908102b61f822e6d08b2172354c1408619309e443a2c9c2ad00aa3e4cc878faf031e184cc278fb68a875aec00a904a855b0ec415644bd8a5661ca223c28b0ded0ec6063800284830904827431b897a130c80542ad802a000c06080551f5e3d647d584c309ae182c156847f1f6e56fc36995970cda5aec4a58f6d13261c9c15e831b2dda071218dc003002a3eac7db80c11eb21b4c26b847f2b7e19b42618faf0c16565c4a589930e4e0af4b5d8f6d0b06253446d8945241a3e0c2c9918b088e3e82156c003002a01547d780c11eb2130c2e09643128a250c4a3889922e2253cae882ad039607141ce82919f5e182cc86918b0146143c07995592c6614341488542838b07147db42ad8006643c08e8531321a35bc0408b8481c754147bf4055855a015407180030076430405d90170c32130c273894d11b6582424c42f1853a00ecabf84d700ba57bc25a8577038623ec17883b1253211e4a5a868504e20d54967421babde00ec14e957f05e1038e07195ef000602ec2b0821b200a0a1430c84eb309e252c31f92350db5086e0718003043602ec2b084d700ba57bc01d85cd06360ec445145cdabde1b4c13d82852afe40fc1d893ad281d15867fd86192b2e253446d829d063f000c01d957f048240d210dc01501c657bc69e821a81c7000c01d960901c5042e0b685ba81c7000c071810b09ae02ec23f88a32b7e19b418f832b0756157e36b9004875713041628971132a264c47f88b712960ba4a1681af09cd0c7e26b86d3098212d42bb90b120ee0a2c30c9597128a252c90689932fb25cd439190c30fbe208c310944311f649ec444816d1b1a3b3c1d5410b802a000c01d810b0437434c00a8e7b216a000c05d8619201613ac670821a81c7000c07180bb06560c6c64f989486370b142609497312a5c64beb894b0d2248d496390da81c742c483b98972179015615681130006137c18d80e3132e017426b87c900aa11fc45180d52b7e15142a4867f0cfa0b4a02acfb709be0ab43a280e30636000c01e86191f264a0c4a1894d22e2236c19881c305360c7c7ac9709079e3b645aa81bd05c6015218fd42d02fe060418f40e386360ab44cb855f1f6e135c001847f2b7e19b430c8f9309d6252c4a6899311b625c4bc48f59057a5c2491480e31ed9157e30c8fb71f26643c0c7984e86370ab47db84c10c323e8418d8f928a5314a47db42ad800617342af803b0559157e7db85cd0ac2265c26b85db0006030430c9597129a236c4a3894f129622344a2920d1eb201741208f6d2ffa3ecc26b86d30dde1f7c2fc8fb90f561a742af86968bf305bc15394c28ac33edc2e68561132e135c2edc00308fe56fc33680c10c32) (ReplayFast.packedGroup 6 0x16fc001800d018e265c033935509864a0c4a28943113245c405480ab000200240c68fb101fa64b47d740a380ce4d540064067826204ac03380a30c324304cc0800d0006443c7db9117083e5aec01d818d129a415c46d8aa32b4e437a098d9810256019c00a800d221e3edc87c96bb09ae25b482b412bb302028c033812b2182137c00680031f6e445c3f7803b31ca063486f87970cde415a095c067001a5a4426e4113b32e03fe1a4968c80cf03fc08980a3098604ac01b8067291642e2095c0ff0226028c8459077058a19ca07fc113014604cc07f8619025604c416284c309ce090c4a59109246a5aecb018952826303fc051813e8257130c85c82d1217503fe05181130322065c30c80ff001a135c1e68563000600ec9df81450dc212dcb319283128a250c9409171285a0604955904e81ff028c089813303220b142618faf02625aeca318fb31eda250c112858322e204ac07f8fc8832f0054261800d000643c47d586130a86518c01d8aa308b5064600a800d21723e4c85a96bb096e246c81a4133814600540068f83210e422c83b84b72d76090c817891b2119019e36693b704fe22a4450923522e2019a089c1330226186401b80a3098600343738e731d665554c6281490d6104ce05181330225060e30c800d000600ecc7284df0dc20a94302890d10ee068c3c3413382661864006813f09d60a9400680a109be181443b814f928625348b888db285a0c7a09fcf93250606847d8413381fa005400680031f5642d401d98e50c320b1433d90d28227028c00a800d210e41dc1219691211903fe00681130c75028e0518003018e66047db40a3b302003400180c701461cc44cb84df026203fc7dc9691013504c630c868d1f06265c261800d0dce000c7d784e7128a250c4a3894d250222641d4894f11b63ec426b88a3321a462c29d859d0b1e59fc2b481bd109a1572051c003018e3ecc0988fb9250604cc3d589471f5e253c05141338006003406381311f7218747d984df25061eac4a5894312c224f4099813f1f62209ca678301061a21547b695bb086e3e82099c0fd132d04c6001800d018e1cd407f8003321a14c46b88081170d044e0bf82c92a2903fe068800c81fb5a440064083aafe09acb74400d801a020caeb8fb48117135c23a8ca908e5020e0068003089e186426184e7001a253446d808b2d7641542c5800d01061864020853108c243740b5852b02b6300a045c00d01061864045910d2bde04ca045c00d0006113c00690910106130c04596bb28c641544a5923522420b142f0408b8986003400180830c32424400a90f700ba094c886808b223611fc89082c50486445426b857708ea0d9c33686d1281e1c9c82a898f23f6235c099408b801a020c001803b04b1020e0018773001b57ac0064067858a50b40d782e880ab00f44798247052606e2006c00300ce022c00680ff00aa0034001808b00ce03fc07e81310116000c05d857280ab022c0068055010503f60018067001a093c0988055011603f40a78183022603fc0c6950d128645c4a8a82bd002a0a74932926d06d20f5c0c841138226000a0c1c0030486044e08980ff807623cc12781c301fe4992089c0152262044c4b4410b896a042a0a7c1310116003405080030436019a07ec0a1001a0154098808b2176543486085610305003602a808b001a03f40018197039a053c25f80030da602ec807867923f621dcb7a8fea838b02ec00140fd80aa022c00680fd0006053ca86894d11b602ec303800300761ae20cbc46b0005053e00180bb202103f6006808b02621504001400d829e022c09880fd032e003412191fb221e5aec82b400daa1a250cc8e800d038a47ec18190ce838b1b4c1d496c723f640da0cbc0fd00061ca404540fd826203f40a74191a26a43a408990c48307250c26183df075242e207ec4c30c0e0634273894d11b603f4860928d21bd03f60c6894d11b6130c1ef80fc821715f4085414f80aa04c4045814f0986423474990bb0502445c16281832212197c19b946283071ca4001414f80aa04c4033808b21b2130c0508003217614bc0898433002a4424879805d08fe445c16283ab2b3619b40bf887708ee15f40b691df027904c61d8808b80ce01540018fb1097e181c0458f932a1a00544a58943129a3eac4c9893d11b611fc7db86d304ba3d64aa594cd105e14ec3368fb90ba61c9c7b682bd12f648a47d7817f032a15f49468fa102de0e444079145093a31ea045c607000603047ac8997011606347db86d32b2e64744a1800d009a013c8b8989b07525e0417f95150ada3ebc7b682bd05e63e840988f83007a156a098c00301823edc7ac9597128645c4a8a82c7129a236c6fc8dfd0516613c324864312f2222c21881ba8107000c00a90f301061d2c05d82be810754344a688db129648d430380152bde434c9639711057a412c0b6836880cf01540018131030602ec041806705b6186422484e7129a236c159824080cf020caf784df05b6019a041c0030176137c0cb86190c4e064404184bf09ce250c8b88945118e3a6474e9013221644e4133814e810712fc273894b246a251446e920d023a078c0e291fb034621dc61d80831aa65aec64f41e3b1b60b2a0cbc0030176065a0eec8dd12fd065e0c88003007654344a288dd032e58240e2d00521b607748404197aa1a))) (q (ReplayFast.packedGroup 6 0xb148ba88b5116248d449896032416396486c44eb89461cbc312880b121a09ec2758fbd031a180c61e959b1a060c24219983b1f4513ae8ba94f1116610a44b2888310463ec40c686030bad129e240872f1cbe37d425384d12b8213a633e84c38dc20daca929382894f198c7cc83ad1f2903fe2488f9301fe0b14267848109a2599cae0929508e219b433e84a709863f942748fdb32d6503467644e9899e385416284ad0c3e04cc2a283ef0da21c9ca0789951ef223fc0b7960321b9130e36982810e4e265447f968f1f71129e16284cf1f1a1b4c39384e9132a23fc45b92c7285a60847c040ff9f260b14248848109d615dc269861f252a129c2618fe50876186c69f8cf501fe6672253cf85094e3e32275c4e709863efc2558fda89873eac14086d3058a01440c394f12b4610a421d88231f423ee440784c289cf3e142558f8a892312447ac414f844a0a040a78001334d1246270849109cd064626896672b8211f4ae481908923133c7d584d12cce14ecb48836b1f6215f4301849089d33e347b486d3281d139e7d98f931f0661447da814f844a0b14140814e89c33e4c8c48fb289bf187c80344dd819a016a248cfb1119a3db21fcc7371cb10e5e9278de305e50a5614a83f883e726d4ac9839703e51066456932a87f7124445843f9872205bc92782f326760fec1fc8419059e0394bc144d78c3e178c1fa900689871ce4bf944c18bc6401c3c58bb101f912fe928812a81fb03f42f744abaf5647e2253c6d3058a0144a9b91f8892f3eacb278fb08007000c40a41d58006075223bc0032f7d11d60018e3c88e7000c86a446b8006380a22dc0031f99113e0018e068893000c7e5444780063b92218c0031ee1108e0018fce883f000c761440580063aea1efc0031e790f1600190a08763000c89543ab800639921d4c003227d0da60018fc6866f000c791431f80063a0a18dc0031d0d0c560019102861b000c87f43038006440217fc00320190bf60018e8885df000c88242d780063cfa168c00320cd0b2e001904c8593000c7f642bf800640c2159c00320c90ab600190628553000c83442a780063c0a148c00320b5099e0018f3a84bb000c8a34259800644b2129c0031e61090e00190968483000c7dd42318006449a110c003225d0826001908883f7000c85141e7800642720f1c0031f0d07760018e08839b000c81141c58006407a0dcc0031df506860018f5c832f000c7ff41038a9e2dca042c103010a21244554191ad220ef20c1cce31e5101367708f831f720104c2880450099053ecd382e70016077447b413389ae15dc1b34131800643f2095c003216d03f674285ec809b1eac02640a39f6a13847ac40738aee134c1b54067abaa4ed47b0405b80063eb2026c2290c8e01ccc9c869c802b000c883400da1de000e006804d00ce000c02d8015221e03048608619006a53b421185630aa663bc82b849f21bd005602d800d009a005487c80a3222e1364465871a814700341da805a80cf0134095405b82620136af58003009a02ec033804d00b6000c060861909823e4c7d79463002a25144a3894d1f564a044a788db09b2228c29d8faf00b61a3400686e7321a462c23082d680cf000c02680bb00ce000c02680c1002a3eac26c805b00063e4c00a8fab114637fc7d8861909be00343738e0d0dc2103c1b58fa10af215f4a9285a9086615347b682fd133606143bd4067801a0ed4026c4c1009a3d64033861901fa403ca318945129a231c46d8133014619a2099c4c1009a000c0069463128a4a0402d8015201612dc01d8e2b0dce383426b80ed114615148f393bf079a151c0a284aa81fb016c00180c70306013400a80fd2015016eaf5805a8263013480b405b80b604ae0268003202e02ec7db40a38006003402685e51fd621dc9a64067809a000c7fd80c71eb1016e2df8067098201340068003014604ac09981c5201e04c40e2800305b6016c00641338256019c05186191f5e4a0c4a2894d118e236c2308fa1092e0032095c0a300ce000c260812b01760134006800320263fc48079283044a252c91a95b5200a04c62f283151fd504ae03380a31f063ebc7d99283044a25144a59281246a56d47d0812b1f62462cc86933e82570034370804d1eb20a8c12586828147019c026800d0006028c01e812b31ca07142af412b8146019c16d8015009a3d646ff8fab09b204ac00686e71c1a137c0e182a906d6079c118412b809a3d6400a8fab09b2107400640a380060034051803b31ca02ec033804d20263fc427490048147019c00a8003098201340068f831eb237fc30c8fb325063eac11280571296250c26c9235127a0ed41b595b51f6215f47d08f6d0b225d0a033c067009a3fec30c81c52bb63e4a033c003018e0304260804d2ba63d62026d981026204ac0068067009a000c01e84c301464a0c30c8943129a45c446d80ab0302415c551849882630134001812b018e4302095cfb7009b66040998131009a003403393c10256000c01e80a12b26264402d81c3027f0f5c42d81fa809b04ac00a80670396130c7c9813f0c324a0c7d7918b0b8264344a289471c7e177c44c894f009a0a42099c131026604ac001823d0006019c01e80a127520032099c133025603f409f4133826204ac00a800300ce00f44cb957f2506412c0c0814e8263019c14f800c8257) (q (ReplayFast.packedGroup 6 0x1b840398991053e03b43748e9110b6315a20ed11b231243da20cc739099905060a09262882f0dcc40c43fba3b620cc3eb85b4877b12bc26998170dc20dbc37491e6871b442c8cd908a82531b4c146844c815b45c48b780ad0bba04a2178c0970f561a6a001c0030a1611ca133cf171baa37643758f2a84771f7cb9a4217806e20a20e8c28f012d06e659385011639035e02681b903a2035c0658115042e099c671823a84cf035c0658115042e47ec08a816d04ce0bc207cc4d301f10bc64a88f1c847747ec0b682670475085e10b925120ed085e0b68f0d058a47ec7868f0f0866056458d8b172d1a105c2f441d18372035c06581d1042e0e3408a8f17058a05c47808181028e2c441848b16842f085c78841d181ae032c0e882f1071b338c15942f19e3a3c5c14bc1cd1e01074683b9081039a40ba06bc22901ae47ec08a81d10411099e25a833f0f1a1e4cb7841d188e605b414b895102b256a49d38b1516260744592423b92a242c20dcc0c90107031c01d808302675824239831502564efc0b681cd0595020e01d80c72c1211cc26784b5025614bc1628433030e566c006817f031a060418682cb010604ca014c029037208ec17f95ef096a032413393c102da0b4620e84f50fed099e7fd95ef04ce4054142900484cf0a7408a8b550a022d3a11dc23b03730aac06581b92bde12d485e90db039a5bfc82941cd886606040a5826683730aac0e684b52dfe032caf781b92782051416884191e023c740c0843304cd06e6af780cb05a2133c16284191e023c740dc8f2a85a33c5c159d40b20690aae0e680d7051712d4a46816d04530b2ca058336839b032418180c7025608a40e693c102da0514af784730866031c133818d03020bc41594267a59250b20e6c0c7025657bc23984b52dfe0c5421982c5099e0a140e6959a8453462400641b9850a0604c7841838c06620a014c1b90052404c0c180d704b63fc47fd8225022a2d242808b3e8307032417f40298372099c014908f030642f2014c0d704b600a41558229231208941458f2109a25a441e681151e4e15f40c681a3165908a625a8f1700664604c0690b521761b840994029855600a40a7828b1e5500a6155811d04b63c5c85f82290c8e31bc0148c90855741dc788828bb20a0fec99542678372099c06483030076639423984cf02560b14104822504fa511c0c0866f0595099e0dc80c906060824095814f062909266e095d484170634cb593d3254506e60dc820b0477032c17f420b8196133c06382b104120cdc019820b02da48c4bf68820841700cca0c81cd83020b2a0dcc20b018e3fc408e8c9f019607340dc848b045231bc8d28b768417031c065820a842f502c817420b899e047414b820b02da55fc8fd8019005a11cc410817f041208ec10b941907bd08eea0c82668417045408e848b0412082c18a864716ed085e14582168417082c133421789161c3a105d40b05a1044e23e96670f3a5702033c58301f101367d7805b009a3d6403380cf022612b439b82ab0416092432d957926ae627cc43824d0dba641c363847b042d082e11d811300ce082c26883f90839082e39b84ad041600c4237423b80e6044a10bc217313a1a2a089cf5900ce08ec7708045022645c49958f92847708ec03383bd008a044c8b8965f1f6108ee1c6849100ce0e341de80450c3e15dc26884cf022645c498780a902fe37a415e927b0bde15242a2861f0aee4964256829324da101ca0d8421100e08ec9f7888911224c221dec0671dc10e361c683ad9f560eb47d8438d80ce548c08997bb1f55044e44a92e31dc103fe8e786652251019e7ac80670226570401e88f32cce120407f96e7020a19b42689295095a187c2bb82c5099e04cc3688727132a22dca16817f04c349ecb8f83f68227019c24080cd022603fa0c8c6252c29044e0898fab09563ec2089c2c5095a15dc269861f0cc60d9c94a86d103223f0c21d861b1a7e044c67a419180a254dc8ba40ff819a3e4a033c0cd007a03fc1de81911ec612b47ad867100e63d84033853f126625943268f5103860a7c370857d071a09841b38da509da35ea1decdeb077a3d8c7ad80a31ea90ef6b3395c108fa129a07fc03d01fe599cae08455077a11f4268847102465702253c455077a048e33185770ebe0f5431c834906aa084cc1394ee81ff03342708faa809b016c07f80cf1eb2139c02681232d22129c26e44e7809a048c2688dcb1b9a0674091969109a21cdc256898b1dd63ba477887ab104e139caa38c8110723712091c737095a3b840398123006611be267980d24a63ef444a9171125a45d4ac48721022a262c14c8c671741082e7719523095a3bac98b893312ca01cc774818d0c02082a026cf5908de013439e8115095a11ec26885050bea5e92274c827022a139e3b18ba089bb077c7c5446f88de048c77084a7806660347d8412382463e12237c46f009a124639e847b0cc501367c1811d1f6a12447d9873f00991246a938115173111bea91861f09a615dc7c1846f13923eaa237c89531263b8207fc05b09ba3d64248848101fe1cbc331846f09a2599cae0847131fe13a2237c49101fe129c240872f0cc613ac94a949d0bea139c16285291f7a3f0ccb586d5116a3dbc91a851d08dd13ae397866309ce0b1439784cf09d614a47de8fc30c06209c279993a8a53) (ReplayFast.packedGroup 6 0xe8c07482ca81ff0bf4a88803d048e0a4c89487910c7e070c07f880f052a00d49e682ca81ff0bf416d8c4d007a11cc147809506e20464454818d0596488c18680590dea05ec22040ad851e2484b61409f82620c0ca888293007a03fc12381c305b6313402284cf01560c5437080d12712027c15e80a9015a0c04c18809b2d22120a056d593070e088420f81f31d420aa2055d5110c7e0a4c123803d008a133c37386d3130618dc98697bd02ae26a415e8387051e3a84239958b0595013e055804f015a011409480cd1e4a057c794873d1e2200dca3b88a723263cac25786110fbe59747938ddb077904a6055804f008a1b4c06681551e22526409488a11e5e24fc7938623038d076e269847b13923c820e3c60f0a620454cab4155809e14a4055c04f008a133c10480ab006e055c04888a122e245bc09891390596071c00140ab809e08240229499114e464c46b88a5117a2284369803702ae04c49a2893f059602ac1864003806e0ea4a3b88a711ae229445e860f02be023c295992d29da06d400180db0ac6608a052c8bd11ae464c05240ab8b06029630784bd325a06d4045c47301b6608a027c04f011602ac05284ad08f61cf426885050bea11c40ce92950cc61d8c0668045022a05540ed81e129323d3c41381571d9a589459541e1831a011445388d702ae4a8a0edcf471e960a34183988b21b1055602284cf02aa3d1c7a7869f1e110556a4c88a711ae05540ab995282ab147c78240a5808a0294256873d00e6034414c8c6707f203347978ddb1e4e3c7430d8827033a0a242798cd2814b011406680a502aa526445091711e425fec79341559e6a3d1c0288bfe814b3c8479597bb014902ae056804f019a3ca2045c04f019a3c42027c0ad008a0c0c1048037009e0c5425986e105321cc438a8e590c7e11cc0ae8289012e22a445288e3117a0782027c337060601142678155001a017423f8045293222848b8831b05fa0c7cb3c84cf009e0b2c045847326760a5427280e90dc5022ea4c88a5117a22848b882fd2cf20c1c10b80150012022c9e7830c809f055c26788a122e2574445388d7114a22f48b780370302037ca329335015606ccb4d97df01de013c2ba82c706ca223a0aad499114245c4ae888a711ae229445e892d1152238c146803706360c7c02893cd22ea0b2c1cb847308ee0cb407780f3002250240ec82372ddd02b60aa80ad03b6011437081e7095e1cdc066995f0c22158c3ef8f111e4a00dc0af860f2ae9079e0aa804503b6133c1048131006e51dc450917122de44e416581c7841200dc0989477114e235c307815f011e14c429594df036a14bc2b1849e82ab076c25980ad0d1a1b8414c80d12d22055439b80cd0f6a319c285415581a218b434680a1061a0054301818d0f56209c25583010b5a4dac6da8c3f1c8a1ef2056c1db015a055402281c7006e1cdc257868d0dc20a64c0b86110fbe1e243338023057a02a4878815f0c1e55d42b185650ca24a620e3c737095e1a343708299302e18443c48023057a02a4843415583b61a34056815505321cdc25786e101a2319c3da868d019a142a0aac7370cc6033424440ad83b605540568045006a079c121800c82ab076c259868d008a00d40fb81fb02aa600cade81c7055e205cc2141c78d1a120c022847305120a6465e800c82ab07dc022803503f61a3424181550e061c040e3830f0f1e60b49b141c788e64e9c14487f3085260920aac1f7008a00d40fd857d06d61a3424180450142128c39a868d011e0a640e396a50d1258ac8f68d88815b0114267828b006e09241488231029a06042b597b302aa228413d80ac8493011412495d505560ab2121c0452baa24bc49b8e75116e0ac48ba82bd0dc261e20f3c0450486079c25d95d4856311cc23b92ee83f701140fd829102ae060406882210c3663b20fdc045049219c4aea892f126a055c0688e75111a0bc415441f7899e090c14595d50afa24cc49b81f711ae22dc37084e503f611cc30d832685575faca3b428b8486092415f41db808a031c0668f1130ae3caa063c31530ae0822054d3912ba901162ae828b008a00fc06580c700d6028408a98070556122c0548531127102a605082ab026101162ae80cb0516157425b82b1018e01ac26780a90b16183c10481150a6214ac5c1862f0e6a0112054c0a101ae04c2022c6110fbe183c022852b02b6255c2ce842912aa25648b889bd01525ffc0ed428b8aba032c18a80c70aba01ac26781150516162c30785310a860b2c295815b163e02640b58b5108e61fb417c83b312ad0a2e063855d00d60284098828b01ad1576063855b81420134307805b0aa701ac2a3c1150a81150e0a6891c8a8315045bc84ff1725150628097a48a7f2c7427f8b22824f47ec23940ada2de049c056452f88e605f41968b1f2be22f62033c4d300cd031e06380cd01963b82294c0cd1e49143e9ac933e8a173ca4797930b1e4d031e02d80c7066d0a7e370829f2741028e7d58fb301463e4a27ac307218513b623984eba3f60b2a273c52b0e824fd42ce44cd8dc20dbc13b84cc84cf00d413344d789a6135a0e4d5a10391131622c84c4877b63041de44e18c1e143a0ced8c103390e561ca87be89bb1824b9d44cd853e5ad2255c5c10135071e0e393b289232414727446f8e0a23c2126c24d2c55113625784d30386))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4143922b006a229445e81f3030226849e884930a425e5a0f9c03b20ad060e01d818302f705ec88b4183807607347bd81831fb9079e0c0905683c307340ed81b311a6234473a92551ef645547ee41db8302063483641cd82ae051c7bd406580d212b4068803b0afa05bc032843b027e3f9c0bd91530377134c0c8c61f098104fe256819080cb05bc2be8069095a034416d80a1027e055c067806509a6061e30f814f89be203c09980fc80cb01a401d80a11fba180c0c681bb11a245c4a198fc109a2019209fc16f05b62c6c067808117cd041e0b0860f0a56041a09bc17920862f9a013c1811251000e295815b0c1e53b466494bb000615a445381cb11ae464cb0381bd004e1672052c15b006a495445280a5114d04ce25685e33296137a094c8d72b05041e219976480cb11f4b33806523be505c38e40d181a2041a091c18d02421894252845116610486301818d166d034606880cb00d10466796940b20ad044688b81df1e59034606880f8820f00ec86040d78a56056c06b40f980763eda06bc2452662509a068c0d100d200ec06690c081a300eca3e8f2c813f188c8924083a3920252001c58b000501a601d82ee80ab46549914051807e4f0415b95931322070c09f829e809f0a8c93586e12b8211f402e966700d2464428c849108aa5924c84961e809b183c02c404584d60d9a01dc04f014200ec026808f00aa0114028858b01ae4f04af780c902da0a5c78e4055809a00ec064804f0076013402280510b16023c05080d72bde00a42588f2b1e3a061c0ac81cd1e42082c78084d108f63c9c0b6929509ad0146026803b009e03240834045808a00ec026804f01a1013601d8055013e01cc050804f00760154041804d00a20b1404f8157041603e4267811122264624879966723be02848c889b50afa423443b827f0f0904463978e592ce2436484681cd1d9a4144450857d22e20dac8fc865081f301cc793409f80a20284041804d00aa00ec027804523163c94746820b2212027c1c6803d0899027e26982c5099e028424080a32ae217d4888809f0876413c2e181c921ad0146041803b00aa011485c805100e642ea051c481293901460508083009a01140ab90b900aa00ec30188ed27b240d4028857d232242d2041c03b00aa12bc307808303a204446288fb100ce3db2041c60f0076015425780451f26619ca7690bb0ac603e202ac03b009e011405080550106162c026826702ae082c0518041222a198c240847d0839028e0ab8035058a133c14392551ca6053c4528009066622f407783190e3d020e02a80a12316020c0268e8f1d161c7c886408380aa0b1401d804f008a133c050860f0252082c29581111f6a020c05181212b82017401e866d08aa5df4015898d132a036c44c88b7026e64b2088c035297622844529171117a64bc8c34083858a133c05086d3023204447d88fa1010663ec8c395a3115e22cc411928111ae509c2ce81bd1f721f7c21486230e72220a041cdfb2b82599c2a485450cda19fc33e977d131a263c94088d7284e06f47dc84290c46106202ac03b009e011478b8e63217e3e4c01a815701222284453892d11ae654c85d84d300aa42e404180d5217a615caea9077216a00f4ae0847d0245035624092948107011401a81570122229c46b84f5218642c430d851f036a608481a4055808a055c01a90bf0122229c46b99532176464c45288bd0c1e0154c9684bd036a160c06d9823216100ee0278045066e020c06a803b03b604cc09841db81aa020c18a80450256013c19b860f18a20b2c2f2847308c2234c22b88d081ab011405080d481070c6c18f80450256028438f805b03b604c401481db02620114095831f06361c7c02d804f066e028410d808283b70114095831f06361c7c02d860f18a2044427641d18a56056c9eb8001800258720e3d1c72c0d0556c1382d906ae5c7a0a7c98d132a264c73a88ff298e512404a4119850e0462094c2671dc104860c781191f06053c7d94119858a133c99188a91142264c8b883332efa47e4090866d2b8239ea068c0c91e2d02ae269827680ab42fc81a86d32689013e92880ab28fa028402290b901ae013c02a84b12dfe0aca055c04f00d601142c5860f022a644c298805982522e0a02ad47d0ab5013e25f804583a21a340aa81190156013c02a80450e6e564cc0b807301a2506c8ce850a808b013c14980ab00aa011401a811502aa375c08c80a11e56071c9158541114a186c45e8f2f0e7e2d541478f1d00b2203c780994d27dd07460aa8119015601540228f290e7a071c2bb861f0cc648ac0ed88a0838f3c9c0bdc15724560634a30415580aa02ac19b412989fe2dc208cc05501560cdc083cf2501ff183c2a340aba8fa0112054c60f32d901660b7933b00b203a40974059820e0bca001c0030789013e022947d009d0156035804f019a02a402a96710629015602280550c1e057c369934505b6313401e82930386544431f82cb00b2577c5d4847306625bb416782fd06c102a60558303008a0b6c62684cf062a0bf49aa959301520e1c0068ea103e60b2a056c15d2392074204fc181280a147a02ac09f2ce20c540988055001a1b4c01e8247052644a41948045023211cc0ae80ad01fe005208cc2fd2a22195401e8247052644a43c881c305b6313468283312cea1db49808035279a) (q (ReplayFast.packedGroup 6 0x10cc0b0860f037a23544de80f905fa0bea07cc0f9066d041e15289b708e61364b6883cd020e160c3138b2316da2d4c8c7813508a220145b283af172d041e15281770a460c1207cc20923060032071c3152e720bba068d7390fda10cc0508985043a41841c9926481435ce421994fe813f0a6c1ca924b02ea093c041c745178d01f614282ec80f3038c4f3407782fa0ffc2288bec80e70c64b94406984561442033c769052101963ab97c8809f125488a403b8eae4d02013c57d06cd00060138065000207cc01d81870c2e22e47a24001804e0194114800100e6019c0278171004e0194114803b022a02840d180cb02463d2483690d9135e4342032c077009f00ec02780270231013e000802700ce05d403480730002009c033817300d202840a28065019a013a033c027007601e403480c9022a019c090807c80cf00ec0008079004e01a406481150142019c04f81a303b62c440fd861b166e140c17b4079800200ec0348083013e4b2c013800100d2020c04f8cd1007601e408a807c80f3000401380690106027c01d80a100f203348678c512079027e26984af0aee019c0c84083804e01a4000803b0142068c0ed808300ce027c397873701a2205cb158451094a2e8c61881fb0f564112068c09f00d212bc06884a109e10346034809f0e5e019c083965501f212bc01d80d10b3e44940e687630fb1041e04f80690a0616e207cc09f00d212bc25486fb0a0616ea068c069095e0d9a04fc03b03b607345d5408399a214c40c38ba480cf1ccc257880b0c4a16ec033946a80f707d458840678b761ddc2dc40278002009c25b806900ce01ec01d811080f7009c03bc0c900d1009e000802700d212bc033803b221e074488b40658076028488b858d27b1009e013803b00d21344269817b0759009e2be836b000300ec890800101a2009c01d8107221d00060008064804f03440008077004e01ec01d8083135e415a041c03b1e5901ee01d8f1f28164122013c07700d2009c258800101a215f40b6807b09be135c08a8065086601fc0ac8b1a80ff187c269885d026617b203dc077004e000403480d105b6028408a807b086605640b68b1b08a22bb496686250e3a042c5918b2110da155c594407b807601dc0008f1f03be436203bc0690192009a032c03b21bd009e06882db0142033c032809f004e0194000806901a20b6c01d80a102e6178c29080f902ae01dc219807b00fe41c40c08b111d9e2c6a03fc0d100d20004032802701f2220401d815702e6178c2908077012a229c46b84610c3615dc26984ad01060d9a03dc1730c3e15dc2698885026617ba03bd04921ba495401a88a5117a4f42013c0650002034403b803b21ba41c4013915080ef019400080d1007601dc30190d908660782032c0010076019403d83ff02fa01f203dc03b224200ec00080d100d201ec7db8881095a02ac2c1807f0c36020e26986d102ae437c2198095114e235c45492230c3e12b401a81b302fe17bc89280d5223a513c3a686f12476424c10e863f0fbe00f40e18889040101fe01d81571102025445388d7093101ee01d81e700ef0004068808301f1019600080d105b600ec05081550ff601940be83ff0415019606882db00021fec050815500d200ec256807b010201dc03f818301561b440c680f91102055c03281f7042e43742198caa842f025445492230de61f7c9f7963f074e437a0fbc26f0991063630f857d09a6496425680ab070a0aec13483cf00560dd40748227080e1e3cc9b418380d2034416d80010ff600ec05083c3030606340f3c603222d063600080d1010722040ab8083012a063445390d911ae11820c1c03b1f523f74219818d0305054e3ee850317d62f3c1708bb680cb2f045dd807f05c22eba000c03b01a20194000809f02a6048416d80a10a62061c03e809916a207dc5ac830903ce2cd20fbc39d00d2034401d82df05ba2dac5c3805916820f4430d831116c210345c6415380d20194000809f01920452090c15b028e41aa04fc03b01a2028403c407d8a62061c58f407985b6054c0ba80cf0a62061c2c94001a3f6027c032806901a20b6c01d80a10002033c09082db0a62061c58f83eb07c60f441f38b8b16be2d845a8807916b25a34ad2804d1f1101e620480591232186c30789bb2da90006032809f000201a406882db0142033c01d81210b060e7416d803b014214c40c38b1f16d610ec03c8b5907222d842068b8d084a659c5a082e316a22e1c13283d480f3160c16f82e116a201645c38b41035e0f5403e8079166a09a409695e0813f00ec068806900ca000408a80a105b6055410b853100fe4b2c01d818703ee10ec04f8d0105c231f210bc64b2bc603941a1420b8a62061c5e68be905c201fc5da4001a3f600ec03281210076061c105800127b1082e01d911683ef35242818d4a830f14ac887412182ae056c7eb406580d201940b884ad0242134c2bb8186824307dc034806502e2032408a803b0142068c0ed8b11024207ec30d8b370a062ce2090c03b101e18942dc81210a4241b445c8f4883f7051c83941f7a3f601920c1cfdd0c0630b42818c2e80cb00ec890803b03060734032842901a203e492a88a711ae06cc0c081f28307019403480d105b604fc0c181bb827e05bc2be84ad0375060e4cd80a11b9e493a032c03b2242019406880690306) (ReplayFast.packedGroup 6 0x66c2c1816b027a0064125957f162a056c098409d82e22392022c1bd033a016c129819d00b6011404c81a0808b06f426d819d00b6066c2c180991fe602740224259837a02f40ce805a84a702f4095424b80060452124c1a103b605c40c04247800604c408a92bc83b70b2c16d819d00b6000c19b84730866091418a810b050a04c425a857703b6082408a829d16aa2d34c47874683b710cc111824683430b2c0d084730866067402d8003066e076c104822304fa091e17682f511ed076e01f93c1053a042c6e8813083430b2c0a38181033a016c0018337096a15dc0ed95ef0b6e0c54104862104460a0400a843b2b065d3c176419d800604e604780d9011e0bf40de82ef31020124006831509b20684098819d027109160de81a1076a04c2033d355062900060008066848700042bf42418002327a11bc0011c5508c60009026845f0004166422d80024002114c0011c51089e0008e26844300047f5421b80023fba10bc0011fe1082e0008ef48403000481241fb80023d620fbc0012009079e000901883c7000480b41e180023bda0eec0012025039e0008ff88027000471240038002004c0ee805b000605140f080e708e60a0c01a8097115248d40ee81bd02e6015c0f18315258e0af418e830d021f0a0c08741e3800605140f080e708e60a0c0de83b512ee180c18641c1844a0bb2087c60312ed039e00181e103ba043c0c080e3828a06f4b3c82fd006a039c450958508be0c54071820881cf00d40b782cb05de0bf40de96790b160e740a2805700d645bca0e830d076a079c18a88a9114a1b4c14389a9246a22f431f811f041200f414d81c306620704101802b2c220cd41eb80e7252e4b0208fc1bd05de1b4c14389a9014a1de48b7941d061a037c01a831b063e190c07781d305ce0bb415e843b2d4e05fcbc39380821f077402d40e3854637743708057007a070c41683311a0a00acb08810f045e039c29e400383ba016c0f0800308e60a0c23b806b05de10cc01a80971152488c91a81e3041200f40718119023e0ca40f9c2830b860bb415e821d13224a6cb28831481c710cc0718991057a1a620f1c001000611cc1968013023f000c23981e108660a0c23b8035012e22a448f83cb0fbe229c46b85b90bea1182001c1e1037a01ac08f82fd05960e540ab820908be229c46b80030232493cb84817f03bf4a8c18641db8aee5aaa08fc1bd03ba047c0ed81e100ae01ac177803503c60c3426d81e71152229c91a88d703be0c5414380a50fbe06042dc85f50c420eec00a41df800206f40f181df0619079ea3b958502320ed418a41e381be00d4ab54003800206f4060858b000507860de80c10255077e1da801283bb02ec0de41db828e055c21841d1b2fe50720e6c60f007214ac22e41c59256228449688a91326488c01a8163051e02243699919098e19c4b61975b04aa4ed4233923b0e461f1428686410c8a104499741bd80020bfa0d0c58b0301065e19b830d118a0b2a052c2870149064e000901083230004805418d800240520c3c0c3030700047fd41818002004a0bdc2250e99048609081358002403a097c7390f661b3a096c5850b0e479cb5c87df100a0f249c2838718b9048600080c3002504660008f25201e030c0984107820e0d9a088c84f1b0d043e3b387550cae3ad2083c77d0bda03e62c087d506cd03862818c8e81bb12bc39986e10546327206dc0f90255029604a916b29c901760e1803d2cce043c23e805d136a5e3c2c1851b267a13443e495c1095a187c09784a7025a118c94a8260811712b42da401380260bfa033c013038a06840cb852b02ca00d430794bb29da117445288a70ac60b2445e88d7325a06d4230808a802704c400980bd0026019c06e80a501b600bca3c88a5137a45ec12c804907610376224804908b5029600980670c1e057c05280c107be012416b406780b6019c0af852b2d7a030408a817d0a622c7a052c22d28f1019e05280db00ce116cc40824081b7030406d4067805e51e4452947500cd029606080a5088e10c4307852b00621172052c0c1014a0a9c29580350c1e117206dc2d73102094a052c02f02ae5f940bf9477114e235c30781b48027000c098400f8506538a001c12b023202ec09a81110006003c052845a801f04440838119026a000c369811f0c1e015c1c8852b02b60294227846b03ba0e540f182810072003c2ce94c90b321fac3f18369091a158c2b3819b063a050c15e80db325a2304911923513261bc409086432659003e01c828102b61b4c307895d12aa25644af9223117a236c37986f1325a06f40da87eb0fc6190c009800f01c2037421693f712f2233c0c940a5b1b2158c05241358222046430783150a560b2cb7e895f1e6e534c09140038006112208cc111022a14c4295860f170e2e0c08c874710f621bc43188750c4e1a345b58b8b171a2e242e0890682430ba4b1492fe822304440838121024702ec02d41218a5614c43078115170618bc08c8399096e016a08cc48b16e1044608398d90ad61b84151811104960b2a088c5650619041e095810708e6183c18a811901c5042e23981110215046691f84bc8223058418a82ef050a0342085c473062a0cdc195820905de088c05041078256041c05d8473086605840be852b0a622c7c3fd8be8820f11cc0b080d9022a10cc307810708e6))) (q (ReplayFast.packedGroup 6 0x3c5a05ac001018a0782050c1e1017e000204ccf010bea000404c81190c3e18947938f2f09965bec413831681333c042fa8c48810712bc3748d9c80eb12bc6158071800a033a034c4d506d5019e26a84f90ec50146212815080370014033805108e60ae45df801b00e20e2c0344071894602dc139406980ce014423982b9177e006c00b8019000a12dc05d80bd102e05c4af78069004e5bccc1d88210dba045405993f100e21be43c7866716f25d7c2424071822a11cc40b871300e20ff41bb82190f260cf41a4862d1ca2075424586391896317c5a78d8918ee31d416f88e680e321ec316406988e6179c2398e59102e1be43e182730166467c034807103aa123c2438bb3184606ac0d68c5f18da0dec59f4071881e243423a84050756149420f40698d6a096a033c18100a302fc002c1e30002032c01f81e1007e0004002868d005204540338134800b01440c182a5000212c437081dd0e5e393c38b863f0fbe001406e81c9102e079c11081350c1a051c2734005842e088c0fb824304fa04c4002405b80020116024805b00d20a040228223014207dc8fd80708067088c019828111be095201cc039044650dc9504071839a088202dc05b00d3032c0c1405b80d2085c0fb805b009101a602484b123f6085caa7814500d208840f3856b0fca185421d91c480d300fc0f08049007e0884038806903b901c62c587390a6204542958b8680b70a140b080d08093032c09a802900e2012410d805b007e04542a08b790c361ce40734071abde00fc0c181f7050a01c439c811516aa056404c81b880e3060caf781f7086600fc0f384510c3604545b685030351012606581cb00921a34014808304590126065803f011e01c409a81e10306088c14081cb0092079c21d8074813f05fcc4288768093189439c805b0092360494a86030ca1020e0ee805b0dce0b6c34680830192096c105822b0482047463740838192016c346822505020b6c12d8c4318e6089416d80990a062ecc63682a103621fd202dc21700b61a34373811d05b6032412d850112e5016e02d81dd08f60644024c217011e088c024405b83c212040ee404983f601240ee8281010607dc0de828100b603240f04083837a03241508115169e1b045aa407183f600a410040678c1e150202dc033009610cc8208070809306f4064941303c101160f0803f819206f201bc60f023100ae25685b707d6022a006c4ad026a13ec27c860f128212b4001c52b026900060c080010412003402d829d001a016c00082092bde11cc0de84b5017a04ac219803f00061484b3c8dd12afe02ec0a285ab0b4a0b2c0cb833700624f4426d86a5117a4a6437281c311aa4dcc0d981f102fe487a006c00d027100461778001041219ac0de812b00924d8418a400d837a030409580010412000c00686e700ce004423984330b85004601e81bd00ae0bf4b3c82b50386341401585170826567c2f3400d82ae06f4060812b0002082417780030a420c54369828724aa26a445488a50c7e488c91a88bd001a11cc0de80c102560c541438001041200f404782fd2496027c14d824f01c6020a006c03502ae06f4060812b007a015c21981c303e603dc0154001837a000406080bd0022000c29082ef00920c5412296bd032d000600880030a4206f4000805b054247ec0068037062a1b840cb86a5030100de09580110002016c150800d066e088c8fd82cb03960a040c08171028e2ebcafb8b14801b08f40c0400185de04ac0018521006e09fc0ab8097115222949119235117a003415e8001062a095417381d301e5000600682bd025609fc0088157006e025c4549235011e1b8415182e705d2089421d8303002a2434000400d825609fc0ab8037012e22944de81bd008a018c02b800d22f60cda022c0450dc20c54251812b0022055c04781bd017203640bf827f006e025c45388d7073a06f405a82cb063a077a05ac27f006e025c45288bd115248d445081ed023d0116095827f0022055c01b8097114a22f44de88a122de22a491a808f01120bbc1ce81cb000606f402280db04ea09e41518025062a031c18180d9021602d4250856301725d6c00685a9114502d60de836709b602d41868143283a0b2a085c315011e12e42d8858b28e2047c16540db825609fc0088157006e025c450916f037a0e1c1c882cb2d820c3426d80b902fe5a6a022c1bd00c6015c06d4011837a004409580c1066e11cc0018521008a016c04ec2890e7501160de82530023000c290847300220cdc1968159007203cc45f88a7037a09f404b812280230cb40ac803904fa088c09880f303b222fc005889b00d9000e001819d066e016c0228031013a11cc12c812b024e042c1048223065a04c40ec800b002201b445d97de8263238447188bf113a0c4a085c19d00b611cc001830d025610cc11982cb007e0bf40de829d05f655fc0858130824f04ac17e81bd050a09f418a82fb041102760ce805b024e02740954127808a0c340ce805b09d6067402d941d030a051c119812722de10ec09888d1002a05c440794d90369049e2fe941d030a062204ec0bd037901160ce805b04b204ac0228249037a136c2c1812702560a141e68314808b096404e847302b201140ce805b0256092c0ed8b1502da091a04ec003008a067402d816b0596051c04e824682d701140ce805b037a) (q (ReplayFast.packedGroup 6 0x6f401e80cd030600fc0fd8157006a56140878083114e07dc11088d7027e560c0f3403f818e06f201ec013007a07740de8037007e031c0fd403f8062064c0de81572666020c04881910442229c268847b0afa235c94a92a3226e079c0bf843703ee05bc09e809f2f8900f601e81fb0d1a1b9c0098193037a180c01f8037022a01740ac81f7019657bc0c18241023a096cc828b4680bb00c40de805d02da14fa02ec1930442068c43b80df283a2c4459b88c922de05c42d788bd11a207dc59d80ef076e06da01ec0130326055c0f19837042e180c02e803d03c600d40ab868d032606f404888a1125a4ed40c884d1022501762a381bc802700a4035812d037a187c2bb84d3095a078c0ab803500261a3406a80cd0146079c0c3818d08760c1c02e86d30142561405289a903ee23dc45287df01ee5a3c17688bd011608841608521153a4742009c1dd025a078c01481bd002611f40c88097017b03340c14097806a055c0de861f0aee134c02e809711422294453892d117a235c23393170a7600242f780f102fe5e7a02ec1bd09a60172009c029025a06f426980cd030e004c02ec28707160632009c1e3005206f406681870cc604b401a8157002608a430f8577095a025c06788a5114e085c45e88d72b06079c399818d014a1f7c045852103f2088407b805d017a07da096c1bd03f603240144123838e52ea07fc1dd0306085c0f1812302be033e112845f115248d4b7181e730ae07040c6843301ba07da038c7670eaa14d2024c2e118e500a60de80710d1a03fc0f180cf03f6001402480290461033e07f8135037a01c40f184d30c3e15dc92c84ad006e00bc11380cf032248ac45289bd117a04540ab94210a82148430d93ef034e0c2c0f340cfab8e4d3c8bd4071837a03fc0f1803700e2077439e80cf008a07ec09a866308f64f1c0c840cf83ba04d430f84d30aee49641de818c80e3078c038818d008a033a07fc58b01fe0602006c00d0a09049e492843c8247060c13f8216823f078c02dc05b000a063203ec22b1d6e261c03e411983360f02085c143003e495a07bc61f2f4103d61a5835706b60fdc1e340f38dbe036a076c5010a06361a02ac7e9050618540af80550b35039e23d94cd0cfa552c257872f32be14642a680e30d420374576846881c71c2427140db89aa0d9a06cd1f527dd03462c5860f321a2e0a055c0ab31ea0c72063c04503c5030606481fa817b07140c840bb805e00da05ac57709a649642f1851307dd02c61bc9901074d02663c08818812b1be41b3408989aa12a447580f90be5020e0c281d080d31354237808a806f3cb419b81e1012a0cdc0448f2b095e02d478b8037050601a408c8169011e0e740f084d51bb6375c219874d0d324c8c15e88a91322247c3708f1102f63ca439780991e4e03b404180ab0dd21f7c0bc91e72a86305204cc0891e560cdc05a8f1700d2046401b843302d21a6415e89911e2205ec794872f03c2135425786e106ce0a0c99188a72326235c454891f1bb6375c07a85fd1e5e5c440968f00811301a408c8443006f01a408c80b51e2e0cdc6ec8dd503c2376c6eb8f1d017e3b840af8089006e026479580a525a20a1c3f587e31e5e4c8c454922304aa02ec667829b1e2210bc32180b11e5102ee19b81e1017e3b840348119016a3c5c04c8f2b050e4b44797862330d23c9a058c29b0fbe30341f383ed07b6353c4438d211a6a1ecc3d881d30712322448b8257042a083c49185072589026619b8f1d013203747974099866e078405f8ee100d2046404c9323114e235c4549235006e057c78e80b51e2e13541dd80210162399a04cc337095e02240f080bf1dc23c740348119016a3c5c13f8f110dc20374ad092c112263cbc04c83d308c900de0348036811301a408c860f00d2046419b81e1017e3b840af80bb0e723ca43998f2b016a3c5c14386d3289e3c442818f1d01120af414d96ed02ea2f12044c33701761ccc79581e1017e3b840348119016a3c5c14393231142022478e85030da61ce4794944f1e2222a406097671e4e264c0af98352b5a1a4439288230179030614d8a4e817b01a408c833703c202fc77085030772312478040bb866e140c28084fb00d204640f080bf1dc2057c78e80b51e2e135479792d10876185479586e105460d8c05d8f2701da02ac41a80bd02ea2faa05ecf2f08a60df441f83eb17f102ee19b81e100d2046405f8ee1016a3c5c79792d11e563c7415186e10c2a10ec28184fb02be13542e088270ec6304c6aa8cd307a209fc9608f1080d30cdc0f08069012b02fc7704069812a3cac36980b51e2e01a478094d3114202ecbd38f268177025479580b51e2e01a478094d3114a22f40a480a50fbe0cdc9f7852103f1025619b81e109aa0dac2be8f01016a3c5c04a81e1076a4c447934095866e078426a8ddb1bae0a1c13f82831e563c441d08f1c80d302d478b833703c213542be8069050e0dac7954069988e01a479580b51e2e0cdc0f084d5095a488c91a825529ca02ec31f87df057a025479796c31e3a5e84b84850309d23c9a04ac57d066e12b40f08625027e022c2dd8f1d0a4205143a68095043a229408788bd1e4e149c079831d0b2e3c42034c57d066e01a40f040bb816a3c5c19b92c72d1e3c7409f8f2e81430a1c73a920d012e53940a2946e8133028477080b50132) (ReplayFast.packedGroup 6 0x27409686030112045401b8091032a056403c8135095a0334013813d0282003445288a702fe22f446b816707b244dc1cf81ad0c4a09b45b240b1813a02c40964091813a04b404880b1823e037c0958079011204d401b802f2ad502460c481210162203c0c9809d025a04ac3048079011204d401b802f02ae024445388d7304206d2058c09d0256062409084ad01ca03bcb3b97a101aa02c2077c0e5013a04b408f857102fe04ac03c89b10269039604e812d025606240908089006e01e4018813501ca652408f40e5895a5f9cb3b97a101ca02c69b284ff03090276031812b0312048425680cd0c3e074c04480370246059caf68155034201e40b280f9106a152409a802f02ae02740ca880f027e4fbc08f8521277a4f4204ec189024204ac25680cd2bda03e42bb8835026a04c40cb830b0256062409084ad019a57b407c85770c3e05540e98131032e4fbc444852100e202740f880ef034609b4132811d016207f2091c12b011200dc091812902fe036408f818b22de075409a8149005e024445388d7036a186c0d988a5117a037cb4d913b080204941b2812727c9075603c812a831704ac0448037031601e409a418b914203640c5811e831304ac03c8135011200dca3c88a72326162c0ea812d03125b2a0eac12b0b16017a033c4af0dc2036a02dc353321500fe02d803e8007019c00140e78006016c073407580b601d206dc0db0005046608c800283a719d4001406980d2000a0e8d87d0005073602d91e080ef016c03b414180b60502003c0070005072618e8002838f16f400141c58a72000a0e0c591000506f61698002836f243c00141ad80b612920d5c05b152106a602d89fa834f0ee400141a3a5e2000a0d0c4ef0005067e02d8c8c833b016c4cd419b9bba000a030c061000506664df8002832f016c72f419580b642c20c9c05b218506466158002831b5154001418980b6644a0c3d4cd00050616aa5800283073ac4001417bada2000a0b6d2f3000505aeb6c800282cf48a40014165a4ae000a0b0d61100050556a3f8002829f0664001414780b61d0a05cc0b9000504f602d90be8273016c3a4412b80b604aa09ac05b1f2504c602d8e62825b016c85d412980b63972091c05b1cc1048602d90b8823f016c81a411d85aa000a089c05b0895042e02d8450820f016c22940ff80b60aea07ec05b216903de02d825e81e7016c12b405780ae000a078c05b04b503be02d907681b3066c00140d7833e000a06ac195000502be0578002816702cc00140d189b6000a067c4d9000502de05b8002819b1354001406380c6000a01ec05b0079032e5a18b4b0aae2d12064c05b06920d5422940c78252229a062c7cf018a212c42288511ad503160628849109e3722062cd67108235a2061c61b31d5030600184d50c3e15dc08340bf81fa01942a740bd86964fa205dc83b0faa1552056c5650d7902ae00185830336506c08591ac814b39dc052884f10963582052cd6310a2370a051c00306960d5c0ca80608143186c3148b92813f2e745a486931735025e00184af0b0e03ca04ac3b50005017e02f8081809a01e605f800280bf023c02f807902ea022404080368113030c001408182be183c03581150a7d01e6001805f018600dca3c88a5129e01e403d853b09c1017e001808f0102030c08a807900f614c42a0861b2222020c5bc873900bd020e001805b033613fc28083b9170e2ce40d7855916de18cc5ce40818006030c0ab808f02ea04540dc407b8006160c06d819b09b651542f980890c46506c95c405f80be000c03180ab2999017e00185830336017a026c003321a14c40618115009a3eba03cc003018612b4258853109f201e47d7811501a101e600184ad096213e41dc882309ee14c4257849d0186045401b8583033600bc03c9229299a0af433680811fe617ec0a28aef012222a44c980830a5601ea041cb35170606bc5b5407ba21e01ec886407989f201e2040c00300b614c408a858303360e441ff817d027a007c18e8263162a2c7c440991280f71b4c3924079800612b425885830336515402fc109058661f202ecb53165e06bc5a6405b800603140004045887e1112020c00309b615dc30f9259095a203c4018545020d00fe001861f095a136c2bb806300be5b6461580af0e8657b42f788310a66036201ed07500f100a6001861f095a136c2bb814e80270a1cbd7400d817602b2002c07b03ea2cdc0d88b308007000c014800500260482002c041006e06f400284ff0102183c01f4005808200dc0de80c903f6033401e80050006134c00681832976188c453816703cd0106001806b005100fe009853132ad00160018029008200fc001800503f606f439b84af0086134c11b80ff008a21ac04a4045800a07ec0de834101fd010601e81bd0082000c311873f007e004c2958531031a078c307804518022e0c0fd817d02ea0554b7680fe8083010401f81e701ae077201fc003007e06f4240805b007e017405e81bc80bb047c0fd803f007a048a02dc1bd09a6079c39c8623001900fe01480038026000c09a403d837a059406040038026000c0f181930bee159402d94df03f500d60a38082802700d40c6800503f6004c01e803702ae064c0de933301060644b238220807b06340c981bd019a00140fd81570306043c04181f70a3a088201ac0130326)))) (q (q (ReplayFast.packedGroup 6 0x202c04d4015802a202c06680750216008c05b8003007e05aca528e85017102de00a880b00ea00b4066879f2c561aac0824023802a01d40168811101612cc06084a900461c3405b879f0f6a1aacb9e40b780461c3440580c10aee44642d385a30afa15e40c984b3002a0484085807500f200b4408800302d621e40bd92ad0c7a1a0423683fb016e015c07981e5069603aa05bc0ef208a02c45c74023818215dc254880b09660054085807510221c5407d8003016e008a07dc6b70f69030625980db0dfe033420593fe802b202c2d0809500ce005205bc18927fe1bf406080b707c1030640594a527fe1bf433080d510164384a5280030182204440587ff033e108c7108067216615f49a940c19016446425980c101b602cc2bc85a3184a094448a40c184ba108c0b180c081cb0844079400381f600040928079024e198c08586e1005a000c09080cd09660f8406d91a30e224464a928e212666039207dc00101f6033401680ff0c4a202ccc18105820a130a07fc4ff021600b406680fb020a03fc0528eaf098503fe07d802d020a033407f834d09850416329863c81ff048401680cd0dc212cc0e988f906ce0d7c3ae85a302360efa07dc7a301f603fc066802d098503fe351833b0137025400ac09b002903ee35186af09661d9c3b086dd0cfa074c38893771066000425981d3019a036c01383e10216152c00685a700f2198488c90e101de05740a58f7c81df2e9c05987dc81b3036461985c5186903662e785c71af1032e63883f304e102be370964904f20a8c0e3409f821a007202dc58301b2033427d873907ee506c95b8164805b03ec0cc80ef068a010c1a984ad01fe048408d819100f2027c23d805b02aa02cc0578385005a0c941918dfb1cfa38e48bd8149112e39d49d798d2813f010c3ac8351068a1dac1a980f30f763a6c058809f2c26032a07dc345008603bc25680ff0242064403c875901f61eec23d8e951bf64ccc73e40fb808603bc07f812101f60d143b2834f020a044c4078426820b010c07f812101f60d3c9b640ff824203bc31280fb868a0d4c08d834f020e065c0218ead08762dba077c19701de051403c812101f603fc6fd8e8d005e143c0548e950876188c75640ff81f604841a2835302362f845c1860f1d1903ee2958e8c81df01e41a2835317c2045c746918b30dd03461a2834f020d02d61b9809881474acc35d94aa806700cc27c84f709f636046a081af186e02cc024800c80e304141c1811a806713ec27b84f9006602cc038408796d22ccc0d78b7480e336046a081af186d00ce27c84f709f612bc24e812100f236046a08cfb006601c416f800c80e332fc0d881af17f601c461b40339a8233ec2018d810066365c1c080591b2200343cd820d05be32fc04380ff01e204741ed81b117f5021e6cc8d41039607ac68e831906ca326c480890b01f648845bc40339b3236044888cfb1a821e9c3b8805d110e0b7c65f91230146084c019805703de25f405a4033841e084c1038cfb05be32fc1b687a708061a3411f86c50f5e03fc31f89a3134a021c1ce88ef120634741978033045d028e6cc8d4101461a3405a81ab16f102d60e581eb2e463472051c0f306fe2de2038cc7107e620248ad405d814a221c0c940598d5a0162024ccfb0092350202cc213070203ca01fc50109fe198201eccb7196621146564025804a00040908531321a03dc02c40258c1e180c7e8401d831200742c180d901de0664008803f022a050c08c95ed095a03dc00c801f004a03e40b2883503a601ec0e4803d100e4a5a01ec095095a074caf680f90c3e4fbc03881f104ca4dcc01e805d10ca2d5201fc011007e017a03fc6cb0a021b1a01fc01d0022160c06c80ef03320344af684ad0c3e03dc210941b03a601ec04a826b04da059c03080b9014647d401f87b30262245200ec00100be0624008861f095a007406880f702e6401c099837300fe05541cd8b6316cd00760c48011016a05fc00e812900ff15dc30f8123032a2dfa00ec17f0aee187c09181550316047c25681d300fe0e1c0688b81025216cc3c5819507ea21640c780af01664a5c28b8159067e00749364195895a074c2bb861f02461f54405877c82b33e840ac8b1b073e2c620c7c3211bee37b40a587f8825305cc09440b582fe15dc06884ad2532074c6fd81730169062e07b818880ff01fc0c4c121000101fe008817f02e612b408586210aee01fc803417f80be060208ac0d931cd04360dd804c80d7070c14d80b3021a09c4b7681bd071e15140d2401180d6004207bc06b022903ce03580f681e301ac079405780d603c201bc057006d02fe06880be81c71cb4071407d80fa003207ac0d101e902d630f80b4828312bc168410f82ba043a09fc7a3038103064ba800c811312b40604075811201d209ec0d1099904d60c7800c82632f24006412d9d6e0032051c353014502ae05591da825712b4cb74129895a137a093c0cd2529033e06795c8824b0334a4e412381a217b208cc58302310486044803681f3034407c411d823a604208fc0d124b103f6068836e81df034492d40e582f63ae206ac079000102c6115800c813b018c0678478812321fc8d18192801b04ac0448079026a00dc00693c701f900360958079026a022401b800d00124f92006c12b03120484058857d232204ac0c481210162) (q (ReplayFast.packedGroup 6 0x1c28185010e5e00c400a8082800f04840038005107a005c8de8713056a015c3618d40802f4aa4052401586aa0d1c079400780020054001800700f2410c0bc8005107a06a45f58bf110962fbcb1a8bec802b06a400184ff000e01e409b4007800600540e78006802b000c0038005107a005400b812100f213fc08a941b00f601cc02c8187021205f40e84017800653a200ac4f90001001e0018007034e20f4000807928360452003c001000e001441e80cd024201e400a80a509f61d8a00ac003005a46fc3d08381002a1b0c35f8191093604ec0b69644802b0e0490080f30ea60d5441b4007800a20f40629635006900160c4800300860054039883d000a18bc31484ff09f2140c07c800d32220122002c00300860054039883d014a0004066850109f61d8c07e99110106506c1ab834701ae001c0b28c5d0236007c00b802100a609c411c8279028e1df401586cb0a9e00ec002829b02ed01ce001883d018a17648d1401580b620f4ba6800100f2062402180730a06005430d883e80e7000c41e974d008618a430d881a8087000c0c08003107a033403c8085272a01d430d808b17220224064837d00fa667420a87b92d1602e40b38c5d0eae1dbc3c1801f0042152c345827904e22bbc2548043179e304c6028c0b176e30445ed8c0918021f04284872100e5022641e807517220214044408b80ea0214066883d0116022401987da81170df40e64089806a1404018408783860a6c0b04085907a021c28184f9019a1ef464583470109021e001850309f213fc066883d0c52021c03e808581060212043c355068e001cb364085806a13fc9548d991086366a018c0851a8a00c46a34085810a36144248d9e810b210c088408382a203e441a407d86fa041a03ac00300bd01a60018f8902be05347bc82811ed1017600187510eb6206202dc00302fd010e001814503ad01061a68359020d00d601a882b109e21246e34035905635944208d628063210469f402b80b6069a014c00d026a3ed413f909080471dfc9f540038046062400680290002000c0b8816f1eda00c401a8fb10aee187c0158fb9101e4fbc29093d1117e226c8bd812d1f565fbc7d9402b831200c401480f7028a000430d843b2b062db4469802b11326532001c02300520514001804101aa3ed4006801d1f423ee47d880c30fce23644b084dd1f6d01060c48023001a00a40a280010006009c06a801d1f423ec4219913700fa23447d9892d2fde59347d5402780f23ed2011c189001a00a40a280010006023c0178023004e04c4c6988a5114e26f446b917b025a560c87b911b2fde448a013c1890002000c011802f001a00a40a2816f20aa00d406f91150aee187c0139123101e4fbc29093d1040a22fc058889b223645ecbf790f6804f062401480f7028a000430d843b2b062db446a802b0a426512011c189000200a4013816f001a4a4c45388d7114a26f4450916f005e0514016917b2b0604b402e911f21f6010c23d802300a2148402093ee80bb0004014816f028a203c011852127de0174bf7904b283a43ca02ed053283a444a013c029011e05cc0068189252622944de802f00ba01a400080cd095a009c368800d09fa062494988a711ae118407b88a5117a26f40178029028a45ec087812d21f643cc87a8127284214840414069a2f6434a02ec029031200040069293114e235c45289bd028a0174ac1812d21c25fbc86d405d801a062494988a711ae22a491a82870052051421981c480a319f40c34029800201e4028805d0052007202ec00100f201440c48fb10c06154a028c00100f2014476c818901ee06e2028c189000203dc03c84ad005a0334001857d004e055c94c853f0bea16dca5183ef01d2145499d826b02622c52021d059254e4462011d9450311005628080108007000c02184b300021ccc00a8503004615dc04480f5023e47d403440238002000c281801500461e94b2080a700d1008e00180010e661cbc02887bd019a12cc3b185030312005443c805d00462dcc080811a80bb1ef488c8b730236067404240518006000406684b30e66140c0c480150e5e21e41a585510dc2009c05e818b1db6021a011c50301b203b42e38c38802b000c00087330a02061cc6381850e5e033c00a80cd09661b8404a8067015e04fc011812b0af20c14a5a810b0282098c2a687070eaa03141a583392232438430187c68047506c8db8238802b140c001ce590002025400a80030046017404880512caa1edc3c196c880a3024409080230216000c00a80a500a202c488f4051896602440c88003024221e40b58023002a042c052911900ba06b406680510172022c04e8455015d01460288074811755f42d4808a80eb02cc07280748123008c27f81ad0216048407b8b6880bb008c00180cd002a12cc1a3815100ba13fc489812102165ae48ce91a30122438402b99050fe101762598121019a008c1a38151069606b40858003002a1b8448996b9004e06948ce80572346017488c990500eb318463485c91841008e066801509661894011887d083602ea011c4b30c4a064409080150006008cb5c878300ce199c2bc86350f760d2c2a6809d10f1008e2598625330600b42bd80db00ea1b7c0114075b30612cc2bd951b0b69000e001879f005a033400a84b32d72194c2614023868e0df49b84015802a) (ReplayFast.packedGroup 6 0x22f400c806f0006003410f8223239a0024025804721e239fc485942107b22404296832e803301b40018009009664b4878400b80f2002c001804c8017000c090802f003602c4006842d086610e403c918b002a006486b8e8b1d1e0374989910d114a26f445e806d00160024aaf853707b2008c9504019824200bc00d801928ed006e03c8fb30006442c02f8870803322944de812c802b001400a80791f7100560018005002a017c88c4015800600143e54011800644542fb910c800f1ce401686230a9215ba002c0070352000c00c808f000a20f4003881f00020334257810b06e6470400a8011001a006c454891f003a43640b482832b560e1c02a856301b605f41d2401d8002004400d88a72326006400287df2f3500460068015000e00040908019002243640ae80c7001d00460018015000a001c41e8001019a207c2578373103a1e048eb810b11d20044397801d23b600fc43940118006003400380050002006409080110fbe43ac00788a912c213748a6401d800600640068015000a001c41e8001019a207c2578373103a1e048eb810b0e5e11ec8ed86cf2dd608743a690ec80370064a3c8120802b00640008121001a00542ea960e802b000c00a8005000e20f4000881f00220064047908f0e5e01da00ac003000a20f4003881f002a0002008c0030032023c003883d0d1a00440068473027210d403b401180061a34002883d000e207c47480cd024212bc058810b06e6475c40e8781003600442808d5718c64574347401b800e06a2008c007107a048408580b118be35040018007107a0014066881f095e0dcc090868d00ae20743c0810b0e0e140c00888248033000c003800100f2005e00e8024802b12bc09e4007800e0a6c0018015000e001441e80170f1a006a00bc003003e005c00a8007000a20f4a5580011a0a070c04c820300320084014803d2b165bb41c884a90166050a014c00300b6073a010c005107a476c0b291ac803f000c00a8007000a20f43c4801b9a0a206200bc003002a00c441e800500ba019400383e507d20004066802d0192067400b801b037a2d7200dd4ab03fa384c05c4017800a0f4c1f48007016649b200ac007000a21a40018007056a00144098801073a006c41e80150cb6000406684af0e5e393c36e801f049a21cc27f803f0156005c05183f110c1007e0bd8036802b000c0c08007056a001441e801501a6219c0028701002200ca00ac007056a00440028813107a217c03384a9095e00ac38a4011895e048401680cd000a20f43d091db235a005c00a86b32569001e0c4800303020034010800708760bb447b8e7524c600ea003c0030042007c003801100f2016c0148025000a1f7c13f80410086209c0708c928087000c85286bd0ac6019a020c0030c121854852402980b600143ef803b04fe00a430490ac8077000c0404029800609fc85680ad21510086001883d003e00a402d80210c520492014d90500190086001805b107a13fc280800d0c3610ec6a7819d22c2028200fc00300f203340088005107a007c0a3802109fe13dc20b8781007e0fa40148bd68043007c003883d028e008200fc003006220f4002907f000e016c00f849d09f613dc36497a901321f4c01d811d0d1500ee0018005107a5ea40328185000a20f42e5917e803f000c018883d000a41fc0668011000e105c3c0807f003e00fc23d80c90d15007e00180070022016c020883d000a41fc01d80cd082e1e0403f801f006220f434580c91049007e0318825019a007a020c003107a001483f80cd082e1e0403f803100ca0d2c1a4868b0a9a061201ec00300f205d46688bf28077000c0668005107a13fc28184f9016a1b3a01bc02d08f600f472b401f907a007a018c003000a20f43a74021837e003200fc1cd333a02e2008c005107a1f34a0d991118ba000c3d08005107a476c8d68357069e0d541a381650042004403c8063001a1f34c88941b0b2a02ac003801f07e600c413c84a919a2054c2fa80be8063204c25786ff0dd21db200fc83d000a46b41aa91db02ca1e841ab834f068e00840b0401180220a840b04007800a20f400391db235a05941aa834701e200da003c0030302007c1c0818900ae001c01d8030807b000c0288185181e1db201dc72f006700fc4234031800601e410e8031057a00340198f89006a0b9c47b920d221a08ec00240358006443a019c079031200cc01a807925a23eda01ac1891fc642bc21d947904fe0b92019c079006610ec17588f71cea51e47da403380f200143ef843b05d623dc90681352e6900c60018005107a0194003801f070200fc066837f06920d2c0c4805700621aa433084f9082e1d54345818503d2059a018c003107a001483f8065007e061c36285030205007e0c48057000e03c410782110002000c1ae835506a20d6c002883d003e0a8c1ee806520fe4b143c0803f22ca00ae006843b0a0600fc6a388c31a7d007e001800506ba0d541a880cd00c2032c03c835b107a066cadc978520fe026401f9165001a140c5f9843b00d200f2003c83d06f203240788188800b20f400380410192042c0028379033a03440c4808701e1001e0038000802f1d8c0b28082800f001441e800d0876001c00b8b95001a10ec6a08007800e001441e85030a0234fc6a2884b1a861afc0a34007806604840668005107a))) (q (ReplayFast.packedGroup 4 0xc45934019801e003406a93dd0015003e00c800f01aa006c01d80148003027c00040038006009200bc01700d500f60978000807703740004039802e06da01bc00303050026004960e8067002497a4031800605e2017c4ff0001001600290fa805b000c885402b80060014888402980120ba2013c00905d9008e00190f08043000c845401f8e72000200ec47b0001006e0028fb88023188c000400f800a00040018019278e65640c1800d222243c400d910b025a225c73a800f0021006e0028001002e000c888847b00a255c40c280670dc2006c28c80e70fae162200dc001002e12bc03386e1270a161432c80e2800f000400b8549008a001a00cc00300120064054910c8033009c0004017805a0002004c0030012060200ac003002d001e23d81870cfe0614028802d0a8a1ff4003400b80063eba004c003002a0034219803b001201d400c800b0023037486b400b8006001401d8121005e51dc4539193114a22f44de800b0022002403c800d00ea006409285f5231614aca768cc900721bb42ce40198006013a008c003002a048403c800b001201d407b918b0e7210a42a08b2709fe06bc008817d02ea2ce44068097029e4dc2004c009001611ec09080150e72561a004c003001a00ec1438121005e024c45289bd00f2462c21c8433085a) (q (ReplayFast.packedGroup 3 0x3c0048fb11f563edc2b285f70da61314573802f1579000606a8011000206340058003001e00247b68fab0bd63edc046856b08b2131c01986d30469000629d8003001e002400580011f563edc7b684591e66131c369842a8007000c006400781aa006a001c00f000e234c73a929311aa26f400180d5025a3eca001c00f000e234c73a929301aa05ec001801a8017656400440078012056c0198008800700740c3867f030a000c00380148013035400c80230056003401b800f001618ac9498287005a22a400e8051003e48d40c38185006a19fc0098009004e00a431f8021043a0af401e86cf02ce00e4038801703fe) (ReplayFast.packedGroup 1 0xc48003000e0004004937f0009001e003800180b60004001800d001e002c315929321ea592c889400b81aa000c24b4001803e000406a800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41257 : (runProg 6 (evenMask 217) (s41257,get4 s41257 0) p41257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s41257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3193,Z7112,(R u1 Z3 1)⟩,⟨Z933,Z4144,Z933,Z933⟩,⟨(R u27 Z1554 27),Z5158,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2441 44),Z6066,(R u44 Z2441 44),(R u44 Z2441 44)⟩⟩,⟨⟨(R u72 Z185 72),Z3313,(R (R Z7512 u34 34) u98 98),(R u72 Z185 72)⟩,⟨Z1108,Z4448,Z1108,Z1108⟩,⟨Z1863,Z5387,Z1863,Z1863⟩,⟨Z2636,(R (R Z6536 u34 34) u98 98),Z2636,Z2636⟩⟩,⟨⟨(R u91 Z544 91),Z3563,(R (R Z7744 u34 34) u98 98),(R u91 Z544 91)⟩,⟨(R u72 Z1237 72),Z4704,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u72 Z2056 72),Z5552,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2790,(R (R Z6769 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u16 Z726 16),Z3811,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1429 91),(R Z5021 u12 12),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),(R (R Z5770 u36 36) u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),Z6948,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3210,Z7147,(R u65 Z26 65)⟩,⟨Z1000,(R Z4240 u56 56),Z1000,Z1000⟩,⟨(R u91 Z1592 91),Z5197,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2464,Z6100,Z2464,Z2464⟩⟩,⟨⟨Z300,Z3372,Z7543,Z300⟩,⟨(R u85 Z1129 85),Z4520,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1895 101),(R Z5433 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2675,(R (R Z6557 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨Z621,Z3604,(R (R (R Z7766 u34 34) u98 98) u119 119),Z621⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4913 u12 12),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,(R Z5634 u56 56),Z2117,Z2117⟩,⟨Z2824,(R (R Z6839 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R Z771 u80 80),Z3854,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1502,(R (R Z5053 u12 12) u56 56),Z1502,Z1502⟩,⟨Z2358,(R Z5798 u56 56),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6982 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3267,Z7344,(R (R Z87 u74 74) u98 98)⟩,⟨Z1022,Z4308,Z1022,Z1022⟩,⟨Z1641,(R Z5309 u56 56),Z1641,Z1641⟩,⟨Z2542,Z6282,Z2542,Z2542⟩⟩,⟨⟨(R u72 Z385 72),Z3418,(R (R (R Z7650 u34 34) u98 98) u119 119),(R u72 Z385 72)⟩,⟨Z1155,(R Z4580 u36 36),Z1155,Z1155⟩,⟨(R u37 Z1961 37),(R Z5471 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2692,Z6626,Z2692,Z2692⟩⟩,⟨⟨(R Z669 u69 69),Z3670,Z7807,(R Z669 u69 69)⟩,⟨(R u27 Z1364 27),(R Z4943 u12 12),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2188,(R (R Z5713 u36 36) u56 56),Z2188,Z2188⟩,⟨(R Z2906 u119 119),Z6870,(R Z2906 u119 119),(R Z2906 u119 119)⟩⟩,⟨⟨(R u65 Z859 65),Z3882,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1518,Z5091,Z1518,Z1518⟩,⟨Z2382,(R Z5865 u56 56),Z2382,Z2382⟩,⟨(R u57 Z3106 57),(R Z7007 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3297,(R Z7368 u119 119),(R u65 Z126 65)⟩,⟨Z1041,Z4368,Z1041,Z1041⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5366,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2588 u98 98),(R (R Z6455 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3493,(R (R Z7696 u34 34) u98 98),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1206,Z4640,Z1206,Z1206⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5509,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6721 u34 34) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u16 Z687 16),Z3750,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1393 91),(R Z4993 u12 12),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),(R Z5747 u56 56),(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨(R u121 Z2939 121),Z6896,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z908,(R Z4080 u12 12),Z908,Z908⟩,⟨Z1537,Z5127,Z1537,Z1537⟩,⟨Z2420,Z6014,Z2420,Z2420⟩,⟨Z3160,Z7033,Z3160,Z3160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3197,Z7124,(R u1 Z9 1)⟩,⟨(R u27 Z941 27),Z4164,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1564 27),Z5172,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u16 Z2445 16),Z6072,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3317,(R (R Z7523 u34 34) u98 98),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1112,Z4464,Z1112,Z1112⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5399 u56 56),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2645 u119 119),(R (R Z6540 u34 34) u98 98),(R Z2645 u119 119),(R Z2645 u119 119)⟩⟩,⟨⟨(R u91 Z554 91),Z3570,(R (R Z7754 u34 34) u98 98),(R u91 Z554 91)⟩,⟨(R u72 Z1241 72),(R Z4720 u56 56),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u57 Z2067 57),Z5584,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2795,Z6776,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z731 16),Z3817,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R Z1469 u21 21),(R Z5026 u12 12),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2325,(R Z5774 u36 36),Z2325,Z2325⟩,⟨(R u121 Z2977 121),Z6953,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3225,Z7164,(R u65 Z33 65)⟩,⟨Z1005,Z4260,Z1005,Z1005⟩,⟨Z1606,(R Z5218 u56 56),Z1606,Z1606⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6131 u34 34) u98 98),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z323 u8 8),Z3378,(R Z7555 u119 119),(R Z323 u8 8)⟩,⟨Z1133,Z4536,Z1133,Z1133⟩,⟨(R u101 Z1901 101),Z5452,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2680,(R (R (R Z6562 u34 34) u98 98) u119 119),Z2680,Z2680⟩⟩,⟨⟨Z642,Z3619,Z7771,Z642⟩,⟨Z1307,(R Z4918 u12 12),Z1307,Z1307⟩,⟨(R u44 Z2129 44),Z5656,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2830 u56 56),(R (R Z6844 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z775 u80 80),Z3861,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1506,Z5066,Z1506,Z1506⟩,⟨Z2367,Z5840,Z2367,Z2367⟩,⟨(R u44 Z3066 44),(R Z6990 u119 119),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3274,(R Z7351 u119 119),(R u1 Z91 1)⟩,⟨Z1028,Z4324,Z1028,Z1028⟩,⟨Z1650,Z5329,Z1650,Z1650⟩,⟨Z2559,(R (R Z6362 u34 34) u98 98),Z2559,Z2559⟩⟩,⟨⟨(R u72 Z392 72),Z3445,Z7673,(R u72 Z392 72)⟩,⟨(R Z1169 u21 21),Z4596,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1971 37),Z5479,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2696,(R Z6666 u119 119),Z2696,Z2696⟩⟩,⟨⟨(R u16 Z673 16),Z3692,Z7833,(R u16 Z673 16)⟩,⟨(R u91 Z1380 91),(R (R Z4948 u12 12) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2214,Z5718,Z2214,Z2214⟩,⟨(R Z2910 u119 119),(R Z6876 u119 119),(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3891,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1524,Z5100,Z1524,Z1524⟩,⟨Z2392,Z5872,Z2392,Z2392⟩,⟨(R u57 Z3117 57),Z7012,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z139,Z3301,Z7376,Z139⟩,⟨(R u85 Z1075 85),Z4400,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R Z1787 u36 36),Z5372,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2592 u98 98),(R Z6486 u119 119),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u65 Z450 65),Z3512,(R Z7703 u119 119),(R u65 Z450 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4659 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5521,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2758,Z6726,Z2758,Z2758⟩⟩,⟨⟨Z691,Z3757,Z691,Z691⟩,⟨(R u27 Z1398 27),(R (R Z5002 u12 12) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2284 37),Z5751,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2943 121),Z6918,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z918,(R Z4092 u12 12),Z918,Z918⟩,⟨Z1541,Z5139,Z1541,Z1541⟩,⟨Z2427,Z6030,Z2427,Z2427⟩,⟨Z3174,Z7056,Z3174,Z3174⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3201,(R (R Z7132 u34 34) u98 98),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z4180,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1571 27),Z5176,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2449,Z6086,Z2449,Z2449⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3339,(R (R Z7528 u34 34) u98 98),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1117 u21 21),Z4488,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1881 37),(R Z5404 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2651,(R (R Z6548 u34 34) u98 98),Z2651,Z2651⟩⟩,⟨⟨Z560,Z3577,(R (R Z7758 u34 34) u98 98),Z560⟩,⟨Z1245,(R Z4904 u12 12),Z1245,Z1245⟩,⟨Z2086,Z5601,Z2086,Z2086⟩,⟨Z2800,(R (R Z6796 u34 34) u98 98),Z2800,Z2800⟩⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,⟨(R u85 Z1481 85),(R Z5033 u12 12),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2342,(R (R Z5779 u36 36) u56 56),Z2342,Z2342⟩,⟨(R u121 Z2981 121),Z6971,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3247,Z7312,(R u10 (R u1 Z37 1) 10)⟩,⟨Z1011,(R Z4276 u36 36),Z1011,Z1011⟩,⟨(R u16 Z1618 16),Z5265,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u57 Z2490 57),Z6158,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u72 Z332 72),Z3385,(R (R Z7633 u34 34) u98 98),(R u72 Z332 72)⟩,⟨Z1137,Z4552,Z1137,Z1137⟩,⟨(R u101 Z1935 101),(R Z5460 u56 56),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2684,Z6580,Z2684,Z2684⟩⟩,⟨⟨Z648,Z3645,Z7782,Z648⟩,⟨Z1344,(R Z4926 u12 12),Z1344,Z1344⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5662,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2898,Z6848,Z2898,Z2898⟩⟩,⟨⟨(R u16 Z793 16),Z3868,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1510,Z5077,Z1510,Z1510⟩,⟨Z2373,(R Z5849 u56 56),Z2373,Z2373⟩,⟨Z3089,(R (R Z6996 u34 34) u98 98),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3283,(R (R Z7357 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z1033,Z4344,Z1033,Z1033⟩,⟨(R Z1656 u80 80),Z5338,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2567 u34 34),Z6370,(R Z2567 u34 34),(R Z2567 u34 34)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3469,(R Z7680 u119 119),(R (R u72 Z401 72) u80 80)⟩,⟨(R u85 Z1176 85),Z4612,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1985 101),Z5492,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2700,(R Z6694 u119 119),Z2700,Z2700⟩⟩,⟨⟨(R u10 Z677 10),Z3724,(R Z7846 u119 119),(R u10 Z677 10)⟩,⟨(R u91 Z1384 91),(R Z4957 u12 12),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2221 u108 108),Z5735,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2930 121),Z6885,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z896,Z3946,Z896,Z896⟩,⟨Z1529,(R Z5111 u56 56),Z1529,Z1529⟩,⟨Z2403,Z5974,Z2403,Z2403⟩,⟨(R u121 Z3137 121),Z7022,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3305,(R Z7395 u119 119),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4416,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1812,(R Z5377 u36 36),Z1812,Z1812⟩,⟨Z2600,(R (R Z6496 u34 34) u98 98),Z2600,Z2600⟩⟩,⟨⟨(R (R u10 Z481 10) u12 12),Z3539,(R (R Z7735 u34 34) u98 98),(R (R u10 Z481 10) u12 12)⟩,⟨Z1229,Z4672,Z1229,Z1229⟩,⟨Z2045,Z5537,Z2045,Z2045⟩,⟨(R (R Z2776 u38 38) u56 56),Z6730,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z717,Z3783,Z717,Z717⟩,⟨(R u91 Z1421 91),(R (R Z5012 u12 12) u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2291 37),(R (R Z5757 u36 36) u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),Z6924,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z924,(R (R Z4108 u12 12) u56 56),Z924,Z924⟩,⟨Z1545,Z5146,Z1545,Z1545⟩,⟨Z2432,Z6053,Z2432,Z2432⟩,⟨Z3180,(R (R Z7085 u34 34) u98 98),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3205,(R (R Z7136 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u91 Z982 91),Z4212,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1585 91),(R Z5187 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6094 u119 119),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u72 Z287 72),Z3353,Z7534,(R u72 Z287 72)⟩,⟨(R u85 Z1125 85),Z4504,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1890 101),(R Z5421 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6553 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3596,(R (R Z7762 u34 34) u98 98),(R (R Z615 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4908 u12 12),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),(R Z5608 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2804,Z6821,Z2804,Z2804⟩⟩,⟨⟨Z764,Z3833,Z764,Z764⟩,⟨(R u85 Z1493 85),(R (R Z5043 u12 12) u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2351 u38 38),(R (R Z5784 u36 36) u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6977,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z3262 u119 119),Z7339,(R u10 (R u1 Z43 1) 10)⟩,⟨Z1015,Z4292,Z1015,Z1015⟩,⟨(R u16 Z1623 16),(R Z5276 u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u121 Z2525 121),(R (R Z6254 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z352 u69 69),Z3412,(R (R Z7646 u34 34) u98 98),(R Z352 u69 69)⟩,⟨Z1141,(R Z4568 u36 36),Z1141,Z1141⟩,⟨(R Z1957 u98 98),(R Z5464 u36 36),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2688,Z6600,Z2688,Z2688⟩⟩,⟨⟨Z660,Z3661,(R Z7789 u119 119),Z660⟩,⟨Z1355,(R (R Z4933 u12 12) u56 56),Z1355,Z1355⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5696,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2902,Z6858,Z2902,Z2902⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z3877,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1514,(R Z5084 u56 56),Z1514,Z1514⟩,⟨Z2378,(R Z5858 u56 56),Z2378,Z2378⟩,⟨(R Z3101 u108 108),(R (R Z7000 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3292,(R (R Z7361 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z1037,(R Z4355 u56 56),Z1037,Z1037⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5350,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2578,(R Z6394 u119 119),Z2578,Z2578⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3473,(R (R Z7692 u34 34) u98 98),(R (R u72 Z405 72) u80 80)⟩,⟨(R Z1199 u119 119),Z4624,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1997 101),Z5496,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u37 Z2714 37),Z6706,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z3745,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u91 Z1389 91),(R Z4970 u12 12),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2235 44),Z5741,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2934 121),(R (R Z6891 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z904,(R Z4064 u12 12),Z904,Z904⟩,⟨Z1533,Z5118,Z1533,Z1533⟩,⟨Z2414,(R (R Z5991 u34 34) u98 98),Z2414,Z2414⟩,⟨(R u121 Z3144 121),Z7027,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3309,Z7503,(R u72 Z173 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4432 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1817,(R Z5381 u36 36),Z1817,Z1817⟩,⟨Z2616,(R Z6526 u119 119),Z2616,Z2616⟩⟩,⟨⟨(R (R u10 Z485 10) u12 12),Z3547,(R (R (R Z7739 u34 34) u98 98) u119 119),(R (R u10 Z485 10) u12 12)⟩,⟨(R u72 Z1233 72),Z4688,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u72 Z2052 72),(R Z5546 u36 36),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2780,Z6739,Z2780,Z2780⟩⟩,⟨⟨(R Z721 u80 80),Z3795,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1425 91),(R (R (R Z5017 u12 12) u36 36) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2307 101),(R Z5761 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2951 57),Z6929,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z929,Z4124,Z929,Z929⟩,⟨Z1550,(R Z5150 u36 36),Z1550,Z1550⟩,⟨Z2437,(R (R Z6061 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3186,Z7094,Z3186,Z3186⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3194,Z7114,(R u1 Z5 1)⟩,⟨Z934,Z4148,Z934,Z934⟩,⟨(R u27 Z1558 27),(R Z5161 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6069,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R u72 Z186 72),Z3314,Z7513,(R u72 Z186 72)⟩,⟨Z1109,Z4452,Z1109,Z1109⟩,⟨(R (R Z1865 u98 98) u108 108),Z5390,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2641 u119 119),(R (R Z6537 u34 34) u98 98),(R Z2641 u119 119),(R Z2641 u119 119)⟩⟩,⟨⟨(R u91 Z546 91),Z3564,(R (R Z7745 u34 34) u98 98),(R u91 Z546 91)⟩,⟨Z1238,Z4708,Z1238,Z1238⟩,⟨(R u72 Z2057 72),(R Z5568 u56 56),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2792,Z6771,Z2792,Z2792⟩⟩,⟨⟨(R u16 Z727 16),Z3813,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1430 91),(R Z5022 u12 12),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2317 101),(R Z5771 u36 36),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2974 121),(R (R Z6949 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3211,Z7148,(R u65 Z27 65)⟩,⟨Z1001,Z4244,Z1001,Z1001⟩,⟨(R u91 Z1596 91),(R Z5198 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2469,Z6126,Z2469,Z2469⟩⟩,⟨⟨Z320,Z3373,Z7545,Z320⟩,⟨(R u85 Z1130 85),Z4524,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1896 101),(R Z5439 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2676,(R (R Z6558 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨Z634,Z3613,(R (R Z7767 u34 34) u98 98),Z634⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4914 u12 12),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2118 44),Z5636,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2827 u56 56),(R (R Z6840 u34 34) u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z772 u80 80),Z3858,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1503,Z5062,Z1503,Z1503⟩,⟨Z2361,(R Z5819 u56 56),Z2361,Z2361⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6983,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3268,Z7347,Z88⟩,⟨Z1025,Z4312,Z1025,Z1025⟩,⟨Z1643,(R Z5317 u36 36),Z1643,Z1643⟩,⟨Z2548,Z6354,Z2548,Z2548⟩⟩,⟨⟨(R u72 Z386 72),Z3420,(R (R Z7651 u34 34) u98 98),(R u72 Z386 72)⟩,⟨Z1157,(R Z4584 u36 36),Z1157,Z1157⟩,⟨(R u37 Z1962 37),(R Z5472 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2693,Z6628,Z2693,Z2693⟩⟩,⟨⟨(R Z670 u69 69),Z3689,(R Z7810 u119 119),(R Z670 u69 69)⟩,⟨(R u27 Z1377 27),(R Z4944 u12 12),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2196,(R Z5714 u36 36),Z2196,Z2196⟩,⟨(R Z2907 u119 119),Z6871,(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3883,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1519,Z5093,Z1519,Z1519⟩,⟨Z2385,(R Z5869 u56 56),Z2385,Z2385⟩,⟨(R u57 Z3110 57),Z7008,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3298,Z7371,(R u65 Z127 65)⟩,⟨(R u85 Z1070 85),Z4372,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5369 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2589,(R (R Z6456 u34 34) u98 98),Z2589,Z2589⟩⟩,⟨⟨(R u1 Z424 1),Z3495,Z7697,(R u1 Z424 1)⟩,⟨Z1212,Z4652,Z1212,Z1212⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5510,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6722,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 Z688 10),Z3752,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1394,(R Z4994 u12 12),Z1394,Z1394⟩,⟨Z2276,(R Z5748 u56 56),Z2276,Z2276⟩,⟨(R u121 Z2940 121),Z6897,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z909,(R (R Z4081 u12 12) u36 36),Z909,Z909⟩,⟨Z1538,(R Z5134 u56 56),Z1538,Z1538⟩,⟨Z2421,Z6016,Z2421,Z2421⟩,⟨Z3166,(R Z7034 u119 119),Z3166,Z3166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3198,(R (R Z7128 u34 34) u98 98),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),Z4168,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1565 27),Z5173,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2446 44),Z6081,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3319,(R (R Z7525 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1113,Z4468,Z1113,Z1113⟩,⟨(R (R Z1870 u98 98) u108 108),Z5400,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2646 u119 119),(R (R Z6545 u34 34) u98 98),(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u91 Z555 91),Z3572,(R (R Z7755 u34 34) u98 98),(R u91 Z555 91)⟩,⟨Z1242,Z4724,Z1242,Z1242⟩,⟨(R u57 Z2070 57),Z5587,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2796,(R Z6777 u119 119),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z732 16),Z3818,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1470,(R Z5027 u12 12),Z1470,Z1470⟩,⟨Z2329,(R (R Z5775 u36 36) u56 56),Z2329,Z2329⟩,⟨(R u121 Z2978 121),Z6954,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3233,(R Z7165 u119 119),(R (R u65 Z34 65) u69 69)⟩,⟨Z1008,Z4264,Z1008,Z1008⟩,⟨Z1608,Z5221,Z1608,Z1608⟩,⟨(R Z2485 u80 80),(R (R Z6132 u34 34) u98 98),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z324 u8 8),Z3380,Z7558,(R Z324 u8 8)⟩,⟨Z1134,(R Z4540 u56 56),Z1134,Z1134⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5454 u36 36),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2681,(R (R (R Z6564 u34 34) u98 98) u119 119),Z2681,Z2681⟩⟩,⟨⟨Z643,Z3620,Z7773,Z643⟩,⟨(R u10 Z1321 10),(R Z4920 u12 12),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5659 u56 56),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R Z2831 u56 56),(R (R Z6845 u34 34) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u16 Z780 16),Z3862,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1507,(R Z5069 u56 56),Z1507,Z1507⟩,⟨Z2368,Z5841,Z2368,Z2368⟩,⟨(R u44 Z3069 44),(R (R Z6992 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3276,(R (R Z7353 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1029,Z4328,Z1029,Z1029⟩,⟨(R Z1653 u80 80),(R Z5330 u36 36),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2562 u34 34),(R (R Z6363 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩⟩,⟨⟨(R u72 Z395 72),Z3446,Z7674,(R u72 Z395 72)⟩,⟨(R Z1170 u21 21),Z4600,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1972 37),Z5481,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2697,Z6678,Z2697,Z2697⟩⟩,⟨⟨(R u16 Z674 16),Z3694,Z7836,(R u16 Z674 16)⟩,⟨(R u91 Z1381 91),(R Z4949 u12 12),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2217 u108 108),(R Z5721 u56 56),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2911,Z6877,Z2911,Z2911⟩⟩,⟨⟨Z883,Z3914,Z883,Z883⟩,⟨Z1526,Z5101,Z1526,Z1526⟩,⟨Z2394,Z5954,Z2394,Z2394⟩,⟨(R u57 Z3118 57),Z7013,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z141,Z3302,(R Z7386 u119 119),Z141⟩,⟨(R u85 Z1077 85),Z4404,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1788 u36 36),(R Z5373 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2593 u98 98),(R (R Z6493 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R Z455 u74 74),Z3515,Z7719,(R Z455 u74 74)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4660 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5529,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2762,Z6727,Z2762,Z2762⟩⟩,⟨⟨Z705,Z3775,Z705,Z705⟩,⟨(R u27 Z1399 27),(R Z5003 u12 12),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z5752,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2944 121),Z6921,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z920,(R Z4096 u12 12),Z920,Z920⟩,⟨Z1542,Z5141,Z1542,Z1542⟩,⟨Z2428,Z6032,Z2428,Z2428⟩,⟨Z3175,(R (R Z7058 u34 34) u98 98),Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3202,(R (R Z7133 u34 34) u98 98),(R u1 Z16 1)⟩,⟨(R u91 Z971 91),Z4184,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1572 27),Z5177,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u16 Z2450 16),Z6088,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3341,(R (R (R Z7529 u34 34) u98 98) u119 119),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1122 85),Z4492,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1885 37),(R Z5414 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2656,(R (R Z6549 u34 34) u98 98),Z2656,Z2656⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z3589,(R (R Z7759 u34 34) u98 98),(R (R Z612 u74 74) u80 80)⟩,⟨(R u72 Z1246 72),(R Z4905 u12 12),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u121 Z2093 121),Z5605,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2801,Z6798,Z2801,Z2801⟩⟩,⟨⟨Z750,Z3824,Z750,Z750⟩,⟨(R u85 Z1482 85),(R (R Z5038 u12 12) u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2345,(R Z5780 u36 36),Z2345,Z2345⟩,⟨(R u121 Z2982 121),(R (R Z6972 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3258 u119 119),(R Z7318 u119 119),(R u1 Z38 1)⟩,⟨Z1012,Z4280,Z1012,Z1012⟩,⟨(R u16 Z1620 16),(R Z5269 u36 36),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u57 Z2497 57),Z6166,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u72 Z334 72),Z3386,Z7640,(R u72 Z334 72)⟩,⟨Z1138,(R Z4556 u36 36),Z1138,Z1138⟩,⟨(R u101 Z1939 101),Z5461,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2685,Z6586,Z2685,Z2685⟩⟩,⟨⟨Z650,Z3647,Z7783,Z650⟩,⟨Z1348,(R (R Z4927 u12 12) u36 36),Z1348,Z1348⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5671 u36 36),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2899,Z6851,Z2899,Z2899⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z3873,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1511,(R Z5078 u36 36),Z1511,Z1511⟩,⟨Z2374,Z5850,Z2374,Z2374⟩,⟨Z3096,(R (R Z6997 u34 34) u98 98),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3288 u56 56),(R (R Z7358 u34 34) u98 98),(R u1 Z103 1)⟩,⟨Z1034,Z4348,Z1034,Z1034⟩,⟨(R Z1657 u80 80),Z5340,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2568,Z6378,Z2568,Z2568⟩⟩,⟨⟨(R u72 Z402 72),Z3470,(R (R Z7688 u34 34) u98 98),(R u72 Z402 72)⟩,⟨(R u85 Z1177 85),Z4616,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1986 101),Z5493,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u37 Z2703 37),Z6698,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u10 Z678 10),Z3727,(R Z7848 u119 119),(R u10 Z678 10)⟩,⟨(R u91 Z1385 91),(R Z4959 u12 12),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2224 44),Z5736,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2931 121),Z6887,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z898,(R Z4052 u12 12),Z898,Z898⟩,⟨Z1530,Z5115,Z1530,Z1530⟩,⟨Z2404,Z5986,Z2404,Z2404⟩,⟨(R u121 Z3138 121),Z7023,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3306,(R Z7397 u119 119),(R (R Z165 u12 12) u36 36)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4420,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1813,(R (R Z5378 u36 36) u56 56),Z1813,Z1813⟩,⟨Z2604,Z6510,Z2604,Z2604⟩⟩,⟨⟨(R (R u10 Z482 10) u12 12),Z3540,(R (R Z7736 u34 34) u98 98),(R (R u10 Z482 10) u12 12)⟩,⟨(R u72 Z1230 72),Z4676,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u72 Z2046 72),Z5540,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6732,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z3784,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u91 Z1422 91),(R (R Z5013 u12 12) u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2294 37),(R Z5758 u36 36),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2948 57),Z6926,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z925,(R Z4112 u12 12),Z925,Z925⟩,⟨Z1546,Z5147,Z1546,Z1546⟩,⟨Z2434,Z6055,Z2434,Z2434⟩,⟨Z3181,Z7086,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3206,Z7142,(R u65 Z22 65)⟩,⟨Z985,(R Z4216 u36 36),Z985,Z985⟩,⟨(R u91 Z1586 91),Z5190,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6095 u119 119),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R u72 Z288 72),Z3355,(R Z7537 u119 119),(R u72 Z288 72)⟩,⟨(R u85 Z1126 85),Z4508,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1891 101),Z5425,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6554 u34 34) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3599,(R (R Z7763 u34 34) u98 98),(R (R Z616 u80 80) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4910 u12 12),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),(R Z5610 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2805,Z6826,Z2805,Z2805⟩⟩,⟨⟨Z765,Z3835,Z765,Z765⟩,⟨Z1496,(R (R Z5047 u12 12) u56 56),Z1496,Z1496⟩,⟨(R Z2353 u38 38),(R (R Z5785 u36 36) u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6978,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3263 u119 119),Z7340,(R u65 Z62 65)⟩,⟨Z1016,Z4296,Z1016,Z1016⟩,⟨(R u16 Z1626 16),Z5292,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u121 Z2529 121),(R (R Z6256 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z380 72),Z3413,(R (R Z7647 u34 34) u98 98),(R u72 Z380 72)⟩,⟨Z1147,(R Z4572 u36 36),Z1147,Z1147⟩,⟨Z1958,(R Z5467 u36 36),Z1958,Z1958⟩,⟨Z2689,Z6612,Z2689,Z2689⟩⟩,⟨⟨(R Z665 u69 69),Z3663,(R Z7794 u119 119),(R Z665 u69 69)⟩,⟨(R Z1356 u74 74),(R Z4935 u12 12),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2170,(R Z5708 u36 36),Z2170,Z2170⟩,⟨Z2903,Z6859,Z2903,Z2903⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z3879,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨Z1515,Z5088,Z1515,Z1515⟩,⟨Z2379,Z5860,Z2379,Z2379⟩,⟨(R Z3102 u108 108),Z7001,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3293,Z7362,(R u65 Z117 65)⟩,⟨Z1038,(R Z4356 u56 56),Z1038,Z1038⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5352,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2580,Z6398,Z2580,Z2580⟩⟩,⟨⟨Z406,Z3475,(R (R Z7693 u34 34) u98 98),Z406⟩,⟨Z1201,Z4628,Z1201,Z1201⟩,⟨(R u101 Z1999 101),Z5498,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2722 u21 21),(R Z6710 u119 119),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z3746,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u91 Z1390 91),(R Z4980 u12 12),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),(R Z5743 u56 56),(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨(R u121 Z2935 121),Z6892,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z905,(R Z4068 u12 12),Z905,Z905⟩,⟨Z1534,Z5120,Z1534,Z1534⟩,⟨Z2415,(R (R Z5992 u34 34) u98 98),Z2415,Z2415⟩,⟨(R u121 Z3150 121),Z7028,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3310,Z7504,(R u72 Z178 72)⟩,⟨Z1095,Z4436,Z1095,Z1095⟩,⟨Z1850,Z5382,Z1850,Z1850⟩,⟨Z2618,(R (R Z6533 u34 34) u98 98),Z2618,Z2618⟩⟩,⟨⟨Z512,Z3548,(R (R Z7740 u34 34) u98 98),Z512⟩,⟨Z1234,Z4692,Z1234,Z1234⟩,⟨(R u72 Z2053 72),(R (R Z5547 u36 36) u56 56),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2781,Z6740,Z2781,Z2781⟩⟩,⟨⟨(R Z722 u74 74),Z3799,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1426 91),(R (R Z5018 u12 12) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),(R Z5763 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),(R Z6930 u119 119),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z930,Z4128,Z930,Z930⟩,⟨Z1551,(R (R Z5153 u36 36) u56 56),Z1551,Z1551⟩,⟨Z2438,(R (R Z6062 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3187,(R (R Z7108 u34 34) u98 98),Z3187,Z3187⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3195,(R (R Z7118 u34 34) u98 98),(R u1 Z6 1)⟩,⟨Z935,(R Z4152 u36 36),Z935,Z935⟩,⟨(R u27 Z1559 27),Z5165,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2443,Z6070,Z2443,Z2443⟩⟩,⟨⟨Z187,Z3315,Z7519,Z187⟩,⟨Z1110,(R Z4456 u56 56),Z1110,Z1110⟩,⟨(R (R Z1866 u98 98) u108 108),Z5394,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R Z2642 u119 119),(R (R Z6538 u34 34) u98 98),(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨(R u91 Z548 91),Z3566,(R (R (R Z7746 u34 34) u98 98) u119 119),(R u91 Z548 91)⟩,⟨(R u72 Z1239 72),(R Z4712 u56 56),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2058,Z5578,Z2058,Z2058⟩,⟨Z2793,Z6774,Z2793,Z2793⟩⟩,⟨⟨(R u16 Z728 16),Z3814,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1446,(R Z5023 u12 12),Z1446,Z1446⟩,⟨(R u101 Z2320 101),(R Z5772 u36 36),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2975 121),Z6950,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3213,Z7159,(R u65 Z31 65)⟩,⟨Z1002,Z4248,Z1002,Z1002⟩,⟨(R u91 Z1597 91),Z5214,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2475,(R (R Z6129 u34 34) u98 98),Z2475,Z2475⟩⟩,⟨⟨(R Z321 u8 8),Z3375,Z7552,(R Z321 u8 8)⟩,⟨(R u85 Z1131 85),Z4528,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1898 101),Z5441,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2678,(R (R Z6559 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z639,Z3614,(R (R (R Z7768 u34 34) u98 98) u119 119),Z639⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4915 u12 12),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R u10 Z2121 10) 44),(R Z5639 u56 56),(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R Z2828 u56 56),(R (R Z6842 u34 34) u98 98),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R Z773 u80 80),Z3859,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1504,Z5064,Z1504,Z1504⟩,⟨Z2362,(R Z5828 u56 56),Z2362,Z2362⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6986,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3270,Z7349,(R u1 Z89 1)⟩,⟨Z1026,Z4316,Z1026,Z1026⟩,⟨Z1645,Z5321,Z1645,Z1645⟩,⟨Z2552,Z6358,Z2552,Z2552⟩⟩,⟨⟨(R u72 Z389 72),Z3441,(R Z7658 u119 119),(R u72 Z389 72)⟩,⟨Z1158,(R Z4588 u36 36),Z1158,Z1158⟩,⟨(R u37 Z1969 37),Z5474,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2694,Z6654,Z2694,Z2694⟩⟩,⟨⟨Z671,Z3690,Z7811,Z671⟩,⟨(R u91 Z1378 91),(R Z4945 u12 12),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,(R Z5715 u36 36),Z2207,Z2207⟩,⟨(R Z2908 u119 119),(R Z6872 u119 119),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R u65 Z866 65),Z3884,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1521,Z5095,Z1521,Z1521⟩,⟨Z2388,(R Z5870 u56 56),Z2388,Z2388⟩,⟨(R u57 Z3111 57),Z7010,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3299,Z7372,(R u65 Z129 65)⟩,⟨(R u85 Z1072 85),Z4380,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1765,Z5370,Z1765,Z1765⟩,⟨(R Z2590 u98 98),Z6464,(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u65 Z443 65),Z3508,Z7700,(R u65 Z443 65)⟩,⟨(R Z1222 u8 8),Z4656,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5518,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6723,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 Z689 10),Z3754,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1395 27),(R Z4995 u12 12),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2278 37),(R Z5749 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2941 121),Z6898,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z910,(R (R Z4084 u12 12) u36 36),Z910,Z910⟩,⟨Z1539,Z5136,Z1539,Z1539⟩,⟨Z2424,Z6018,Z2424,Z2424⟩,⟨Z3172,Z7035,Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3199,(R (R Z7129 u34 34) u98 98),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),Z4172,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1566 27),(R Z5174 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2447 44),Z6082,(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3326,(R (R Z7526 u34 34) u98 98),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,Z4472,Z1114,Z1114⟩,⟨(R u37 Z1879 37),Z5401,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2647,(R (R Z6546 u34 34) u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z557 91),Z3574,(R (R Z7756 u34 34) u98 98),(R u91 Z557 91)⟩,⟨(R u72 Z1243 72),Z4728,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u57 Z2076 57),Z5591,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2797,Z6794,Z2797,Z2797⟩⟩,⟨⟨(R u16 Z733 16),Z3820,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R Z1473 u21 21),(R Z5028 u12 12),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2339,(R Z5776 u36 36),Z2339,Z2339⟩,⟨(R u121 Z2979 121),Z6956,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨Z35,Z3234,Z7166,Z35⟩,⟨Z1009,Z4268,Z1009,Z1009⟩,⟨(R u16 Z1614 16),Z5261,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6138,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z326,Z3382,(R Z7559 u119 119),Z326⟩,⟨Z1135,Z4544,Z1135,Z1135⟩,⟨(R u101 Z1933 101),Z5457,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2682,(R (R Z6566 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z645,Z3642,(R Z7774 u119 119),Z645⟩,⟨(R u10 Z1324 10),(R Z4921 u12 12),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u10 Z2136 10),Z5660,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z2896,(R (R (R Z6846 u34 34) u98 98) u119 119),Z2896,Z2896⟩⟩,⟨⟨(R u16 Z781 16),Z3864,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1508,Z5072,Z1508,Z1508⟩,⟨Z2369,(R Z5847 u56 56),Z2369,Z2369⟩,⟨(R u44 Z3072 44),(R (R Z6993 u34 34) u98 98),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3277,(R (R Z7354 u34 34) u98 98),(R u1 Z99 1)⟩,⟨Z1030,(R Z4332 u36 36),Z1030,Z1030⟩,⟨Z1654,Z5334,Z1654,Z1654⟩,⟨(R Z2564 u34 34),(R (R Z6364 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩⟩,⟨⟨(R u72 Z398 72),Z3449,Z7675,(R u72 Z398 72)⟩,⟨(R Z1174 u21 21),Z4604,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u37 Z1973 37),Z5487,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2698,(R Z6682 u119 119),Z2698,Z2698⟩⟩,⟨⟨(R u16 Z675 16),Z3696,(R Z7838 u119 119),(R u16 Z675 16)⟩,⟨(R u91 Z1382 91),(R Z4955 u12 12),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2219 u108 108),Z5732,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2916 57),(R Z6881 u119 119),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z887,Z3930,Z887,Z887⟩,⟨Z1527,Z5106,Z1527,Z1527⟩,⟨Z2398,Z5956,Z2398,Z2398⟩,⟨(R u121 Z3132 121),(R Z7014 u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3303,(R Z7390 u119 119),(R (R Z162 u8 8) u12 12)⟩,⟨(R u85 Z1083 85),(R Z4408 u56 56),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1799,(R Z5375 u36 36),Z1799,Z1799⟩,⟨Z2594,(R (R Z6494 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨(R u10 Z478 10),Z3531,(R Z7721 u119 119),(R u10 Z478 10)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4664,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2043,Z5530,Z2043,Z2043⟩,⟨Z2771,Z6728,Z2771,Z2771⟩⟩,⟨⟨Z706,Z3776,Z706,Z706⟩,⟨(R u27 Z1401 27),(R Z5005 u12 12),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2287 37),(R Z5754 u36 36),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2945 121),(R (R Z6922 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z921,(R Z4104 u12 12),Z921,Z921⟩,⟨Z1543,(R Z5144 u56 56),Z1543,Z1543⟩,⟨Z2429,Z6038,Z2429,Z2429⟩,⟨Z3178,Z7060,Z3178,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3203,(R (R Z7134 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R u91 Z977 91),Z4188,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1580 91),(R Z5179 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u16 Z2451 16),Z6090,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3351,(R (R Z7530 u34 34) u98 98),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1123 85),Z4496,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5415,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2662,(R (R Z6550 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z3591,(R (R Z7760 u34 34) u98 98),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u72 Z1247 72),(R Z4906 u12 12),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u121 Z2096 121),Z5606,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2802,Z6803,Z2802,Z2802⟩⟩,⟨⟨Z761,Z3825,Z761,Z761⟩,⟨Z1483,(R Z5039 u12 12),Z1483,Z1483⟩,⟨Z2348,(R Z5782 u36 36),Z2348,Z2348⟩,⟨Z2998,Z6973,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z3259 u119 119),(R (R Z7333 u34 34) u98 98),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1013,Z4284,Z1013,Z1013⟩,⟨Z1621,(R Z5270 u36 36),Z1621,Z1621⟩,⟨(R u121 Z2516 121),Z6238,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u72 Z335 72),Z3388,(R (R Z7643 u34 34) u98 98),(R u72 Z335 72)⟩,⟨Z1139,(R Z4560 u36 36),Z1139,Z1139⟩,⟨(R u101 Z1940 101),Z5462,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2686,Z6590,Z2686,Z2686⟩⟩,⟨⟨Z654,Z3649,(R Z7785 u119 119),Z654⟩,⟨Z1351,(R Z4928 u12 12),Z1351,Z1351⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5689 u56 56),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨Z2900,Z6853,Z2900,Z2900⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z3874,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨Z1512,Z5079,Z1512,Z1512⟩,⟨Z2376,Z5851,Z2376,Z2376⟩,⟨(R Z3099 u108 108),(R (R Z6998 u34 34) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3289 u56 56),(R (R Z7359 u34 34) u98 98),(R u1 Z104 1)⟩,⟨Z1035,Z4352,Z1035,Z1035⟩,⟨(R Z1658 u80 80),Z5341,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2571,Z6381,Z2571,Z2571⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3471,(R (R Z7689 u34 34) u98 98),(R (R u72 Z403 72) u80 80)⟩,⟨(R u85 Z1186 85),Z4620,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1988 101),Z5494,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u37 Z2708 37),(R Z6702 u119 119),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z680,Z3742,Z680,Z680⟩,⟨(R u91 Z1387 91),(R (R Z4962 u12 12) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2226 44),Z5737,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2932 121),Z6889,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z899,(R Z4056 u12 12),Z899,Z899⟩,⟨Z1531,Z5116,Z1531,Z1531⟩,⟨Z2406,(R (R Z5989 u34 34) u98 98),Z2406,Z2406⟩,⟨(R u121 Z3142 121),Z7024,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3307,Z7501,(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4424,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1814,(R Z5379 u36 36),Z1814,Z1814⟩,⟨Z2606,Z6512,Z2606,Z2606⟩⟩,⟨⟨(R (R u10 Z483 10) u12 12),Z3545,(R (R Z7737 u34 34) u98 98),(R (R u10 Z483 10) u12 12)⟩,⟨Z1231,(R Z4680 u56 56),Z1231,Z1231⟩,⟨(R u72 Z2047 72),(R Z5544 u36 36),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R Z2778 u38 38),Z6734,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z3786,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1423 91),(R (R Z5014 u12 12) u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2296 37),(R Z5759 u36 36),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2949 57),Z6927,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z926,(R Z4116 u12 12),Z926,Z926⟩,⟨Z1548,(R Z5148 u36 36),Z1548,Z1548⟩,⟨Z2435,Z6056,Z2435,Z2435⟩,⟨Z3183,Z7089,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3207,(R Z7143 u119 119),(R u65 Z23 65)⟩,⟨Z989,Z4220,Z989,Z989⟩,⟨(R u91 Z1590 91),Z5191,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u16 Z2455 16),(R Z6096 u119 119),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u72 Z289 72),Z3357,Z7540,(R u72 Z289 72)⟩,⟨(R u85 Z1127 85),Z4512,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1892 101),Z5431,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6555 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z3602,(R (R (R Z7764 u34 34) u98 98) u119 119),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4911 u12 12) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2109 121),(R (R Z5613 u36 36) u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2821,(R (R Z6829 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z768,Z3837,Z768,Z768⟩,⟨Z1500,(R (R Z5051 u12 12) u56 56),Z1500,Z1500⟩,⟨(R Z2355 u38 38),(R Z5787 u36 36),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6979,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3264,(R Z7341 u119 119),(R u65 Z64 65)⟩,⟨Z1018,(R Z4300 u56 56),Z1018,Z1018⟩,⟨Z1628,(R Z5294 u56 56),Z1628,Z1628⟩,⟨Z2537,Z6264,Z2537,Z2537⟩⟩,⟨⟨(R u72 Z382 72),Z3415,(R (R Z7648 u34 34) u98 98),(R u72 Z382 72)⟩,⟨Z1148,(R (R Z4573 u36 36) u56 56),Z1148,Z1148⟩,⟨(R u37 Z1959 37),(R Z5468 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2690,Z6614,Z2690,Z2690⟩⟩,⟨⟨(R Z666 u69 69),Z3665,Z7803,(R Z666 u69 69)⟩,⟨(R Z1357 u74 74),(R Z4937 u12 12),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2172 44),(R Z5709 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2904,Z6860,Z2904,Z2904⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z3880,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨Z1516,Z5089,Z1516,Z1516⟩,⟨Z2380,Z5861,Z2380,Z2380⟩,⟨(R Z3103 u108 108),Z7004,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3294,Z7365,(R u65 Z118 65)⟩,⟨Z1039,Z4360,Z1039,Z1039⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5361,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2582,(R (R Z6453 u34 34) u98 98),Z2582,Z2582⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3489,(R (R Z7694 u34 34) u98 98),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1202,Z4632,Z1202,Z1202⟩,⟨(R Z2009 u119 119),(R Z5503 u56 56),(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R u101 Z2732 101),Z6713,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u16 Z685 16),Z3747,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1391 91),(R (R Z4981 u12 12) u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 (R Z2246 u12 12) 44),Z5745,(R u44 (R Z2246 u12 12) 44),(R u44 (R Z2246 u12 12) 44)⟩,⟨(R u121 Z2937 121),Z6893,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z906,(R Z4072 u12 12),Z906,Z906⟩,⟨Z1535,(R Z5123 u56 56),Z1535,Z1535⟩,⟨Z2417,Z5998,Z2417,Z2417⟩,⟨Z3155,(R Z7029 u119 119),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3311,Z7506,(R u72 Z179 72)⟩,⟨Z1106,Z4440,Z1106,Z1106⟩,⟨Z1851,Z5383,Z1851,Z1851⟩,⟨Z2623,(R (R Z6534 u34 34) u98 98),Z2623,Z2623⟩⟩,⟨⟨(R u27 Z531 27),Z3550,(R (R Z7742 u34 34) u98 98),(R u27 Z531 27)⟩,⟨(R u72 Z1235 72),(R Z4696 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2054,(R Z5548 u36 36),Z2054,Z2054⟩,⟨Z2784,Z6745,Z2784,Z2784⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z3805,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u91 Z1427 91),(R (R Z5019 u12 12) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),(R Z5767 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2955 57),Z6931,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z931,Z4132,Z931,Z931⟩,⟨Z1552,(R Z5154 u36 36),Z1552,Z1552⟩,⟨(R u16 Z2439 16),(R (R Z6063 u34 34) u98 98),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3188,Z7109,Z3188,Z3188⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3196,Z7119,(R u1 Z8 1)⟩,⟨Z936,Z4156,Z936,Z936⟩,⟨(R u27 Z1560 27),Z5171,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u16 Z2444 16),Z6071,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z191,Z3316,(R (R Z7522 u34 34) u98 98),Z191⟩,⟨Z1111,Z4460,Z1111,Z1111⟩,⟨(R Z1867 u98 98),Z5398,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2644,(R (R Z6539 u34 34) u98 98),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z550 91),Z3568,(R (R Z7747 u34 34) u98 98),(R u91 Z550 91)⟩,⟨Z1240,(R Z4716 u56 56),Z1240,Z1240⟩,⟨Z2064,Z5579,Z2064,Z2064⟩,⟨Z2794,Z6775,Z2794,Z2794⟩⟩,⟨⟨(R u16 Z729 16),Z3816,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1447,(R (R Z5025 u12 12) u56 56),Z1447,Z1447⟩,⟨(R u101 Z2322 101),(R Z5773 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),Z6951,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3219,Z7160,(R u65 Z32 65)⟩,⟨Z1004,Z4256,Z1004,Z1004⟩,⟨(R u91 Z1598 91),Z5215,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6130 u34 34) u98 98),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z322 u8 8),Z3376,Z7554,(R Z322 u8 8)⟩,⟨Z1132,Z4532,Z1132,Z1132⟩,⟨(R u101 Z1899 101),Z5443,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2679,(R (R Z6560 u34 34) u98 98),Z2679,Z2679⟩⟩,⟨⟨Z640,Z3616,Z7770,Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4917 u12 12) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u10 Z2124 10),Z5641,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R Z2829 u56 56),(R (R Z6843 u34 34) u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z774 u80 80),Z3860,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1505,Z5065,Z1505,Z1505⟩,⟨Z2365,(R Z5839 u56 56),Z2365,Z2365⟩,⟨Z3052,Z6988,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3271,Z7350,(R u1 Z90 1)⟩,⟨Z1027,Z4320,Z1027,Z1027⟩,⟨Z1647,Z5327,Z1647,Z1647⟩,⟨Z2554,(R (R Z6361 u34 34) u98 98),Z2554,Z2554⟩⟩,⟨⟨(R u72 Z391 72),Z3443,Z7663,(R u72 Z391 72)⟩,⟨Z1168,Z4592,Z1168,Z1168⟩,⟨(R u37 Z1970 37),Z5475,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2695,Z6658,Z2695,Z2695⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z3691,Z7814,(R u16 (R u10 Z672 10) 16)⟩,⟨(R u91 Z1379 91),(R Z4946 u12 12),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2209,(R Z5716 u36 36),Z2209,Z2209⟩,⟨(R Z2909 u119 119),Z6875,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3886,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1523,(R Z5098 u56 56),Z1523,Z1523⟩,⟨Z2389,(R Z5871 u56 56),Z2389,Z2389⟩,⟨(R u57 Z3112 57),Z7011,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3300,Z7373,(R u65 Z130 65)⟩,⟨(R u85 Z1073 85),(R Z4384 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1786 u36 36),Z5371,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2591 u98 98),Z6482,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u65 Z447 65),Z3509,Z7702,(R u65 Z447 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4657 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5519,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2753,Z6725,Z2753,Z2753⟩⟩,⟨⟨(R u10 Z690 10),Z3756,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1396 27),(R Z4999 u12 12),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2281 37),Z5750,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2942 121),(R Z6899 u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z914,(R Z4088 u12 12),Z914,Z914⟩,⟨Z1540,(R Z5138 u36 36),Z1540,Z1540⟩,⟨Z2425,(R Z6022 u119 119),Z2425,Z2425⟩,⟨Z3173,(R Z7036 u119 119),Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3200,(R (R Z7131 u34 34) u98 98),(R u1 Z12 1)⟩,⟨(R u91 Z964 91),(R Z4176 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1570 27),Z5175,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6083,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩⟩,⟨⟨Z247,Z3331,(R (R Z7527 u34 34) u98 98),Z247⟩,⟨Z1115,Z4480,Z1115,Z1115⟩,⟨(R u37 Z1880 37),Z5402,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2649,(R (R Z6547 u34 34) u98 98),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z558 91),Z3575,(R (R (R Z7757 u34 34) u98 98) u119 119),(R u91 Z558 91)⟩,⟨(R u72 Z1244 72),Z4732,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u57 Z2083 57),Z5596,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2799,Z6795,Z2799,Z2799⟩⟩,⟨⟨(R u16 Z734 16),Z3822,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u85 Z1475 85),(R Z5029 u12 12),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2341,(R Z5778 u36 36),Z2341,Z2341⟩,⟨(R u121 Z2980 121),(R Z6957 u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3240,(R (R Z7310 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z1010,Z4272,Z1010,Z1010⟩,⟨Z1617,(R Z5264 u56 56),Z1617,Z1617⟩,⟨(R (R Z2487 u80 80) u108 108),Z6154,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u72 Z331 72),Z3384,(R Z7564 u119 119),(R u72 Z331 72)⟩,⟨Z1136,Z4548,Z1136,Z1136⟩,⟨(R u101 Z1934 101),Z5458,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2683,(R (R Z6568 u34 34) u98 98),Z2683,Z2683⟩⟩,⟨⟨Z647,Z3644,Z7775,Z647⟩,⟨Z1329,(R Z4922 u12 12),Z1329,Z1329⟩,⟨(R (R Z2164 u98 98) u108 108),Z5661,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2897,(R (R Z6847 u34 34) u98 98),Z2897,Z2897⟩⟩,⟨⟨(R u16 Z787 16),Z3866,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1509,Z5073,Z1509,Z1509⟩,⟨Z2371,(R Z5848 u56 56),Z2371,Z2371⟩,⟨Z3074,(R (R Z6995 u34 34) u98 98),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3280,(R (R Z7356 u34 34) u98 98),(R u1 Z100 1)⟩,⟨Z1031,Z4343,Z1031,Z1031⟩,⟨(R Z1655 u80 80),Z5337,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2565 u34 34),Z6366,(R Z2565 u34 34),(R Z2565 u34 34)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3462,(R Z7676 u119 119),(R (R u72 Z400 72) u80 80)⟩,⟨(R u85 Z1175 85),(R Z4608 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1974 37),(R Z5490 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2699,Z6690,Z2699,Z2699⟩⟩,⟨⟨(R u10 Z676 10),Z3701,(R Z7840 u119 119),(R u10 Z676 10)⟩,⟨(R u91 Z1383 91),(R (R Z4956 u12 12) u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2220 u108 108),(R Z5734 u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2929 57),Z6882,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z894,(R Z3934 u36 36),Z894,Z894⟩,⟨Z1528,Z5108,Z1528,Z1528⟩,⟨Z2401,Z5966,Z2401,Z2401⟩,⟨(R u121 Z3136 121),Z7015,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3304,Z7392,(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u85 Z1086 85),Z4412,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨Z1811,(R Z5376 u36 36),Z1811,Z1811⟩,⟨Z2597,(R (R Z6495 u34 34) u98 98),Z2597,Z2597⟩⟩,⟨⟨(R (R u10 Z480 10) u12 12),Z3536,(R (R Z7733 u34 34) u98 98),(R (R u10 Z480 10) u12 12)⟩,⟨Z1228,Z4668,Z1228,Z1228⟩,⟨(R u72 Z2044 72),Z5535,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6729 u119 119),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z707,Z3780,Z707,Z707⟩,⟨(R u27 Z1403 27),(R (R Z5008 u12 12) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2290 37),(R Z5755 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2946,Z6923,Z2946,Z2946⟩⟩,⟨⟨Z922,(R (R Z4107 u12 12) u56 56),Z922,Z922⟩,⟨Z1544,Z5145,Z1544,Z1544⟩,⟨Z2430,Z6046,Z2430,Z2430⟩,⟨Z3179,Z7083,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3204,(R (R (R Z7135 u34 34) u98 98) u119 119),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),Z4204,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1584 91),(R Z5183 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2452 44),(R Z6093 u119 119),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R Z272 u38 38),Z3352,Z7531,(R Z272 u38 38)⟩,⟨(R u85 Z1124 85),(R Z4500 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1889 101),Z5417,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z6552 u34 34) u98 98),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z3593,(R (R (R Z7761 u34 34) u98 98) u119 119),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1249,(R Z4907 u12 12),Z1249,Z1249⟩,⟨(R u121 Z2100 121),Z5607,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2803,(R (R Z6819 u34 34) u98 98),Z2803,Z2803⟩⟩,⟨⟨Z763,Z3830,Z763,Z763⟩,⟨(R u85 Z1487 85),(R Z5040 u12 12),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2350 u38 38),(R (R Z5783 u36 36) u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6976,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3260,Z7337,(R u1 Z41 1)⟩,⟨Z1014,Z4288,Z1014,Z1014⟩,⟨(R u16 Z1622 16),(R (R Z5273 u36 36) u56 56),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u121 Z2519 121),Z6250,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u72 Z336 72),Z3390,(R (R Z7644 u34 34) u98 98),(R u72 Z336 72)⟩,⟨Z1140,(R Z4564 u36 36),Z1140,Z1140⟩,⟨(R u101 Z1941 101),Z5463,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2687,Z6592,Z2687,Z2687⟩⟩,⟨⟨Z656,Z3651,Z7788,Z656⟩,⟨(R Z1354 u74 74),(R Z4930 u12 12),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2168 u74 74) u98 98),Z5691,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2901,(R Z6854 u119 119),Z2901,Z2901⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z3875,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨Z1513,Z5081,Z1513,Z1513⟩,⟨Z2377,Z5852,Z2377,Z2377⟩,⟨Z3100,(R (R (R Z6999 u34 34) u98 98) u119 119),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3291,(R (R (R Z7360 u34 34) u98 98) u119 119),(R u65 Z115 65)⟩,⟨Z1036,(R Z4353 u56 56),Z1036,Z1036⟩,⟨Z1659,(R Z5348 u56 56),Z1659,Z1659⟩,⟨Z2574,Z6390,Z2574,Z2574⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3472,(R (R Z7691 u34 34) u98 98),(R (R u72 Z404 72) u80 80)⟩,⟨(R u85 Z1188 85),Z4621,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1995 101),(R Z5495 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 Z2712 37),(R Z6704 u119 119),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z3743,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u91 Z1388 91),(R Z4963 u12 12),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2229 44),(R Z5739 u56 56),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2933 121),Z6890,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z901,(R Z4060 u12 12),Z901,Z901⟩,⟨Z1532,(R Z5117 u36 36),Z1532,Z1532⟩,⟨Z2407,(R (R Z5990 u34 34) u98 98),Z2407,Z2407⟩,⟨(R u121 Z3143 121),(R Z7025 u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3308,(R (R Z7502 u34 34) u98 98),(R u72 Z172 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4428,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1815,(R Z5380 u36 36),Z1815,Z1815⟩,⟨Z2613,Z6518,Z2613,Z2613⟩⟩,⟨⟨(R u10 Z484 10),Z3546,(R (R Z7738 u34 34) u98 98),(R u10 Z484 10)⟩,⟨Z1232,Z4684,Z1232,Z1232⟩,⟨(R u72 Z2050 72),(R Z5545 u36 36),(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6738 u34 34) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z3789,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u91 Z1424 91),(R (R Z5015 u12 12) u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2304 101),(R Z5760 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2950 57),Z6928,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z927,(R Z4120 u12 12),Z927,Z927⟩,⟨Z1549,(R Z5149 u36 36),Z1549,Z1549⟩,⟨(R u44 Z2436 44),Z6058,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3184,Z7090,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3208,Z7146,(R u65 Z25 65)⟩,⟨Z995,(R Z4239 u56 56),Z995,Z995⟩,⟨(R u91 Z1591 91),Z5192,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2463,Z6098,Z2463,Z2463⟩⟩,⟨⟨(R Z298 u69 69),Z3359,Z7541,(R Z298 u69 69)⟩,⟨(R u85 Z1128 85),(R Z4516 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1894 101),Z5432,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2674,(R (R Z6556 u34 34) u98 98),Z2674,Z2674⟩⟩,⟨⟨Z618,Z3603,(R (R Z7765 u34 34) u98 98),Z618⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4912 u12 12),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2112,(R Z5616 u36 36),Z2112,Z2112⟩,⟨Z2823,(R Z6837 u119 119),Z2823,Z2823⟩⟩,⟨⟨Z770,Z3841,Z770,Z770⟩,⟨Z1501,(R (R Z5052 u12 12) u56 56),Z1501,Z1501⟩,⟨Z2356,(R Z5788 u36 36),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6980 u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3265,(R (R Z7343 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z1019,Z4304,Z1019,Z1019⟩,⟨Z1636,Z5297,Z1636,Z1636⟩,⟨Z2541,Z6270,Z2541,Z2541⟩⟩,⟨⟨(R u72 Z383 72),Z3417,(R (R Z7649 u34 34) u98 98),(R u72 Z383 72)⟩,⟨Z1154,(R (R Z4576 u36 36) u56 56),Z1154,Z1154⟩,⟨(R u37 Z1960 37),(R (R Z5469 u36 36) u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2691,Z6618,Z2691,Z2691⟩⟩,⟨⟨(R Z668 u69 69),Z3666,Z7805,(R Z668 u69 69)⟩,⟨(R Z1358 u74 74),(R (R Z4942 u12 12) u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2175 44),(R Z5710 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2905,(R Z6861 u119 119),Z2905,Z2905⟩⟩,⟨⟨Z830,Z3881,Z830,Z830⟩,⟨Z1517,Z5090,Z1517,Z1517⟩,⟨Z2381,Z5862,Z2381,Z2381⟩,⟨Z3105,Z7006,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3295,Z7367,(R u65 Z125 65)⟩,⟨Z1040,Z4364,Z1040,Z1040⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5363 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2585,(R (R Z6454 u34 34) u98 98),Z2585,Z2585⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3491,(R (R (R Z7695 u34 34) u98 98) u119 119),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1203,(R Z4636 u56 56),Z1203,Z1203⟩,⟨Z2011,(R Z5505 u56 56),Z2011,Z2011⟩,⟨(R u101 Z2734 101),Z6717,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u16 Z686 16),Z3749,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1392 91),(R Z4982 u12 12),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),Z5746,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,⟨(R u121 Z2938 121),Z6895,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z907,(R Z4076 u12 12),Z907,Z907⟩,⟨Z1536,Z5125,Z1536,Z1536⟩,⟨Z2418,Z6006,Z2418,Z2418⟩,⟨Z3158,Z7031,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3312,Z7509,(R u72 Z184 72)⟩,⟨Z1107,Z4444,Z1107,Z1107⟩,⟨Z1854,(R Z5386 u56 56),Z1854,Z1854⟩,⟨Z2630,(R (R Z6535 u34 34) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R u91 Z541 91),Z3551,(R (R Z7743 u34 34) u98 98),(R u91 Z541 91)⟩,⟨Z1236,Z4700,Z1236,Z1236⟩,⟨(R u72 Z2055 72),(R Z5550 u36 36),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2788,Z6767,Z2788,Z2788⟩⟩,⟨⟨Z724,Z3810,Z724,Z724⟩,⟨(R u91 Z1428 91),(R (R Z5020 u12 12) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),(R Z5769 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),Z6947,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z932,Z4140,Z932,Z932⟩,⟨Z1553,(R Z5156 u36 36),Z1553,Z1553⟩,⟨(R u44 Z2440 44),(R (R Z6064 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3192,Z7110,Z3192,Z3192⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41257 ok41257)
