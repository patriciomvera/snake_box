import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 57349) (lf 57349)) (node (lf 12550791341) (lf 9298167914032467279916) (lf 12550791341) (lf 12550791341)) (node (lf 184724396580942) (lf 7305541231908302716936) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762365821102) (lf 8560280130087163756576) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 147337511141389) (lf 756690508969213980) (lf 147337511141389) (lf 147337511141389)) (node (lf 483379) (lf 9372063005305799114848) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 9445723832432693313544) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445950943288) (lf 1062971565098647632) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120409073868947) (lf 1135017067461705752) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738222026805) (lf 1071955127001006092) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025212065) (lf 8191345237617185357836) (lf 123710025212065) (lf 123710025212065)) (lf 9408965512754617893054)) (node (node (lf 106113677893777) (lf 7084324435803647606824) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027619828400288) (lf 891811144321777712) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 136905372803301) (lf 127558113624156) (lf 136905372803301) (lf 136905372803301)) (lf 3178785))) (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 4094009357) (lf 1080987067951611956) (lf 4094009357) (lf 4094009357)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (node (lf 1153054011731804336) (lf 8707755012281399296048) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 97316510998665) (lf 1026913083681701928) (lf 97316510998665) (lf 97316510998665)) (node (lf 417831) (lf 74774777135112) (lf 417831) (lf 417831)) (node (lf 9298167940976811344028) (lf 122055186694156) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599019) (lf 8707908159957497610334) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 9297915703657241051164) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 13288529990) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 96767358402586) (lf 1876069) (lf 1876069)) (lf 141304359002337)) (node (node (lf 6778331171) (lf 8412553059507934543912) (lf 6778331171) (lf 6778331171)) (node (lf 127008023044231) (lf 120952453562419) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 8191147086930162090010) (lf 16040960235) (lf 16040960235)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 11879702695) (lf 1080987068756918336) (lf 11879702695) (lf 11879702695)) (node (lf 8120967255) (lf 8117288043145546956808) (lf 8120967255) (lf 8120967255)) (node (lf 2056371) (lf 990900775847247932) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 1135009370343440442) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 12013633548) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 8117288045344570212364) (lf 140202833862875) (lf 140202833862875)) (lf 68727329366077)) (node (node (lf 6375612447) (lf 9297996768450533867548) (lf 6375612447) (lf 6375612447)) (node (lf 8523341855) (lf 16577839214) (lf 8523341855) (lf 8523341855)) (node (lf 57731273252903) (lf 130852622024736) (lf 57731273252903) (lf 57731273252903)) (lf 9482770504547611443392)) (node (node (lf 11342766243) (lf 9150539916047970631720) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 1044943977214443590) (lf 1695949) (lf 1695949)) (node (lf 139104127639781) (lf 1062934181703188506) (lf 139104127639781) (lf 139104127639781)) (lf 3522875))) (node (node (node (lf 110510650499205) (lf 3309953) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318524526737) (lf 8265105231896812109908) (lf 97318524526737) (lf 97318524526737)) (node (lf 104576584825608357357961242) (lf 891787498379329544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443547861) (lf 8781641079862801956934) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428900450345598984) (lf 1117015862554853472) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526425) (lf 891789700019830796) (lf 12953526425) (lf 12953526425)) (node (lf 8657838175) (lf 1044912086343712780) (lf 8657838175) (lf 8657838175)) (lf 70927023726687)) (node (node (lf 53328528793625) (lf 1080956280149180446) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 135800423940128) (lf 70922862469153) (lf 70922862469153)) (node (lf 1908841) (lf 15972810812) (lf 1908841) (lf 1908841)) (lf 3293453)) (node (node (lf 7046766601) (lf 7084360466799689891884) (lf 7046766601) (lf 7046766601)) (node (lf 7449747535) (lf 1112516666074136668) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538450182222) (lf 999887084515196960) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3195211)))) (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 102266259734690) (lf 1144046258291195948) (lf 102266259734690) (lf 102266259734690)) (node (lf 14430150867) (lf 8559919828922833928200) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 8560289137286418513952) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 95118293049477) (lf 774706006990356510) (lf 95118293049477) (lf 95118293049477)) (node (lf 1532083) (lf 1135039062794535012) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 8707908112678497615880) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302812360888) (lf 1071984262045827152) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981886983818403986) (lf 8265105198911463276568) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504365) (lf 1153019920293822476) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709958095008) (lf 9445723834631716569100) (lf 123709958095008) (lf 123709958095008)) (lf 70927023841345)) (node (node (lf 123705863905425) (lf 1080958479843557416) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369674885) (lf 98418102501424) (lf 15369674885) (lf 15369674885)) (node (lf 136905372803273) (lf 127558247841886) (lf 136905372803273) (lf 136905372803273)) (lf 3326241))) (node (node (node (lf 73733) (lf 3342701) (lf 73733) (lf 73733)) (node (lf 11879686285) (lf 1144046258828066868) (lf 11879686285) (lf 11879686285)) (node (lf 5839052823) (lf 6493947543058389352456) (lf 5839052823) (lf 5839052823)) (node (lf 811059) (lf 1044931877553176624) (lf 811059) (lf 811059))) (node (node (lf 96766755176584) (lf 810742500590780460) (lf 96766755176584) (lf 96766755176584)) (node (lf 1515687) (lf 990890333439754248) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 140746884644876) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 9445804944504986124382) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506572230797) (lf 7084324429206577840156) (lf 121506572230797) (lf 121506572230797)) (node (lf 95507501207548606221221916) (lf 2023504) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7852630117) (lf 120956614574106) (lf 7852630117) (lf 7852630117)) (lf 141304358969537)) (node (node (lf 6778363945) (lf 9371783751342576058408) (lf 6778363945) (lf 6778363945)) (node (lf 1035945575462789254) (lf 135805256138812) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040943843) (lf 891797393312808986) (lf 16040943843) (lf 16040943843)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 1117024661869101120) (lf 131404458762415) (lf 131404458762415)) (node (lf 6510256153) (lf 8781370829800298774536) (lf 6510256153) (lf 6510256153)) (node (lf 9224480056518695862450) (lf 1062970465587003452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 117661167124566) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 720652909616037900) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194702) (lf 8781370831999322030092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139105067180253)) (node (node (lf 105014166282395) (lf 1008916278163537948) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 1112497969947000858) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118569510) (lf 120958090969136) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3318163)) (node (node (lf 15503515811) (lf 1080987067146305576) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 1153030368271532102) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 8707908122574102265882) (lf 139104127590573) (lf 139104127590573)) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 131952670171176) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390276241) (lf 1080987070233313366) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832853147) (lf 8781541966586139164680) (lf 14832853147) (lf 14832853147)) (node (lf 1040503) (lf 9445732873716808532038) (lf 1040503) (lf 1040503))) (node (node (lf 101165808427158) (lf 136355549151352) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622809) (lf 990868890009886732) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329633) (lf 8117459182130410602508) (lf 70925010329633) (lf 70925010329633)) (lf 115457138711701987074490430)) (node (node (lf 10625756967207516225560) (lf 7895981169550786134046) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268019740704) (lf 990879885126164512) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500738601) (lf 122059079008326) (lf 66527500738601) (lf 66527500738601)) (lf 3244303)) (node (node (lf 128104984289447) (lf 7084387488397454164012) (lf 128104984289447) (lf 128104984289447)) (node (lf 647239) (lf 1044957167327445086) (lf 647239) (lf 647239)) (node (lf 140203907735787) (lf 891800692518862880) (lf 140203907735787) (lf 140203907735787)) (lf 3211601)))) (node (node (node (node (lf 548883) (lf 3539303) (lf 548883) (lf 548883)) (node (lf 128655344124066) (lf 7084387492795500675124) (lf 128655344124066) (lf 128655344124066)) (node (lf 14430134419) (lf 84671522357256) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 8707908125872637149216) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 918828891648401540) (lf 131951999713310) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7852204085) (lf 1144052859924365436) (lf 7852204085) (lf 7852204085)) (node (lf 139103053766813) (lf 9445804897225986129928) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056315) (lf 8560289170271767347292) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477275) (lf 1135039057694261272) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860077) (lf 11811577904) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 9445732841830971326476) (lf 1859683) (lf 1859683)) (lf 70926889590881)) (node (node (lf 8265006124671624773784) (lf 8264952085320225423400) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125358554284164) (lf 1044931877552939056) (lf 125358554284164) (lf 125358554284164)) (node (lf 9150634525732254580904) (lf 130857453863016) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326245))) (node (node (node (lf 1155205) (lf 3309935) (lf 1155205) (lf 1155205)) (node (lf 129754184654988) (lf 131954818629690) (lf 129754184654988) (lf 129754184654988)) (node (lf 122609976533143) (lf 8117261021547782684680) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 8707854091473201627184) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 837768496401563700) (lf 1812127763) (lf 1812127763)) (node (lf 1466535) (lf 1112516660436992008) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 8191048000041778364428) (lf 69825498701855) (lf 69825498701855)) (lf 9372081034554964132026)) (node (node (lf 120957017759898) (lf 1080959578549895196) (lf 120957017759898) (lf 120957017759898)) (node (lf 4362592315) (lf 14899634270) (lf 4362592315) (lf 4362592315)) (node (lf 134706081112293) (lf 96767761055776) (lf 134706081112293) (lf 134706081112293)) (lf 141304224686305)) (node (node (lf 10773132750418941853700) (lf 9298023796645367906344) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 128106595147913) (lf 135805658841148) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056427) (lf 891797393983979546) (lf 2056427) (lf 2056427)) (lf 3424567))) (node (node (node (lf 1188972292462395396) (lf 3441021) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1450033) (lf 131955758268502) (lf 1450033) (lf 1450033)) (node (lf 1549291054145634328) (lf 8191147077034557440008) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566517) (lf 999907975236288582) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429708439) (lf 136352864796792) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 806241099718197260) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918370892693662) (lf 8117360102938608271372) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139104664527069)) (node (node (lf 999887088878043286) (lf 9150593952646429409308) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 17114325167) (lf 1112510064575086618) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 130853695766576) (lf 131407277777095) (lf 131407277777095)) (lf 3211529)) (node (node (lf 1384489) (lf 1080990365681238056) (lf 1384489) (lf 1384489)) (node (lf 1941709) (lf 122057803939920) (lf 1941709) (lf 1941709)) (node (lf 8855504637150434525356) (lf 792721500716531744) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 1135001672419401772) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751733905) (lf 1117024663345496150) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698569883) (lf 1044909887320621064) (lf 14698569883) (lf 14698569883)) (node (lf 2089207) (lf 8781713137456840015942) (lf 2089207) (lf 2089207))) (node (node (lf 17044376608787) (lf 6346391613663047041048) (lf 17044376608787) (lf 17044376608787)) (node (lf 67624059232283) (lf 999897532962947084) (lf 67624059232283) (lf 67624059232283)) (node (lf 70925010313297) (lf 8781541968785162420236) (lf 70925010313297) (lf 70925010313297)) (lf 141304358887615)) (node (node (lf 106113677910173) (lf 9371720695450234617886) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 1044923082466983968) (lf 106115288670369) (lf 106115288670369)) (node (lf 1621361843598311464) (lf 140750776959046) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3424531)) (node (node (lf 128104984289417) (lf 9298023798844391161900) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972615) (lf 1071986465699643500) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 8707755003485306273824) (lf 140203907735727) (lf 140203907735727)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 7315267629) (lf 8265006135112823734324) (lf 7315267629) (lf 7315267629)) (node (lf 7852499029) (lf 108860778528776) (lf 7852499029) (lf 7852499029)) (node (lf 141303419314353) (lf 891809488611885104) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 148439304486918) (lf 837761899331797032) (lf 148439304486918) (lf 148439304486918)) (node (lf 134152768102578) (lf 806229004821676040) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218653) (lf 9395732492) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 8707908158857985982556) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569883) (lf 7084306414808068325404) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 1466428) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 8781713105571002810380) (lf 15369789603) (lf 15369789603)) (lf 14167680482238152835136)) (node (node (lf 1335331) (lf 9297969753449839362088) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 1071953475719815216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 720660606801412122) (lf 7449976939) (lf 7449976939)) (lf 3506479))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 963880284305670208) (lf 7449485359) (lf 7449485359)) (node (lf 1108007568553853078) (lf 8781343808202534502408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 8781650074967428808752) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 131953476108340) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 1071955126732570632) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 9445426597056309575692) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889492573)) (node (node (lf 2214846491) (lf 1080962877084827676) (lf 2214846491) (lf 2214846491)) (node (lf 4228341791) (lf 16577822828) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611234) (lf 120957017227296) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303419248833)) (node (node (lf 10773348927599370633220) (lf 131954818482216) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 876623) (lf 990900777659367494) (lf 876623) (lf 876623)) (node (lf 1639370194860933164) (lf 8707755000186771390490) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3326265))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 84122371432583) (lf 84122371432583)) (node (lf 11215908654132681343016) (lf 1135030264822464608) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6376104027) (lf 891787497708158984) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 1153030364848586822) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677910025) (lf 1117010364996714582) (lf 1677910025) (lf 1677910025)) (node (lf 12416622761) (lf 98415686418444) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051153) (lf 8781442889593360089100) (lf 53332690051153) (lf 53332690051153)) (lf 1153060609606910172)) (node (node (lf 1318945) (lf 1144046257217454108) (lf 1318945) (lf 1318945)) (node (lf 35738222010401) (lf 1112518860668239898) (lf 35738222010401) (lf 35738222010401)) (node (lf 9076870068535266394278) (lf 14764703804) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178765)) (node (node (lf 3288670217) (lf 9298275998224501112872) (lf 3288670217) (lf 3288670217)) (node (lf 15906480269) (lf 135805658841168) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 8707655924293503942688) (lf 1957999) (lf 1957999)) (lf 3260743))) (node (node (node (lf 7379454317793767399556) (lf 109961364504600) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8855301943827497320616) (lf 1117024664016584800) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332555816989) (lf 8191345235418162102280) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121131113) (lf 1044956066809086032) (lf 8121131113) (lf 8121131113))) (node (node (lf 10404368998033204142098) (lf 963880281621315608) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325083) (lf 1044933529236733964) (lf 12819325083) (lf 12819325083)) (node (lf 6510223393) (lf 1044912086343876620) (lf 6510223393) (lf 6510223393)) (lf 9445881521099734106334)) (node (node (lf 123705863954577) (lf 1080987066475216926) (lf 123705863954577) (lf 123705863954577)) (node (lf 869299194036617376) (lf 1071944680231256096) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608659625) (lf 15838576720) (lf 128108608659625) (lf 128108608659625)) (lf 3277083)) (node (node (lf 1044931881915957384) (lf 8265105209906579554348) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 184724396580942) (lf 5682227753418909384712) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773255855) (lf 999887084515360800) (lf 140203773255855) (lf 140203773255855)) (lf 3178845))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 15772016813) (lf 9371954890327439704108) (lf 15772016813) (lf 15772016813)) (node (lf 22549364817) (lf 630578719991365640) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762097385646) (lf 8707854082677108604960) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1206988891270258692) (lf 810733704497758236) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 417827) (lf 9372081019704308629600) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 8560289124092278980616) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956283625) (lf 1071978764487606352) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 837756402579759250) (lf 7896161310237346398232) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026797) (lf 1071933685114978316) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490593) (lf 8560280119092047478796) (lf 141302345490593) (lf 141302345490593)) (lf 2105473)) (node (node (lf 123705863938193) (lf 900814494748737576) (lf 123705863938193) (lf 123705863938193)) (node (lf 581699) (lf 891809491229130800) (lf 581699) (lf 581699)) (node (lf 132506789388489) (lf 129757136912476) (lf 132506789388489) (lf 132506789388489)) (lf 3211553))) (node (node (node (lf 89070240841860) (lf 3244397) (lf 89070240841860) (lf 89070240841860)) (node (lf 7315365933) (lf 9298167918430513791028) (lf 7315365933) (lf 7315365933)) (node (lf 6376054867) (lf 129751499767816) (lf 6376054867) (lf 6376054867)) (node (lf 1153054011597586608) (lf 8781541988576371720240) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 97317584773261) (lf 131952670801960) (lf 97317584773261) (lf 97317584773261)) (node (lf 93696104730989123072213014) (lf 98415418146824) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 127552744914956) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980599003) (lf 8781695136252470034526) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020239958042) (lf 6420241642551826022428) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570810925) (lf 655411) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047258211) (lf 10335256602) (lf 7047258211) (lf 7047258211)) (lf 141304359002305)) (node (node (lf 3557138467) (lf 1080966176425066536) (lf 3557138467) (lf 3557138467)) (node (lf 1035945575865450695) (lf 120958292295740) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15906726115) (lf 8560081968405024210970) (lf 15906726115) (lf 15906726115)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 12819243183) (lf 9150593972437638709312) (lf 12819243183) (lf 12819243183)) (node (lf 6510272537) (lf 8191075019440519381000) (lf 6510272537) (lf 6510272537)) (node (lf 1859795) (lf 1044943972181000252) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 109964048859200) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 9396215820) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 8191075021639542636556) (lf 123710025162911) (lf 123710025162911)) (lf 68726792364093)) (node (node (lf 6375596059) (lf 900825489059872796) (lf 6375596059) (lf 6375596059)) (node (lf 12953575611) (lf 98416625942554) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 11811651632) (lf 61029808365639) (lf 61029808365639)) (lf 9482761497348356702400)) (node (node (lf 11745435815) (lf 8265105207707556298792) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 1112516664597741638) (lf 1794253) (lf 1794253)) (node (lf 139104396091621) (lf 1153006175592775706) (lf 139104396091621) (lf 139104396091621)) (lf 3195197))) (node (node (node (lf 92919001325701) (lf 1134992876326379548) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524493969) (lf 9150548947436481200212) (lf 97318524493969) (lf 97318524493969)) (node (lf 14967087323) (lf 8117459179931387346952) (lf 14967087323) (lf 14967087323)) (node (lf 16443547829) (lf 8560289158177139441734) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954929289) (lf 1135030261064368224) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688377) (lf 1112497969007476748) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 1062926485121630220) (lf 6510338081) (lf 6510338081)) (lf 70927023595583)) (node (node (lf 35736342732825) (lf 9297915704756752678942) (lf 35736342732825) (lf 35736342732825)) (node (lf 96716463925156082222497824) (lf 891800691847618592) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66527500755045) (lf 17180917820) (lf 66527500755045) (lf 66527500755045)) (lf 3326221)) (node (node (lf 57727649128457) (lf 8264952087519248678956) (lf 57727649128457) (lf 57727649128457)) (node (lf 663631) (lf 1153042462899437660) (lf 663631) (lf 663631)) (node (lf 13503516619794991923246) (lf 1044923081459990560) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3293515)))) (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 128654538801314) (lf 1008916279371497518) (lf 128654538801314) (lf 128654538801314)) (node (lf 14698586323) (lf 8707493781512778776584) (lf 14698586323) (lf 14698586323)) (node (lf 132507192107185) (lf 8707863089876363362336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112711552966797) (lf 810734804009386014) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 1117024664419237990) (lf 1466531) (lf 1466531)) (node (lf 123709890977949) (lf 8781695088973470040072) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284664) (lf 1153049056546455632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983952621714) (lf 9150548914451132366872) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504349) (lf 12013748250) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 8560289126291302236172) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023808609)) (node (node (lf 123708011454617) (lf 1080959579355201576) (lf 123708011454617) (lf 123708011454617)) (node (lf 125358554317000) (lf 96765009854512) (lf 125358554317000) (lf 125358554317000)) (node (lf 132506789159081) (lf 129757271130206) (lf 132506789159081) (lf 132506789159081)) (lf 3195173))) (node (node (node (lf 106501) (lf 3162479) (lf 106501) (lf 106501)) (node (lf 15906250925) (lf 8265006138411358617658) (lf 15906250925) (lf 15906250925)) (node (lf 52232641470535) (lf 693629113432489992) (lf 52232641470535) (lf 52232641470535)) (node (lf 111830139851395718072385586) (lf 1062946276331094064) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96767761850508) (lf 131952939237420) (lf 96767761850508) (lf 96767761850508)) (node (lf 1515671) (lf 1112510063367127048) (lf 1515671) (lf 1515671)) (node (lf 53332690034719) (lf 693631312455745548) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816699) (lf 8781713156148537688168) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714830349899919622172) (lf 14764703795) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307766132963) (lf 122056126218266) (lf 130307766132963) (lf 130307766132963)) (lf 141304358904001)) (node (node (lf 6778429481) (lf 8265006128515753967656) (lf 6778429481) (lf 6778429481)) (node (lf 1035945575865442438) (lf 129754385449020) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846282987) (lf 1044919782925107226) (lf 16846282987) (lf 16846282987)) (lf 3424565))) (node (node (node (lf 891803995751907463) (lf 3375485) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 16040452263) (lf 1135039060378615872) (lf 16040452263) (lf 16040452263)) (node (lf 8120868889) (lf 7305703361494888349704) (lf 8120868889) (lf 8120868889)) (node (lf 8389599349) (lf 1071977664975962172) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 123158725263456) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 806232303625043980) (lf 4362543129) (lf 4362543129)) (node (lf 8265145767599913156766) (lf 9445453618654073847820) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224719085)) (node (node (lf 122606352326811) (lf 131954818383900) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 98416626106394) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563297027211302) (lf 122057602613296) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3547567)) (node (node (lf 15503581351) (lf 9150593959243499175976) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 120952453726259) (lf 1925339) (lf 1925339)) (node (lf 139104127393965) (lf 8781695098869074690074) (lf 139104127393965) (lf 139104127393965)) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 1116985074618228776) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751766673) (lf 9150593984532266614870) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967070931) (lf 9445624753240890982408) (lf 14967070931) (lf 14967070931)) (node (lf 974951) (lf 8707908146763358076998) (lf 974951) (lf 974951))) (node (node (lf 101165338640520) (lf 138554572406908) (lf 101165338640520) (lf 101165338640520)) (node (lf 9150449853405299277976) (lf 990868891822161932) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510321745) (lf 8191246158425383026700) (lf 6510321745) (lf 6510321745)) (lf 115457101795695841518534718)) (node (node (lf 10625756967207516209176) (lf 8264916051025648255006) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 990879886938439712) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361843598311524) (lf 127556637229126) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3260687)) (node (node (lf 128104447402121) (lf 9297996777246626889772) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 1071984262045827123) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 8117459193125526880288) (lf 140203907735783) (lf 140203907735783)) (lf 3244369)))) (node (node (node (node (lf 548899) (lf 3211625) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 8264979113515059462196) (lf 1417261) (lf 1417261)) (node (lf 981902380739747986) (lf 87970057289736) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 141303419347177) (lf 8781695102167609573408) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 918828892453732493) (lf 774711504548495400) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7852236853) (lf 806221308240166920) (lf 7852236853) (lf 7852236853)) (node (lf 139103322218709) (lf 84671790792716) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 8707863122861712195676) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521691) (lf 1144046256949018648) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860061) (lf 12013928496) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 8707908114877520871436) (lf 6913040483) (lf 6913040483)) (lf 70926889590849)) (node (node (lf 8265006124671624773776) (lf 8412526037910170271784) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125358554316932) (lf 1044933531652653104) (lf 125358554316932) (lf 125358554316932)) (node (lf 9150666052579047833768) (lf 130857722298476) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375401))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1080987068354265146) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 8191047997842755108872) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007251) (lf 8781641067768174051376) (lf 2007251) (lf 2007251))) (node (node (lf 5570256915) (lf 864790094165835828) (lf 5570256915) (lf 5570256915)) (node (lf 1466519) (lf 1062924286098300936) (lf 1466519) (lf 1466519)) (node (lf 52232909938719) (lf 8559982881516640485388) (lf 52232909938719) (lf 52232909938719)) (lf 2072701)) (node (node (lf 120956816408716) (lf 6862999529118679597084) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592303) (lf 16577708126) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 10737909792) (lf 15906709733) (lf 15906709733)) (lf 141304224686273)) (node (node (lf 10773348927599370633250) (lf 9371810772940340330536) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 15638012041) (lf 108863664291910) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 8117459189826991996954) (lf 1941613) (lf 1941613)) (lf 3473719))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941189365801) (lf 1117010368754810966) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549304248285167640) (lf 8560081958509419560968) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980582645) (lf 1044943972181082182) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 138551888052348) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 792710508217499660) (lf 8120639513) (lf 8120639513)) (node (lf 9371950412022486253726) (lf 8191147079233580695564) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513900345131228)) (node (node (lf 999903581619609754) (lf 9298167905236374257692) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325151) (lf 999897533902471194) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 140749300564016) (lf 128108608413863) (lf 128108608413863)) (lf 3227913)) (node (node (lf 3288670247) (lf 1117024660258488360) (lf 3288670247) (lf 3288670247)) (node (lf 1679501) (lf 127555362160720) (lf 1679501) (lf 1679501)) (node (lf 9298240007368015970476) (lf 8117360113933724549152) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3162439))) (node (node (node (lf 7379454313395251101828) (lf 131956428505155) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030800529) (lf 1135039061855010902) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846119067) (lf 1062924286098538504) (lf 16846119067) (lf 16846119067)) (node (lf 2023655) (lf 9445795924111591833670) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 1080956279746527256) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751533025091634) (lf 999876091076919308) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555735073) (lf 9445624755439914237964) (lf 53332555735073) (lf 53332555735073)) (lf 141304358756543)) (node (node (lf 123705863954589) (lf 1080962877219045406) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197695665) (lf 1062937480237834272) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361843598295080) (lf 14764703824) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3375385)) (node (node (lf 128105521160329) (lf 1008916279237279788) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 1112519965682810988) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 8781541979780278698016) (lf 140203773485231) (lf 140203773485231)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 1080969475765305396) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832804051) (lf 9127460872) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011731837160) (lf 8117459201921619902512) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 148439304617990) (lf 864783497096069160) (lf 148439304617990) (lf 148439304617990)) (node (lf 134152768102578) (lf 806241099449761800) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053717661) (lf 108861046964236) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833435) (lf 8781695135152958406748) (lf 8523833435) (lf 8523833435))) (node (node (lf 33537319477261) (lf 8412471988117571960860) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221912093) (lf 2023484) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 9445795892225754628108) (lf 15772475619) (lf 15772475619)) (lf 14167680481138641207360)) (node (node (lf 1368227) (lf 9371756729744811786280) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 1071953476324278320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742819) (lf 8707583863400931000346) (lf 7315742819) (lf 7315742819)) (lf 3522863))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1008916280579457088) (lf 7449468967) (lf 7449468967)) (node (lf 6510272597) (lf 6493974564656153624584) (lf 6510272597) (lf 6510272597)) (node (lf 2023635) (lf 8707908134668730171440) (lf 2023635) (lf 2023635))) (node (node (lf 945853788618670227) (lf 1135006071808557108) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1368215) (lf 1112519958971924488) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 6493974566855176880140) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889492541)) (node (node (lf 52229017165851) (lf 9297969746852769595420) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 15972810803) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 122056528871456) (lf 1892455) (lf 1892455)) (lf 9482770506747171700960)) (node (node (lf 3154452519) (lf 7896161319033439420456) (lf 3154452519) (lf 3154452519)) (node (lf 876611) (lf 1112510067527876678) (lf 876611) (lf 876611)) (node (lf 1639378441399517228) (lf 990876586591518746) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3359035))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 110510650499207) (lf 110510650499207)) (node (lf 1369121227842879528) (lf 131956832010342) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8255152219) (lf 990866690986704904) (lf 8255152219) (lf 8255152219)) (node (lf 16980549861) (lf 8191345269503022563398) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797321) (lf 1135024763506229334) (lf 2214797321) (lf 2214797321)) (node (lf 12416622745) (lf 135799081762828) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329693) (lf 9445525676248111906828) (lf 70925010329693) (lf 70925010329693)) (lf 1139548161054703836)) (node (node (lf 18144022470681) (lf 9298275991627431346204) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221944865) (lf 1071955127940530202) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076843046387410583718) (lf 14898937916) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195149)) (node (node (lf 7046832169) (lf 9372062974519473537064) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 140749501890640) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 8781442900588476366880) (lf 69826438324327) (lf 69826438324327)) (lf 3293511))) (node (node (node (lf 1155085) (lf 1008889889079164952) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320592) (lf 1135039062526099552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 68725718605853) (lf 8560280116893024223240) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034793) (lf 1062970465587003472) (lf 8658034793) (lf 8658034793))) (node (node (lf 10404369013426501156891) (lf 1008916277895102488) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16845889723) (lf 1044912087350706188) (lf 16845889723) (lf 16845889723)) (node (lf 8657838113) (lf 1062926485121794060) (lf 8657838113) (lf 8657838113)) (lf 9445881521099734106302)) (node (node (lf 88521223381137) (lf 6420241649148895789096) (lf 88521223381137) (lf 88521223381137)) (node (lf 1153027620231119024) (lf 98418102337584) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789404841) (lf 15972810832) (lf 132506789404841) (lf 132506789404841)) (lf 3375389)) (node (node (lf 8560118009301034123400) (lf 1080981569856520236) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 184724396580942) (lf 5903588682303826657288) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017742) (lf 1071944679627030560) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195229))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 12550774947) (lf 1117024660526923820) (lf 12550774947) (lf 12550774947)) (node (lf 6107619411) (lf 8117197971152999383048) (lf 6107619411) (lf 6107619411)) (node (lf 9372022478413690945710) (lf 8781641058972081029152) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 95117487743109) (lf 837755302262030364) (lf 95117487743109) (lf 95117487743109)) (node (lf 417811) (lf 1080990369707769956) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 8781650052977196253192) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956185273) (lf 1153043558988234832) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 981871590655615122) (lf 8265096191712208519192) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026781) (lf 1112519959240359948) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474209) (lf 8707854071681992327180) (lf 141302345474209) (lf 141302345474209)) (lf 70927023841401)) (node (node (lf 123708011454621) (lf 8264916056523206393896) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369674953) (lf 1112497971423395888) (lf 15369674953) (lf 15369674953)) (node (lf 132506789388457) (lf 130856648556636) (lf 132506789388457) (lf 132506789388457)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3260781) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 1117024661063794740) (lf 7315234829) (lf 7315234829)) (node (lf 5839151175) (lf 130851011411976) (lf 5839151175) (lf 5839151175)) (node (lf 1007667) (lf 990888681219424304) (lf 1007667) (lf 1007667))) (node (node (lf 97317584773257) (lf 1116985076229275688) (lf 97317584773257) (lf 97317584773257)) (node (lf 1515699) (lf 135798813491208) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 129751768203276) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980598971) (lf 9445777922907221852254) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223397517) (lf 6641602571436743295004) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570810909) (lf 1466448) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693667) (lf 108861986488346) (lf 7315693667) (lf 7315693667)) (lf 141304358969585)) (node (node (lf 6778363939) (lf 9150422822457658785832) (lf 6778363939) (lf 6778363939)) (node (lf 963883583378350214) (lf 120954265763900) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846266603) (lf 8707655920994969059354) (lf 16846266603) (lf 16846266603)) (lf 3326257))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 16040468655) (lf 9298167925027583557696) (lf 16040468655) (lf 16040468655)) (node (lf 8120885273) (lf 8560009900915381501960) (lf 8120885273) (lf 8120885273)) (node (lf 1859763) (lf 1071965570347876412) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 131954281414720) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 806229005090111500) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862863) (lf 8560009903114404757516) (lf 140202833862863) (lf 140202833862863)) (lf 114852675792889672658288700)) (node (node (lf 86441664369572614550798358) (lf 1080969474154692636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575599) (lf 135800021286938) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 108863462883376) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162371)) (node (node (lf 15503532199) (lf 1080981569588084776) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 1112518863621029958) (lf 1925325) (lf 1925325)) (node (lf 132507057823917) (lf 8560280126788628873242) (lf 132507057823917) (lf 132507057823917)) (lf 3309885))) (node (node (node (lf 110511187370117) (lf 837761894164414504) (lf 110511187370117) (lf 110511187370117)) (node (lf 106114751783057) (lf 9150593983432754987092) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832853203) (lf 8191246156226359771144) (lf 14832853203) (lf 14832853203)) (node (lf 16443416757) (lf 8707863110767084290118) (lf 16443416757) (lf 16443416757))) (node (node (lf 101715631349897) (lf 131956697333860) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 98415686582284) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329681) (lf 1071933684510588940) (lf 70925010329681) (lf 70925010329681)) (lf 115457138711704186634747966)) (node (node (lf 10625756950164884652056) (lf 7084324430306089467934) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241712) (lf 1112497970349654048) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273498665) (lf 13288210502) (lf 57731273498665) (lf 57731273498665)) (lf 3162383)) (node (node (lf 89464347826477860678582280) (lf 9150395803058917769260) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6375989319) (lf 1153057309057876060) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 1062937480237908000) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 128655344124076) (lf 131954818531374) (lf 128655344124076) (lf 128655344124076)) (node (lf 14295916691) (lf 8781280757807751200776) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 8781650066171335786528) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 774704907479523460) (lf 837756401773658142) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1466515) (lf 1135043461646352504) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 9445777875628221857800) (lf 139103053766869) (lf 139103053766869)) (node (lf 1121531563521933496) (lf 1071986461069115472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286173) (lf 1080987066072563736) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 16577151002) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668512) (lf 8707863078881247084556) (lf 140752589668512) (lf 140752589668512)) (lf 70927023808577)) (node (node (lf 123708011454609) (lf 6862999535715749363752) (lf 123708011454609) (lf 123708011454609)) (node (lf 116561924391044) (lf 135801497845808) (lf 116561924391044) (lf 116561924391044)) (node (lf 136904835670185) (lf 130856782774366) (lf 136904835670185) (lf 136904835670185)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (node (lf 15906218125) (lf 1080969476167958586) (lf 15906218125) (lf 15906218125)) (node (lf 103367511432038389123694614) (lf 7305604282303086018568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023669) (lf 8191345257408394657840) (lf 2023669) (lf 2023669))) (node (node (lf 96767761850504) (lf 1135001673762045996) (lf 96767761850504) (lf 96767761850504)) (node (lf 2023609) (lf 999873890375589896) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 693631313797922828) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846250171) (lf 9445804950002544263272) (lf 16846250171) (lf 16846250171))) (node (node (lf 87971467575436) (lf 9297933718055750565916) (lf 87971467575436) (lf 87971467575436)) (node (lf 95509714830349899516968988) (lf 14765416540) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15638241507) (lf 129752707727386) (lf 15638241507) (lf 15638241507)) (lf 141304224751857)) (node (node (lf 6778331141) (lf 1080969474959999016) (lf 6778331141) (lf 6778331141)) (node (lf 15638012103) (lf 130853897093180) (lf 15638012103) (lf 15638012103)) (node (lf 1958123) (lf 1062934181703024666) (lf 1958123) (lf 1958123)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 1144046259633373248) (lf 16040583343) (lf 16040583343)) (node (lf 8120967193) (lf 792708306576998408) (lf 8120967193) (lf 8120967193)) (node (lf 8121131061) (lf 1071984262045827132) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642899) (lf 126457260146790) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 720652914179440652) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194654) (lf 7305703363693911605260) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224719069)) (node (node (lf 122608365609119) (lf 1135017067730141212) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 135800021450778) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 127555160834096) (lf 131407277777123) (lf 131407277777123)) (lf 3383707)) (node (node (lf 15503515783) (lf 9298167911833444024360) (lf 15503515783) (lf 15503515783)) (node (lf 128657491869900) (lf 120958292295760) (lf 128657491869900) (lf 128657491869900)) (node (lf 9298240007368016167116) (lf 8781713113267584204826) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 1134999473396146216) (lf 110512261243017) (lf 110512261243017)) (node (lf 132504104607917) (lf 1080989269256601686) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846151899) (lf 990866690986868744) (lf 16846151899) (lf 16846151899)) (node (lf 974935) (lf 8781695123058330501190) (lf 974935) (lf 974935))) (node (node (lf 101165808427144) (lf 139654084034686) (lf 101165808427144) (lf 101165808427144)) (node (lf 1531963) (lf 1112510063635562508) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 8560181039900245147660) (lf 8657838173) (lf 8657838173)) (lf 141304358985951)) (node (node (lf 88521357631641) (lf 1080958479172468766) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744817) (lf 1112510064977739808) (lf 141300197744817) (lf 141300197744817)) (node (lf 1621353597059760168) (lf 129755660517446) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3293455)) (node (node (lf 101716705222793) (lf 8265006130714777223212) (lf 101716705222793) (lf 101716705222793)) (node (lf 778319) (lf 1071984266676387944) (lf 778319) (lf 778319)) (node (lf 132507192058031) (lf 8191246169420499304480) (lf 132507192058031) (lf 132507192058031)) (lf 3260753)))) (node (node (node (node (lf 9518817198302440767492) (lf 3228009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 4094042157) (lf 1080966177230372916) (lf 4094042157) (lf 4094042157)) (node (lf 1744981) (lf 96766150443016) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 8781713116566119088160) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 918828892453707908) (lf 783718703803252776) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11363716799950966136882) (lf 1112466082901360648) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123709890928797) (lf 87970325725196) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615723) (lf 8781650099156684619868) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537051025421) (lf 6641584557038233780252) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 16577331248) (lf 35738221977645) (lf 35738221977645)) (node (lf 7181492323) (lf 8781695091172493295628) (lf 7181492323) (lf 7181492323)) (lf 70926620958785)) (node (node (lf 8265006124671624741008) (lf 1080962877890134056) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630279) (lf 1044931878560006192) (lf 1630279) (lf 1630279)) (node (lf 9150666052578913616040) (lf 140753327095916) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424553))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 9298167921729048674362) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568553951382) (lf 8559982879317617229832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 8560289146082511536176) (lf 2007219) (lf 2007219))) (node (node (lf 10109185075051814371347) (lf 109963243552820) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564839) (lf 1062924286836965384) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 8707556834106585333772) (lf 69825364451359) (lf 69825364451359)) (lf 68727732019293)) (node (node (lf 120957017759884) (lf 7084360458003596869660) (lf 120957017759884) (lf 120957017759884)) (node (lf 4362592287) (lf 15570722920) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 108862389141536) (lf 16443580645) (lf 16443580645)) (lf 141303956250849)) (node (node (lf 10773348923201055637508) (lf 963880282695057448) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 127556839325832) (lf 990900775847247923) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792429613) (lf 8191246166121964421146) (lf 68726792429613) (lf 68726792429613)) (lf 3506487))) (node (node (node (lf 1188972293469052934) (lf 3359103) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 35737416622121) (lf 131956429357152) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549304248956272664) (lf 8707655911099364409352) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712114405) (lf 1062958370958999622) (lf 16712114405) (lf 16712114405))) (node (node (lf 7895918115861830975622) (lf 131955623592020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94300641436780481642561560) (lf 1112485874379390988) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1843297) (lf 8560081960708442816524) (lf 1843297) (lf 1843297)) (lf 1153060609606975724)) (node (node (lf 999903581619609750) (lf 9371954881531346681884) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9371810785588751483038) (lf 1112516661644951578) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143526599) (lf 13288128572) (lf 131407143526599) (lf 131407143526599)) (lf 3260681)) (node (node (lf 2751782921) (lf 1135039058768003112) (lf 2751782921) (lf 2751782921)) (node (lf 15906611405) (lf 135805256138832) (lf 15906611405) (lf 15906611405)) (node (lf 9298226494919463764140) (lf 8191147090228696973344) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211591))) (node (node (node (lf 7379454317793297612932) (lf 711652313672171544) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607889) (lf 1080989269927690336) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956933029675162) (lf 1071931485487497224) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023639) (lf 9445804931310846591046) (lf 2023639) (lf 2023639))) (node (node (lf 50031738724379) (lf 1080958478769815576) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 1112511163147206668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313249) (lf 990868890010124300) (lf 70925010313249) (lf 70925010313249)) (lf 140204578824415)) (node (node (lf 88521357598865) (lf 1080969474288910366) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197695649) (lf 1071944679626792992) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789404901) (lf 14898937936) (lf 132506789404901) (lf 132506789404901)) (lf 3162395)) (node (node (lf 828759099802173576) (lf 131954818514988) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16040845519) (lf 1153052358504087662) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 9445624766435030515744) (lf 140203773452463) (lf 140203773452463)) (lf 3227993)))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 9298023803242437673012) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443482325) (lf 120955406614536) (lf 16443482325) (lf 16443482325)) (node (lf 1085498367919587504) (lf 8191246178216592326704) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 148439304618014) (lf 109962438246440) (lf 148439304618014) (lf 148439304618014)) (node (lf 16376045746) (lf 74770817638408) (lf 16376045746) (lf 16376045746)) (node (lf 9298167940976811344076) (lf 9395896332) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 9445777921807710224476) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129505521677) (lf 1080956280014962716) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311917) (lf 13288128563) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 9445804899425009385484) (lf 15504007331) (lf 15504007331)) (lf 141304359002361)) (node (node (lf 1859747) (lf 7084387486198430908456) (lf 1859747) (lf 1859747)) (node (lf 98531217821735768159698950) (lf 108856349261875) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255283307) (lf 7305703371390492999706) (lf 8255283307) (lf 8255283307)) (lf 3178801))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 131954818678848) (lf 7449600047) (lf 7449600047)) (node (lf 8120885333) (lf 720650711196762120) (lf 8120885333) (lf 8120885333)) (node (lf 2056419) (lf 8781695110963702595632) (lf 2056419) (lf 2056419))) (node (node (lf 2080579607) (lf 864793392700719162) (lf 2080579607) (lf 2080579607)) (node (lf 2023575) (lf 1153019920025387016) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 720652910220017676) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889361469)) (node (node (lf 2214846487) (lf 7084387479601361141788) (lf 2214846487) (lf 2214846487)) (node (lf 4228243487) (lf 15973376110) (lf 4228243487) (lf 4228243487)) (node (lf 57731273482311) (lf 127554087092256) (lf 57731273482311) (lf 57731273482311)) (lf 9482770506747171569856)) (node (node (lf 6912548903) (lf 8265096200508301541416) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 999907980940656710) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 999883785980477466) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391803))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (node (lf 1369129474381430828) (lf 136355549610104) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6241869851) (lf 1044909887320457224) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 8560280150977884684358) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825475609) (lf 1026943870007279712) (lf 3825475609) (lf 3825475609)) (node (lf 16711622837) (lf 891789696731340812) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051105) (lf 891789696731414540) (lf 53332690051105) (lf 53332690051105)) (lf 1153060609204256988)) (node (node (lf 35736342749213) (lf 9372062967922403770396) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567473) (lf 1112485875721568288) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870068535266164902) (lf 15570108476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244301)) (node (node (lf 3825541129) (lf 9372080988917983051816) (lf 3825541129) (lf 3825541129)) (node (lf 5436465223) (lf 999920069864292403) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 891800691847692320) (lf 61030076833839) (lf 61030076833839)) (lf 3342663))) (node (node (node (lf 147336437276676) (lf 131951597060120) (lf 147336437276676) (lf 147336437276676)) (node (lf 8855301943827497287824) (lf 1144046261780856928) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 68725987057693) (lf 8707854069482969071624) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034745) (lf 1071977664975962192) (lf 8658034745) (lf 8658034745))) (node (node (lf 102815008792731) (lf 131954818351128) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845856923) (lf 1112516660705427468) (lf 16845856923) (lf 16845856923)) (node (lf 70925010214945) (lf 1071933684510752780) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099733975230)) (node (node (lf 106113677893785) (lf 6641602578033813061672) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231119008) (lf 135801497681968) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136904835915977) (lf 17180917840) (lf 136904835915977) (lf 136904835915977)) (lf 3440927)) (node (node (lf 1044936280432255112) (lf 9371909854331165917228) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 22549241934) (lf 6493884492663606050824) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762366017710) (lf 1153009474127659040) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3277149))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 15772115117) (lf 1135039059036438572) (lf 15772115117) (lf 15772115117)) (node (lf 6107586579) (lf 8190984947447971807240) (lf 6107586579) (lf 6107586579)) (node (lf 132507192107241) (lf 9445723845626832846880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95118293082253) (lf 864776900026302492) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482931) (lf 1117024664285020260) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 9445732839631948070920) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153058410315284712) (lf 1062977062656868432) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 981886983952629915) (lf 9150539907251877609496) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311931) (lf 1152998479011143692) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668572) (lf 8781641047976964751372) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841377)) (node (node (lf 106113677861009) (lf 8412490009113151242280) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369674957) (lf 96762392371248) (lf 15369674957) (lf 15369674957)) (node (lf 136904835899561) (lf 140752253354076) (lf 136904835899561) (lf 136904835899561)) (lf 3277089))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 59927477723149) (lf 1135039059573309492) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376054855) (lf 140746616209416) (lf 6376054855) (lf 6376054855)) (node (lf 811091) (lf 999895880608383024) (lf 811091) (lf 811091))) (node (node (lf 87970662154376) (lf 1134999474738790440) (lf 87970662154376) (lf 87970662154376)) (node (lf 1564857) (lf 990866690986631176) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 130851279847436) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816747) (lf 8781713150650979549278) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506840682651) (lf 6862963500321660567580) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570745373) (lf 974928) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 10335420442) (lf 7315726437) (lf 7315726437)) (lf 141304358969569)) (node (node (lf 3557138473) (lf 9297996775047603634216) (lf 3557138473) (lf 3557138473)) (node (lf 1035941177416278150) (lf 135804450734140) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941739) (lf 8781442897289941483546) (lf 1941739) (lf 1941739)) (lf 3375413))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 9371954901322555981888) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967253) (lf 8707583853505326350344) (lf 8120967253) (lf 8120967253)) (node (lf 1728691) (lf 1044956066809086012) (lf 1728691) (lf 1728691))) (node (node (lf 10268893319) (lf 1135012668878323776) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 1112473779751305228) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 8707583855704349605900) (lf 140202699612375) (lf 140202699612375)) (lf 141304224768221)) (node (node (lf 88521357615255) (lf 9298023790048298139676) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114341567) (lf 891811142845382682) (lf 17114341567) (lf 17114341567)) (node (lf 108203214755541699262988326) (lf 11811815472) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195139)) (node (node (lf 11745419427) (lf 9150548923247225389096) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 1112519963132674118) (lf 1794255) (lf 1794255)) (node (lf 139104396091565) (lf 8707863086577828479002) (lf 139104396091565) (lf 139104396091565)) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 864783491928686632) (lf 92919001391241) (lf 92919001391241)) (node (lf 132503030849681) (lf 1144046260975550548) (lf 132503030849681) (lf 132503030849681)) (node (lf 16846135515) (lf 8560181037701221892104) (lf 16846135515) (lf 16846135515)) (node (lf 991351) (lf 8781650087062056714310) (lf 991351) (lf 991351))) (node (node (lf 87971199107208) (lf 1135032460087623780) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711622825) (lf 135799081926668) (lf 16711622825) (lf 16711622825)) (node (lf 53332689952801) (lf 891789697402585100) (lf 53332689952801) (lf 53332689952801)) (lf 115457138711704186634616894)) (node (node (lf 10625756967207516225564) (lf 7822194193255813709854) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241696) (lf 98417028759584) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500754985) (lf 120959567364166) (lf 66527500754985) (lf 66527500754985)) (lf 3211535)) (node (node (lf 97318121824393) (lf 9297969755648862617644) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 1044957166320730163) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 1071944679626866720) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 128655344107682) (lf 1080987067548958766) (lf 128655344107682) (lf 128655344107682)) (node (lf 14698602707) (lf 9445363544462503018504) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074417) (lf 9445732852826087604256) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 918820095555379332) (lf 109961767157790) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1482805) (lf 1144050660901109880) (lf 1482805) (lf 1482805)) (node (lf 121510733455517) (lf 9445795890026731372552) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315186360) (lf 1153052355081388112) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143888236557) (lf 9150593950447406153752) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064438813) (lf 12013797408) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589652128) (lf 8781650055176219508748) (lf 140752589652128) (lf 140752589652128)) (lf 70927023611969)) (node (node (lf 8264866511433774596240) (lf 7084360464600666636328) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125358017413252) (lf 990890336124108848) (lf 125358017413252) (lf 125358017413252)) (node (lf 8855486620552901755048) (lf 129757942218856) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309861))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 130304007577741) (lf 9298023806540972556346) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631495) (lf 693629114774667272) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 8560280138883256778800) (lf 2056437) (lf 2056437))) (node (node (lf 792721505079361672) (lf 864786795630952494) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1564851) (lf 1044933528968298504) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 8117261023746805940236) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846119099) (lf 9445804952201567518828) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084556) (lf 9371720694350722990108) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564735) (lf 16577691740) (lf 1564735) (lf 1564735)) (node (lf 15906676963) (lf 130852219371546) (lf 15906676963) (lf 15906676963)) (lf 141304224751809)) (node (node (lf 6778429485) (lf 9150449844055423057960) (lf 6778429485) (lf 6778429485)) (node (lf 13490512009) (lf 130849870561340) (lf 13490512009) (lf 13490512009)) (node (lf 1925347) (lf 1071941381091983386) (lf 1925347) (lf 1925347)) (lf 3408183))) (node (node (node (lf 1188963496369373188) (lf 3416479) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071961176731410598) (lf 1008923977697722454) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549304248956272724) (lf 8117360100739585015816) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389566565) (lf 990900775847329862) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546503) (lf 16107765904) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 792710503654096908) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161129118) (lf 792710505600253964) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224653533)) (node (node (lf 855771900802187414) (lf 1080987066340999196) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819226783) (lf 990890334647713818) (lf 12819226783) (lf 12819226783)) (node (lf 128108608643271) (lf 129754184122416) (lf 128108608643271) (lf 128108608643271)) (lf 3178761)) (node (node (lf 8486285992611741450374) (lf 1080989266169593896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810637) (lf 120954265763920) (lf 1810637) (lf 1810637)) (node (lf 9298240007368016167084) (lf 7305703374689027883040) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3522881))) (node (node (node (lf 6198790635083801870468) (lf 131952938606636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132503030833297) (lf 1080990368768245846) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967070875) (lf 999873890375827464) (lf 14967070875) (lf 14967070875)) (node (lf 2040055) (lf 9445777909713082318918) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 6346382606463792283672) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 999876089398845452) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321697) (lf 8707754992490189996044) (lf 6510321697) (lf 6510321697)) (lf 141304358887647)) (node (node (lf 88521357631633) (lf 9150359766565317345310) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197744801) (lf 1044923081459916832) (lf 141300197744801) (lf 141300197744801)) (node (lf 13282196222757368004648) (lf 130855172161606) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326223)) (node (node (lf 128105521225897) (lf 1080969475228434476) (lf 128105521225897) (lf 128105521225897)) (node (lf 909391) (lf 1112519965414375528) (lf 909391) (lf 909391)) (node (lf 140203907735759) (lf 8560181050895361425440) (lf 140203907735759) (lf 140203907735759)) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 3288702989) (lf 9297996781644673400884) (lf 3288702989) (lf 3288702989)) (node (lf 6241820755) (lf 9127297032) (lf 6241820755) (lf 6241820755)) (node (lf 141303419347121) (lf 1062946276330930224) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 148437157003270) (lf 810740301567524904) (lf 148437157003270) (lf 148437157003270)) (node (lf 12349513906) (lf 12013600776) (lf 12349513906) (lf 12349513906)) (node (lf 139103322218701) (lf 96766418878476) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615707) (lf 9445732885811436437596) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069837) (lf 6862945485923151052828) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 491571) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 9445777877827245113356) (lf 15504023779) (lf 15504023779)) (lf 14167680482238421467232)) (node (node (lf 8265006124671490523280) (lf 9150395800859894513704) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027736550504854511682) (lf 1112518862144634928) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 140753461313646) (lf 1925227) (lf 1925227)) (lf 3440943))) (node (node (node (lf 4764803079) (lf 3391859) (lf 4764803079) (lf 4764803079)) (node (lf 4228259887) (lf 1135039059975962682) (lf 4228259887) (lf 4228259887)) (node (lf 1108003719927611542) (lf 8707556831907562078216) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 8707863098672456384560) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 1008905282241953844) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 1112518859460280328) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 8781343810401557757964) (lf 69825364418591) (lf 69825364418591)) (lf 68727732019261)) (node (node (lf 1302559) (lf 900818891990007836) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 15839158380) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 10738073632) (lf 16443613413) (lf 16443613413)) (lf 141303956250817)) (node (node (lf 10773348927599370584068) (lf 1008916278968844328) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 745551) (lf 990900781685899334) (lf 745551) (lf 745551)) (node (lf 1639378441399517284) (lf 8560181047596826542106) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522871))) (node (node (node (lf 1188972293469052932) (lf 3383707) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 35737416605737) (lf 1117015866312949856) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 8781442887394336833544) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 1071965570347958342) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253401) (lf 131955757809750) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 76969840893964) (lf 12953526453) (lf 12953526453)) (node (lf 6510338141) (lf 8707655913298387664908) (lf 6510338141) (lf 6510338141)) (lf 1153060609606975708)) (node (node (lf 999903581552459926) (lf 1117024659453181980) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 1062947928685772826) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 655420) (lf 131407143297191) (lf 131407143297191)) (lf 3326217)) (node (node (lf 3825606697) (lf 1144046258022760488) (lf 3825606697) (lf 3825606697)) (node (lf 14832738445) (lf 130853897093200) (lf 14832738445) (lf 14832738445)) (node (lf 9298240007367613317292) (lf 8560081971703559094304) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3227975))) (node (node (node (lf 7379454317793767399558) (lf 756688309945958424) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 7084346957107568115856) (lf 1080990369439334496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1810525) (lf 1152996279988125704) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 999920069864292432) (lf 2039929) (lf 2039929))) (node (node (lf 50029859659795) (lf 9297969744653746339864) (lf 50029859659795) (lf 50029859659795)) (node (lf 11585104751532957909018) (lf 1044912086343639052) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838161) (lf 999876089399083020) (lf 8657838161) (lf 8657838161)) (lf 140203773386943)) (node (node (lf 106113677910161) (lf 131954818400286) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197630113) (lf 1071955128343183392) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835916005) (lf 15570108496) (lf 136904835916005) (lf 136904835916005)) (lf 3195163)) (node (node (lf 1044936280432255142) (lf 1080980470344876076) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 130856783569094) (lf 76974940848136) (lf 130856783569094) (lf 130856783569094)) (node (lf 131407143362735) (lf 990879885126402080) (lf 131407143362735) (lf 131407143362735)) (lf 3539291)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 131954818580532) (lf 59926672416781) (lf 59926672416781)) (node (lf 134155184283858) (lf 122054918258696) (lf 134155184283858) (lf 134155184283858)) (node (lf 1153054011731837104) (lf 8560181059691454447664) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88520417976457) (lf 963862688898400296) (lf 88520417976457) (lf 88520417976457)) (node (lf 516153) (lf 98415417982984) (lf 516153) (lf 516153)) (node (lf 8265136760400524181660) (lf 120955675049996) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114833147) (lf 8781713149551467921500) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384602653) (lf 9150341751067296202780) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311901) (lf 13289021510) (lf 68723839311901) (lf 68723839311901)) (node (lf 1053968771944571042) (lf 87971265249306) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304359002353)) (node (node (lf 3020234787) (lf 8264979106917989695528) (lf 3020234787) (lf 3020234787)) (node (lf 127007083520135) (lf 108863664209980) (lf 127007083520135) (lf 127007083520135)) (node (lf 13355992209000642732130) (lf 792718202181648410) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3211569))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567662002214) (lf 1117002671636545600) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167513) (lf 7305631303900850290696) (lf 5839167513) (lf 5839167513)) (node (lf 2056403) (lf 8781713125362212110384) (lf 2056403) (lf 2056403))) (node (node (lf 5838675991) (lf 131953878761530) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 9395658764) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025195735) (lf 720652911562194956) (lf 123710025195735) (lf 123710025195735)) (lf 68727329366109)) (node (node (lf 4228128799) (lf 9150422815860589019164) (lf 4228128799) (lf 4228128799)) (node (lf 8523341871) (lf 15972884590) (lf 8523341871) (lf 8523341871)) (node (lf 61029942616135) (lf 129753110380576) (lf 61029942616135) (lf 61029942616135)) (lf 9482770506746634698944)) (node (node (lf 6912598055) (lf 1080980470076440616) (lf 6912598055) (lf 6912598055)) (node (lf 1486246157188972610) (lf 1112511167039520838) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1639378441399468076) (lf 1044919782925271066) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3440955))) (node (node (node (lf 110511187370119) (lf 3277185) (lf 110511187370119) (lf 110511187370119)) (node (lf 1369129474381414440) (lf 138554572865660) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6376087579) (lf 1071931485487333384) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 8707854103567829532742) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410057) (lf 131956428898400) (lf 3825410057) (lf 3825410057)) (node (lf 12953526441) (lf 891811141905858572) (lf 12953526441) (lf 12953526441)) (node (lf 6510338129) (lf 990868890009960460) (lf 6510338129) (lf 6510338129)) (lf 2089087)) (node (node (lf 53328528793629) (lf 9372080982320913285148) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862567457) (lf 87964957171744) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870067985174806694) (lf 15838576700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260685)) (node (node (lf 7046897705) (lf 6862999537914772619308) (lf 7046897705) (lf 7046897705)) (node (lf 6376005711) (lf 999920075568562268) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 990879885126238240) (lf 69826438291503) (lf 69826438291503)) (lf 3162443))) (node (node (node (lf 147337511018500) (lf 1134990678645768216) (lf 147337511018500) (lf 147337511018500)) (node (lf 434227) (lf 9298276029010826690656) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 8781641045777941495816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8121032761) (lf 1153042459476590672) (lf 8121032761) (lf 8121032761))) (node (node (lf 120409073885339) (lf 1117002668952191000) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004372998078618) (lf 1071933684510515212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490653) (lf 1152998479011381260) (lf 141302345490653) (lf 141302345490653)) (lf 9445881518900173848766)) (node (node (lf 123705863938201) (lf 6862963506918730334248) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231053472) (lf 891809487940640816) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904835915945) (lf 122060555403356) (lf 136904835915945) (lf 136904835915945)) (lf 3490079)) (node (node (lf 11745468579) (lf 1080987067414741036) (lf 11745468579) (lf 11745468579)) (node (lf 184724396580942) (lf 630578718649188360) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855513644349823500462) (lf 8191345248612301635616) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293533))))))
set_option maxRecDepth 524288 in
private def p30419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eda3c3c73f1f861d023bbc8490eed1d563aa87868ff716bc7e547838f061fea80ac6830e85404e3a8901190921d6a5d3cba3174e0afa807c0db01ce21f2806c3611ac53aee1448ebaa0171aa437e50098d8616ea803cef904b940163a8804e85ff0a241a582fea00713d4241500185120bfa21bc675086d3ffe35d86c31c0d3ff61ad825c9ff71d6c42487511ff3036c0274ff78b6219227dac3e91f690cae1ae832a901b21144064ff58b5a08327f9cc9d024235ca3d2c7c70f4920de2048648901320dc315477f90121dfa7f8c6bb1af93fbe7ee86489fdb04446934feb8a4216e23aac82f0ea93fa62018fe789023f967d287e89fc704c40474821904221243f44fdf879e3e7a7c5cf8b00fd015e1e78fde80ab015c00080549fbf3f7c24e4fe1883a106c7ec4fdf883a106c7ed47f3908a1fca7eec5af07991e062d885af0c911dd63ba88470f013d362318f4c8f131f1c3c44fdb9fb20f3279ec6751e793f662d585a90c913f5e35e8e5e9fab0d6c0b34fd39fa2395c1f58e509fa30f841ef8e669f9f13b423f4ed39da620827e6c46f020d3f2e0ce82109eef140c7bb4fc98dee133a7e3c6310c7a1b6a7e2c6ef0c013f0e32986da9f83118c7cf47c390921f0a7dfc9a7060226627dec4db09053eee16f837a9f730d5c12e4fb7879608427dac3e31ac93ece0ed852703693ec620a84849f5f11bc0854fad843a086c6774fab8f8e1d8a7d4c82f0f0d3e9e2d6823104193e9642487fa9f4716b43004fa189f2100a7cfc5ad07993e7623184ce9f37118c37784ff099d3e6627884029f2f197436a4f95823e120a7c9c7e91f1d3e462d682109f1f13dc2014f8d88de04127c5c7630f8e1fc42014f898256023a7c3c02700fd3e16201825f1f071e8c3f74f8187723db27bfc6750ce2134a7bec6750ce213227bdc02700a11de641787789ef318443004f778dde133a7bac02f00e93dce02283af074d3dc60ed8efc9edf3d0c1b34f6d9ec601fa7b5c6c3044e04842dd8ec101013da641387fe9ecf0dbc1ba82be9ecb0a3414580229ec73b042dd4f6189d613e46ff4f5f89d634027aec4eb1d213d6e2a883ad074d17c63a185f10e791e8e40387a29eb33d647ad84df09d63a5a7adcf591cfe135c7424f5989c213dc2768e769eaf006475ec3d90129070675e82bf074e0ea40e083f10046104421a4eef87aa3bba7aac07300e20b940744f5389e6100a413c807104d13461e98094899b13441e384cc8bdf0f241e584ca8bd317bc2f483cc9ea3033421a4f238ce20d3479146fd8ce21bf27a7c6a50da90a6614382db05311d963b288470e9d3d3628084a28fcb1f941df4f4b80fe3d261fd8f2b8ec61f1c3f8458d8cde16323a9c83d0ea51a3e337868e90ab3cac42a4f478ece3d16424882085eb0a0417a4f438f92215e42b88549e83117c0a180f89e7f06041bf48138fa6207a2c6c58d10253cf620484369e771f5c41e87689e73200c42387e69e6f19ac2938eb08f5721143d547bb90ae1eea79ac52b0c91054e0a982949e6719bc2c386889e4319bc7904f318c7e1b5a797c3510bfd0a5613f82948cbf19c434f86f885af0a1c16b865f05313cb60a18d1e9e57215c41f4f298b8e1b62793c7cd1087211442148338cb61b5a14ec28705391ea60878d2282a71ea4420415182a20adc0a9478390921e0a3e7cd23022e35623a5c74b0f9d203e419880e906b19bc32c82dd0d111d363a688350c553c9628b855a8f53213c3d44f238d561bf23d6c74d0f5a0a8a3cac7cd108a1e52790c6530d113c7e331829a9e3b0a2433886ab0c910a6e143829a9e371a64179c28105e53c6634f86fa9e2f030c07546dd88d2041214bc287052d1b6636e862f0db1246648c898f0616267278ac2cd058e263a789c6750192102421a4f118cde19544834f0f8cb61b6c786c63d0a713c163378f049e17197436d4f0986663b3e1b482a31d9e1f22484c66f12110e0633981c90a3a1562076c62f0c7e107a073c0ed0556039a1bfc381054e0dfa783c6cf0e861274782c2e70cae1a32781ca49151a1c245474eb98256271e018808e902f0dcc1b682be8e931d2440b49c385be07ec4e0c2b506f526f6171868e921f00c475c490b80620f4c048481385ce1a3a2aec8211092204a0fec1c50ab907e60fc82a903f9241e173868c920b2414483890b0876243a4ddc2e90d1d2426174868c888f111c4e389cb08762702223c447138610f44de44478882111c4dd49059206242421e89049207110422389029e03072c28b85589dff19543434efd8056085c03f8efb84b63be63ad88490f3d3bde12285fe9deb1d7c3fec82f0ff93bce20586489de300a40f080509ddf169c1e64eed833a1922775c22d0ba11e3e403878e9dd311ac3244ee7807a3b9611c809a9dc711bc1e6478d80561e3403f4ee183b23b7e01b80509dbb007c00d8edb83e201ca76cc2e503ed3b5e42788368fa7211c3e94ed58f163b4e42487509da30a8c3d38ecf90ae1eb2766c03d01353b2e3ac8ec9908e1d92763c0e3057d3b1642387749d871ddc42487669d83209c40387608f1b06d43ae883d0f193afe29385b89d7b19cc0e282be9d770d3435582fe9d730f4c1c74eb785ca032421b81ef01d60fc4022806d074d2a2e545856513a53ad60e2855883df032421a41e983de07a415f4eb3808e0eaa758c5130a89) (ReplayFast.packedGroup 6 0x262889c5a7045618542e85111807a0fa409c810f1d970264765807ca21f16642dc510d8b423b8a885c021041544260f08edea20f036c7a851058b5a3b8a427c3f3109d440e26d847ea20300c487fc22d09a143f6016809f011d1d963b28050a1f70f64051822f012543e62a983a8a1ef085c03f50f5833a147a879c3d10a663cca03cc0a500f143b621390ec8483090410550f187da050c04e41e78d4a0bfa0e0c1c103cd43be28284a2a1db0f9c29f8396a1d716942d18648a1d3198c14e50e78c2e1b3c2e950e5873608cc29d85fea1c71acc23f50e187a20f3286fc67b0e2d437623982fd0211436e1f68f06a1b308ac2e84fc98b420fcc3038fc8a18b0fb486250d7815207e444e50d58b42411a869c39b1e763b32868c46708d24002867c217219b07647c390131ef5432e2d3822b04154326809807ea18f1b447e583cca18b050c04c509f8b4e08ac84f50c387b200b404f90c1845a024285fcecb1d9942f68088082a13b00bc84e50bb83da01ba85cc3d510771b3c2e641c18c160fcc2d080a5008a0f4401783af213a0e3403983a501ca038c78981c10dee092430041e7814a01141e8802f075e4274799838d00e614bc29981e70ab220ea85bc7672022020285ac0a3045e242a859c03500a142c61a686ab0e013cd62988f34a15f145c2ac480f87820f242e84771901e1dc2856c409086942ae2d0860b0ba141b61f7906ca153168430385d0a14f11642404ec781ca3b1a0d1c1a30e8920ee41d83a886930d2480047d9897620143ec4eed81fe11c42398eed041d42961e885370baa19741c950a38faa404403e50a18fa61d3a84fc3d10c2a14cc2e8509d875e0114038506b8c1a20ac377906aa1371bbc26450998d5e0bfa84bc0cb019e008a84acec901311de63bc876b0131424e3c581b4a1233d14847c6b90b7d423605182292116006c046508b84524072844c55107453b8e1fa8ee2a10f0e34842c6610a71420e2908415072542060228022a0ff0f2c415507d8d7216ea83dc09f20dd41e678983a4a0ef00a40ec8050a0eb109c3a787d3073141ce051906ea0e310541c649c787a6271a837c229121541b601a8ee4a0d70f2c2fd506986ee02940ca50679012202a832c7d1075a005c1c85063814a07c413e506186ce1ef43e5505f8c0a13341cec53b08420e7282ec3770c2209f282dc5bb20b30ef4241505788de20aa3a5c6550aee145c29c462b8e9618aa82ac0e303d9414e0178045075e01ca827cec508ba413c07c50518e8e216a827c0110f61413629f839a86e30dac1b8504b804e01f2824c1e904f93f461f98fc98aa217fa7cdc03501313dde10f8f869eb70fcc1d24f51806a013a783c03501353ade03f800101353ac601e8e83884e0e62481c2391d9921860a18f410013002404c485f8b3208e42f2484f8aa20e9a0f6c1e703da0afa426c03d0731212601a88478eb23b2404d4845879e3cca41ec3d51e0d20ee2048eb690730f74811482f87ba0ff2415c3f51eed20761fa8fc88d031134481454b8cd63ac22a3c66b0a8d152633585488a8b19ac2a542f78cd61512140c28105ed10b6336842c8ccf199c34046e78cd21b9a374c6690dd11bae33486ea8dcb19a4372439d87060e721cbc383072d0e6e1c1839a87330e0c1cc481b9d0620561ee8fd08fa30fcc7ad47c787ea3e6a3e0c7d10f811e6e3e8879a8f7321143dc4747908a1d1a05ac84501690b563e382d48f231f1c3c8476f8f8e1dba1dfc849077d005642480148f1721243c54809909e2022403c84f10991ef642787bc9007201c43047c5900e1f123fbc82f10bd1fd641e88148fc720f43fa47d7907a1f5a3d8c8470f611d1642387448fc3211c41547df908e200a315c83b0c551ee641c862a8b3f20742cf47b59036167a230c7f708c10efe3f083be8f671f8c1df47b18fbe0efa16ac7b905a90a8e3da82a28ee31ecc15147478f620a8a05ac771016900563a380148e8b1d1400a4ecd87d23b32799c02f071d3c962088f509e3319c478c42e785ce3cca78ac6731e490b461688f14937719bc4dd4eff8cde3bfa4dec66f1379241e33789069e0319cc78041fd8ce607f237cc6710df11c0633887008df719c437d468d8cde1a32344c66f0d111a1e33786868dff19c437f40bb851a02ea345c66f0d15156e339855a8abf19cc2af4eb58ce63ad22acc6730ab107be33a81ee886719d421944358cea10d221cc67508713c462c38f10900b20bc402500580420814084475b80fe1d6c4249004a08f0fcc1e64fcb88ce3f2a822c67b11d105260f681e70292051c15f504387820f1c24f4831900e20c2820c52d0a6a192281fc6e10bc940f629385be86e30dc481a503b8d4a083a81cc7510ece013c04c80d7026e063a81ac041206940de1b5824904f940ae04f902aa06b010c15f4f8981460f5c7c450338a7e15aa818c3cf1d73028c75c502f85461ec44228797047d40b61fa84630a02132a815c3d7025640a6016808ea04f10fc0275023804e408a3abc7c70ead40961e78eb8a04701f43b1c7630f8e1fc41fe5021824e1b7280fc4e507fd01e60f8807780ee005c03c501d8b5a0914105501b8d86120a80cc0371ef5405e06d84ef02d53b5e01b8ff88f5f0a8c3158ed70f5d3f4e32d86da9f9711943244e839fa60f941f38e829f873da42de41f383e60afa3dbc2a30fa2)) (q (ReplayFast.packedGroup 6 0x71e33986710bf503ce340819106ee0dbc1ba83cb078e15f4079860d0e561814119824b09420644234846723d20d5c0c78463038e2d545d48adb01522e5c1098eb304ba1e743d08ec90ea643c49098c1e9d6730547598d46a427078c908c02921652e5e1e583c3012a006c1074adb88c60f2c1e190fd15b6329458d8213041e06747e58217172d2c6e6c590f10eda1e8c12e8d4e95b7118c1e58adb15ea3f2c0ce8b158462083a57acb1504ba1e7c3ce90111d922bd45be8b1a95eb43c457a4b7d822a020256dc3cb0426083c0ce8fcb04462df410f8ada97530f2c6c78d772422084c107819d1f96088c5d45211a42209746a652118f46483e3f7920b87c60ff25aac4690796482c6e48b551b4636fc6d58fcb043a0f8c0ce825d041e1e741188ec92056026c01a8c34a41711a41e583c7161a3f2c15f819d21ea083c109823120560e14693920b240b011c1d34eb3806a478a0e3c19108d2119c8f4818f07960a2c1078231010a3aca079c1910afa1ca4340846908ce47a41b78375031e0f2c1e3873b0bfe19c4119824b240a071c079820e9d67483c7b240f384261cec338819106ee063c1e38231205602140798eb307563d9c907c03323c62c92079c3cb241a3f2c079851ea41b0acc0258f6481e712840c8846908ce47a41ab8fcb0a5a0e140798469241a36dc8ea8dbea41b349c905d17f1b3a4654614517f84ba3ed43d1917ea40b1ca439d867108d2119c8f4837708ca118c1e58f25086a0acc0698fcb033a083c0118ec3810a08c2394c3cb078e1ca439b85fa8afb1a040c8846908ce47a41ba846508c619cc53089050afa10cc2a8868c8afb06441ba868108d2119c8f4867314c224142be85ed08c63b0c7e5868d0aa22d1e0798b5316962d1c21384df149d15f62be868c9d8719cc53089050a9a1a32535c25d22e23b324bbcec91d9903ce518894b01e625da532d0f114c73b0c7a04a619f221fec1458fca920b17d42f6873a8d0306441e583c7091a1b3439787230e6617ec9028449920a1a042248443087e2992224ca63089229aa340c44b0d02111453041c78042007c00d80d5038d482681a8074a40f109c66952058ce61194231843505663f2c2aa8432a40716641f087b0a4031bbc7bc519da33a0ffa8ffc21f0b7547f609b84caa3f711641ef83be894f00f41cd44a189420f0c25351f989d60fea8fbc10f043e02028a5d0111d92452c03e45d7805a175a7b1cf63010542ee76390baa3eb08b48f9c5a7041d42ee05290baa297000404c4795806e0e621b4c2c906d1175e1ec914a8b9f173c1e285d6838f008c7b281c7057d0da60f2879506d11a8635086a3079947c619f86e4a3df0ec4022884ea3db0f3c1e651eb87ae04ac24f4f059e223c141c849078e821cfc3298906a2f700ac293917a85eb1a7417a51e9868640028f3c33706cd479619a836681fb03f417f4f3987be0fe479c84b8a3c70f8c1fe919f013547862d085d2a3bf1a7c37e4fbd88b23ef23f2c14308be1f9404c51dd8146024a8edc46307ea0f328ecc02b044a01fa8ebc3e107f94756417919f1d99473e29f91cea3a7472c82651d1a1323e428e7c56d239b1d243ed51cba31620ba8c4c11d231246628e4c4f107f1471e2cb86b30ba547163d8881f0b751bee1e485ef09920d4c37d51c3824e11a424f51c1a33e0fea8d8c615006208bc29991b0a37f46ec8decf2b233146ee01391b9823a01f28dbc7531dad46d68c783faa36704ac87d51b1812a0e4c24d85d6a35f11a408451ad8dde143c2f7509b87ea426a84ad0950e9d46ae29990a8a3531b3c28284a3079617328d2d011234a1fa41fd51a7893a168e2d285a3083a106c32451a5806e1d643ae87d30ea60e64221804ea34713cc8d0c13923370f8c8cd83faa33f1dbc3f8519d8f621f9a8cdc7e71d923e6a8ccc4f307f51e463c88828a32f1f9c1fc51958052464e8849191905e463e3ab87f0a31b1b3c24e518b8fae1faa8c4cf2b00f9461e7f28486a30b16e48c1c821105d46067a285b8a2ff1fbc1fe517d804e45ee2dc8ec100fd45e641791779e5601fa8bac45d077d45ce12d809d22e33b243ce45198a32145c01183a9074e0fc4792516f89fe128a8b6c3f11e2545ae1f883a6a2d33b248ae5167803a01d20aac46f02a91f963b787e4a2cb106c21a5163876a243a76aced5036943061ec90c0a2c3145c32445b188da16c28afc46d08d6450a3d9c8270f65457601e83e90131456e3b79114a23b036c88e50f3876643ca8acc4bb08420e928abc4311ea93f6e1f98fdaa2ab08e404e428f805a0a3a772c3ef1dc9454e1eb8129011d454635c84f5090d453e1638666a29b1aac1a686faa29702848a4c22f0121451e204841ea28b11cc23891438a5e14dc32450a7a14e44548a0c76f100116c62d883cca27f10ec1cc513d82723e6a89dc1292271447601a911ca27308a404a5137884e294289ac03107a60a3e0508229012106c614781b083e707ac0f951338cb614e2898c4631ddd44be1f587b0a25b104421b50a789ba429a83ac3e520e944ae3a89011209544a62178412a1bb4374324504d87ce4132893d0eb07991dd622e813901f21dd40b24ffb806a3fea3bcc45d02721de407c51258f5a1e4c0f2512389a6132c890c6ef0a1d447e0a08164a23b0504271911ba22a44660b291179f521daa88ac3ed0282) (ReplayFast.packedGroup 6 0x2c675d8600810b209c907405980b2021405883cb0166123420e81d3071203cc15682e11f961d0c39e85eb21e903ce05981d307120214246841d01e60164058846708d20f2c07582bd1f9643d448281b683a702cc20e848d01e6021405881d30be20dd407582bd14ae030a0e9c0b3083a0214246846708d223fc0dbc29314c1031e51d8a3f088228e2059c0b3094204ac0db40b381e6016404280b108ca11a423183c30d661b3c24886cd10c202cc8468031012a0e4c10985210a7207bc31c819d0a2e030c0e9846907960f1c5308ebb0c09030e06380c30045074e11981f901ae02ec011803303a625bc6c781db088d25be2df88290f4a096c0ec81db23c631c20e9cd4f0b7e074c41187530052013a0e9d1e3189902ce02c86cd10c21b3c233846907960f0c1e380b303a60e4a430c3cb0c1a032c2be8fca81671b34367846708d20f2c1e3801b016619cc4308a6104163aec7bc823090c3091412682312002083a0e9c539033a145c059c1d30bf617fc75d80b283a7184438f82310c0a083c126900081e702c42328469078640ac071802f017603cc1c9838d00be0ecc011819d036e1b3c3668538836f0214058846708d212840e9829302fa1d0c2f886091f4d03ce23484650162038c05d802f01ca01640428467091a10744b7873d0e760d5c8f486090162016452981b7046602140e984692056118c079886092df19c43788a57206a008a430caf51619016605883cb051a0a24145863514a6083c1228861205600bc011805900be08c430488ce92cf0f8c04d486181620a9415980ea8e53076c4e740cb8a5a2182042c0cb01620ba4346866f14ae119c2348967025640ac0758f1705660adc06280c71f964004011854d172e1ca4042819292cf0ba4346860d0cde295c23483cb078e259c2bb85ff0bf6091475d820f0a6608c24b3ca57079621847e5828914a6083c12282310d9e2b6a430c54d21e9032e05882e90d9a195c32a84a115b604ac0654683843e055a0dbc24b049a3b1a07ec7e92415032e233846907960f0c1c583930036019407582b720023e44059c20f048a08c2058c0b10c620f1c1e5846908ce032c095849108ca118c0db80b304a203f4065846908ce09348008233021a21840598683043e02043b087a304a206dc058812b0922123c1e583c30462083c00d83930caa3ee42f8468390c202cc12881b701620f0c1e5846908ce032c0958491091e1a0c119824d200208c40ab820f00360e4c32a85f106ae2c6c6964683816609440db80b10c620f1c1e5846908ce032c095849108ca118c07ecfa71d76400407e82930c0a0adc15a80a90d06156c21a8045075e0e92430c469019604ac086846310c123c63f383fc90c332746508c930a230f8c17882ef89be465a059c1b7078611a4065812b0922123c08680b305de0ddc12286110e7e3aec7c8801b07250bc67628ec907da2182177cd47192e07fc1f1909681f71d8c03f40b388ce032c0958491016219540e981b70166123c07d42939d7647a439e40fb88d2118c6a58d21192e19540a18d4f0462089407d41d386ee18443a141b78162032c248848f0c122b6c32a8743030221f446a844b11d1065630491e081fb03f48f4819481f725bc4b3844b11e102ce0b880fd0be23e9a058c3cb0196123c5278a53048a338c52b8b15041e084c248848f0256043456d8ce304662d4c2348c9308c6325c2908ca108ae43c40a18a650ece003c0018285016602c43bb878b19322b0456180fb1f9606dc0da82ef05e21444162829303a61eba5a9c4691d86349c56d8ec316a60fb484bc763010114ae2958fca96a71194233846908c62d4c8a14ec395b608cc70b846508ce118c59891429c2f43c45328767000642f2671c6750cde112258aca4f14a60914065812b0796295c58a4b1b88c62c6a52bc28b033a3f2a529c8ff14c1293e23484670196124475d900123d21cfc39e82a70c1a1a3247fc3cb078e0d2e33986710c0903ce07981ff844a055e10b82211c2d03ce64b80cf8432085467140cb81e611a423188ff14a6032c1a58205212e055a065ca5311fe03cc527846908c6453c0ab82bd019e032c53081ff0045294e079846908c60f2c84c820f041a0a2c0ce824d02ae0af47e58a4f8d9a107425048ff88d203cc1e5801b11fe426410748ff803603cc23488ff048a474247fc031149e0f0c47f91a90461293e23180f308d2006c5278157057a0acc5298fcb0a2e0f1c232846707963b0c2ff82452286295a761c6090c22295e52b8031005e02a252bc19706ee40941184a538d9a19842504097806a025a527c34f06963e421b4c6c5100e216212ac33304aa06ec1b448ff8c22182400d80f308d2118c1e590991d863e440cb824d0bda1ccc0ab90f509420acc15e841d1f9523e647c8a4f11f6110447f4a4f888a110c52b48f9949e23e42268a52a29f0ae41a78a609d6709540dd8f088d030f8c04e40f38d02128420e80f29753137c5aac3df08012b6e1e583c30c121732079c681032211a423391e906ee0dd40c783c301e618248f0822d0afa29841258ada968f19348a74b358f76212a56dc46908ce47a4304857d07860f2c2e68adb08ca119c2998b3522852b6e05483cb07861734250856103ee2b6c02283851ee92b6e1e583c30b9a1284232846708d2118c2198385168e450a2bec3cb078e))) (q (q (ReplayFast.packedGroup 6 0x44c24052e387ae48fa922d2030fcd20b62cc87e9105a456c2f286df24894b8612f8f450f3d4b7e094810788d2041a96ec11f09ba42243c18fd4a5570f5c95552db86be059a96cc11b1a6d1ea608d87a8a5af117408b8482a5ab0f0c1e585d2a5a734e40908d32a5a30f8420052cf88ba116461952cd87c20f7c74a50d98b4e4362965c3e107ba37ca964c4d909e2383a963c67307554b161ea85cd07961272956c3c125594b0e1f38794a5830f7c22f87b0a57f117422c8dbca57b0a3414481089e2f0f8478b52bb89ce13f474b501f87be407a1a4c20f0692082a95cd011256f1fa45aa52b59e9201f2959c3c10792175293fc67501a20afa8bbc81704f140fe1f5903ea0ab49fc3f34f63814a4152759c2271ec518e61648eb28a3318e428c47e587da1f923bcc1130ef13bb61e58eec8eeb044c3ba4eb787c63ada84cc3e5213142f61f490bc89430fb48bb430f861e12828bdc22522f54ac61f091c8a0d70fd483552558a064952758c3e91d612df61138b7ca41b0ac490640598a0a01628d8c3d9236102d614280b4a4c70cdc93144a787d2129a92dc33b24b546362b2918c819716bc06542f586760bd282bc14b20ad2bd60188af494c30f4c53050f58b5e43d2957c0c91e793c9633a8f2485cf195417352ad8792174a955c469208d44c61f89130a55311a409384a2a54f0d8412e52a5868a093a951c7e91f414a862d385d2a53f16642f14f2f9e5e17ea81ad03500e14a7628b85791d694a6e2318501093d063e280818e89a300c42685299875e3cca94bc3dd1f75415694b807120aa01ca94bc04300823b1c0f68076a4a7138c21383e509753b9e01e83e924a63b9a77ec2391df94a568cc8f2b248d3b6e01783b31db54a4e1f191f8a5230fc41e65027a04e0e62947c3ed04663c1a81cc0352071122624483cca4db0f7c936528d806a4452945c45909051d363a6884b0d894a2601481d905b54a1e32b8686a50b0ef42dc5283a1ca1d3a940c5ad0c1e3bda91bc225246d49fe1c1845907ca1ec293ec7530fd647e293dc22d121549e601b8e82a4ef00dc3ac87d31d0549d624083df149f1ff452752738b4e082a800c3ed200149c601783af071949be0f09228a4db139c1fd526b87da0262885c5a7221544be2048432a237116489746038282446a2fec603079217f2741c3e51d0537861e885388bf3032407445f38be617e41e64d999b32050c6f052698d321b1214cc6650531196619d8658a4cf194414a52658ca61a1a1a8c3510dfd498e38492618d261b9a484c6551211210636288071081497e764800d0131485e1f79216a4b71a74373512b804e00d489580508cb31a7425886e685bb196416e40f9a4b603e292ec03900761d1a16ec2dd0d1943961f490e4a4b70edc04c525982520542470c67b11c1495e0e5824ea4ab1bcc0a684cea4a73cec82652519f4a120a927c84d0fcd493604e924ba2e20972924cf8304b9491e08e8080a48b1354267524384b60b2412e5241842a3ff291fc129012948f63f3882ea1ef00ac87b520787c600d40f19206a47741b476487e723ad48e6013923780fe48d680887e923ad48ce0a183888ecb1d9483652319d761332917c21521e148b68368239244d24161f68904a4570764914c0292425489e8b8825aa44b463c20152238d8e1922907c0291dad0b6e01b920f105d0a5e16d8296a42f485c04d522185f2082290fc03d2099487635e91c924373f942415219807204f404c5095a12a013a90bc76d1062179290ac01f07020e9a884c0292211014e8508052a4270f8c01a83fd241f463c028520787fa463c7bd51fd905e463c80c4edf806e3b7c850904ca3a308e477d8080828f02dc0a38104a36b0b6414b4ef59dea02025aac4d916a946a601783909ec71b0c2cc8f62a31b06f42898546a2ef05041c4516b827e3e6a8adc3e107fd21361f4884ca2b313e406d89eaa29f16841ea91db20160f3287cc85b0dcd439601e8ec90fa6439404d50f186b6097a85eceb1007a456c3ee5099806e109c3ec8398a11b117408980f8a113047c26e84592035419e1d98f32a02b419c2a5500188b21f7c76484dd222a05040199158909b1f4c764803d109a026421091fc9f7700dc1cd4fb9843e01fa7c0c52f0a6e3f2c24e4f79843e3e0278bc3e31af53b0e0648f5499c702e42094b978cba107a51fc4f901b628fc2014b5388c613fc8c64b1b87c2363258ac02713d52c3602490f895eb0f4c1c6440189ee1002264c46307e21322532c2711f752986018839294a70fec1099176949f1fb41fd4a3fa31e015251cc3f321110df6170837c93e30e941f8850c865b06a40d5832c93d700d41f191b5009d02ce01a80b293d30f3c1c949e78736462c1fe49e189f20fea2c5c58b03f1277e1e7896f805e0e4a493c3e9109924961f183fa920b050c7cd48ff8442020a430c3cf07151d6e36886cd1b291a0e249865d0da50d4e1a986fe8be310dc8b58434864310d4224430f86360c841878a10888f111c2508925060224a2250c447060a0c2c4f04389806a42540284293850e0a4c1c489e706262492223c92713be0c5c4f4438985260c34185892c85270a2414389eb13be0c9449340cf8d06033a0abc15719ad074e9038ccc836f1b3480a40f381e627c44f3830113d503ce07989e9061a2782079c3070632277a059c0270eb5) (ReplayFast.packedGroup 6 0x3bc0818139021e3e843f4914b0fcd040e42380ef254649a4040810d020525b61f18103021a02043ac90111d921fa404c9115026e25b48cc8b4e908f2a6401e80ef07c60a2c1448213044a2d5c081810d041200ac119884700f92a660778fb726de2a649f2c02722b14dbe7db80ef02064dbc3ac8ec927ca2a5c0b0c02702c14f961098a9707c60a2c1448f07046608229b7c10d20962a5a934d1d916ad3ede0308b1e92db0a24146932a81df2b0489a896d07c603bc7db8035152d3ede764828b05120a3404c809b026e08cc7db810a81df03bc585496d92da2b040779269161545a61eb828e958b2b144bac7e71ea525ce016908092db1f9c7a98b2c911b3b243f38fa091173b243f3919881df0abc15980ef029e45a409c888b05160a241438229041209941338b1912da25d418a897291170a24143888d11162c641848229111145a609c83e31f5e2c048b4913d01322a4c01993b2a2d33b2427c93209f5f0a2c144936e95e34f845894ac59d923b140044155826e0a241468ac50282042c2378af082070abc1598289051a040c0aa92bc97bf45a43ac4b4f85120a345a78faf17bd4f8e22183faa7c30a2c144822b23e54f7e1198f90a77b0f441d693bca7bb0f5486a53db8a12232a840c28b051a4202934c12927b1221e4a3830d1279018602293b280b7016c0308f64910b1944934488385120a1c44288830602221a9ecc46925793b0611291d91d82443a9ebc00d2405414608f9050a7ab1d0c39f86850de60afa9e9c8fb11fa1864286451b8a3615629e8c1ab034e443a9e7c02b22f1460e8c192faa79b427c60544618f6e11829bdc02b231114c608d937b010114ae298852aa30b16648c253cb8b32088c8c247f7878e129238dc71b0fee1fb295bd1fb256d4f26111910f26bf209c9af4ff980523fe29e3d36117fd4f163598486834b06943a252b1a56220849ad530fa61e49e29e1d1a500fd4f067e583cf09fe127439f841b0dda19229dfc5a721c14eee01593baa77b14cc1c553bb844a45e28a4c3d922913b7e01481e11dbd4ee635c935480a700dc0f0805320994ede82688130b714146361848686b30d6482853b5903e443a3c8c7910b714ece0178f64a76340443f4926ca75f1fb45aa53ad8cf629e29d5c61721b14ea69bd807ea74f4c3c87650e787920f04873530f8fae4c3a9d2c02b01f54e8e0648438a743208488747f58fea1faa9cfcb39166e0afa9cec13502094e6e27984d919854dce14b8076a67f2fc45f982be9e6318cc798406580ca4cfa0cbc3770a0a065a3e7c7cf022a048469452bb89e64aea27ac4f51ced047608e8d72a65b4dcc6094a5b94ba296c2b389b89b5b3b244784d9ba65a36b408d8d9aa73304746c1538ba71634fa910c3ef212942360a18d8a9c93090c9104009827200248464de59bca046c0908e029bcb379408e8e48a72f16b48ed5395844235729c9c2bb055203a29c8c2211a654e3e08e8d58a71b08846ab538b8236357a9c4c2211abd4e1e76487e7080140ee81d8348926f0c6449b53858456174a9c1c7b90ef93ef635e8fbca34b0f748d25381879612929bfc19b04214df61d883a4a6f740443f489e0902f1854407437d902e0df29bad36110424b42982c53b260910ee21d8926a5b34b646ab4247848e4dd29bcc6730cde164a951d01125454dde09b915c9def16b477b537584920afa9b9c11b182d101e203874ca6e3109c707536f848a3e429a3c6ef1f45058603f90110fd21d6476483e3268e3e6c0b089249f4709147d1536d87c61fa43f387eb20223b243a9904b1f36056c7a8536b89f231229b4c3770c32418a9b3c7d30f294d96144828b04214d8e09081151b754d8635d92faa6bf1fbc8eb535d8aa228e490285fb1e5e10d431f86fca6b71ae497d5359808a0ea29abc54f21e92ac65588aaf057d4d562cc85b6a12b00d484a53538ce217f29a8c45908fd491692291d6a69f14ec94f534d877a11fa9a5c3dd07f14d261fa9280a68f3e1c8098f50a68b1aec6ab534389ee237a9a0c66f0ce21d0299fcf651d8d03160cb80c503254cf63598742a6671b7c39f484f8c320fcc2a8884f240a4ccc0f4533b8fa63ac2427c619109d4ce61e084caa66f1da43eb8eb0a66b0f8c07d4eb382423aca427c3f30aa2213c2c9920500921a1415f933384921bc42fe533183320842801c11d0d72400a997c6690cd61782813c037204d3fde10887fb1fed4a2e26e928aa65b04540878de4a65711a40854efb9df63ee294fc3e1253d4ca641793279e5643da992c28905163e427b4cf690b7d4c8e27592f326430f848cb531f9752462c741531d90420fe2037cec703e601ba98dce2f1c3614fc71953198cea19c42665317843a4c5636185bea62707cc7638076a6231b0c08c8482a61f1fac5d4530d89be237a985c8210b7d0d161a2837a9bfb0d746fe53098b320f9c1df5307868e1bfa982c2330bf94c0e10e90f08d9b1b3424e530189b2310a8b7c46322dd4bfe10e92fd8d864bee2cc85baa5f30874361905b823e416a97bc4e71a1946de41791b70fd54bd636f8604a5e7117490152f1854e03a2977c4f31c594bb61fe92e79f06096a3d7c6970f5d3ff610e8ffc827704ec97352eb89ce3d82974c50914a94b9e0888fd4a013087480452e588ba4b923c1c16b0f06121a8e2c59923894b8697085bea5cb)) (q (ReplayFast.packedGroup 6 0x1b7c93f53ff8e1a5012975c3d927fd43be1ea90ee910b0c3444252c982b24baa8f5c4f32591217e1f7885ea25b14048f5405b813e016a262c33b09890346068940e819b03348964b6780c62d9a82fc3f520bd20f69a0883ca3771d9c80890f680a700a40294ffb9ff646ea077c0ef1209510680887e923f150fe94c943d8cc2107aa1dc0a51db550e60a1845f09be1f62445c3dd1116240a8f5c46323d510ee3e9843aa86f137c6ad50d3807a1bbc1fa86010bf608cc29d90d2a7fb0f8c9fe5367895e4d9aa1ac3ed1d921ec40069114a09f045c1f78139209e1d648dc800100061de2900c3f5240150ce92394319e564a4aa17c3ff082a3f9a83cd29923520f0483c542d842e03ea004c7e900121f9aa15c02d21fd50a60188acaa84f185c36792d521dd50963be8144a42307649084a3f83b228faa11c3fd231e3d42427c3ad109d508601491589dab00a476a90b2a83f1f4400b8acaa83b078c51f47b38b321ecc88746438c8614e2a0dc219036950668878f479e8e240a805c5fb1e5e402aa0bc10d090d47fe2cc91fea82b3ccc0178521071a16f420a8af0a82708e47b8541187921732924c6430c62107a902c2250b3249228aac3ef22a942b690290aca81f130c856540d94ba111447e540b8cf629721f3c53f0b320f9c2f1540988ba135ca03c1430fb142fe85f90f6a4ff3c0c93f8a918e1a2a4293fc70514952a463898a90869f0d3c93f54058e0a1c2c52254038566191c21a5227a44e026aa00d299075e011428c9084a7ff04a4117803101294ff626f83fb23163ac2877c6cf21dd49d626c845924e94ebe3fe93aea1fb049487e53fb8b7e4fe62908a60a1c729842e6841521c516be0178f33071a19842d753f787ea18142ff86ef0c4516962d283c9008a49c4935840907494fd609a8fcca52311bc94853f3803243fa004c7771d9200229f8cec91dc94fbe1f893ed808a0e9c94e80728b5f16bc29c53eb829640829f4c60b268f0fd49a351618122006c1a4419588d611b41e583f50dde18240ca85d10bf61b2c8b04fe19fc247d297cc4f323321fa47d28f4525f1400e10f92470ec21d7c41387fd20fa0ef48015085a532421493853e7822e412a9d2c3e123f12d4e1ea8b528a3b072428e855aa73f04e48ae536f81021d843af88270ffa416682c85bc8fb30fb421387d9124d4cfe04f89c68caf195c8a3493d8b023bfa223d2ad0c010c3e223830f127a24cc1818934927b0c54184893ca64b0854079526ba2864a62924c6b91ed947d61e791daa3973b948cf8402898b1a7417944c1898a13041e650fb87aa1b3c0ca5029822e01f2803c1150436020a208c3dd237d02ee20880cd01752fc611491dc975700d49354b7ba3964a5a5bbc04b166f08945ad49e1805608948bd83b901f525b61f18f06914b049487d489f88de0a2414689e090ef0fd47e245cb824e4f6221bc5a107aa476a025c04b166d03be76487e723f1016e1e981252051012e077805b086e00d41f182b105160acc1468fb723e6172c01182130466012c04d8acb0ece1da48088753006a00a4778807f15f110de15882af054a0a2c159828d27c23edc2e5802315362a4c119804b1ee22b2c558405ba1e6016c7db8af927c243cc02d8b9301de43dc3ac8ec912da42045e0405b87c603bc5bb93e100b647d49d2405b85620a9487981f716f6076c02d83af0c8e0acc21b863521e60a94346828b051a227c452802300be111443b4b77a7c20f4479990f305620a940fb8b7716f6076c4dc85c523e52dee7db8ad096ef47d45adc02b266925b64b68ecc95970f445654b0f85620abc15282b3273d2b2e29983ad071d03be01880ef158127860a5810a81df03bc1f1802513c201fc3ac8ec91e0e08cc2e58b3693c3085c1108b7b27c22eaa4b6c2330b97169c9b2420384664c92077c02f152d018e10180ef05160a2403182330b9608e47c88b008b97018c11985cb01de0a2c144823913c2087c7c88b77254601fc8fb800112da2d6a4f0c28b05123e445f8406381de09445ab821302aa018a45ec7e90fce40447648eb682ab478c000933480c7080c56583e300c6027476487e713c1018e09c815480bb018c02e802291670f4429985cc8b972c642e583dd01de2c3c1ad828b0b4e0a24108823323ea49241fe45cb8b9603bc587835b0516169c1448211046647d41018adf0236401c04048838f4609722e5c0ef161e0d6c128820323e60a2c2d3828904220abc152837905620a1c055824f118e22cc45e83f30b960c2c7cf8883092204d28fac21323e70a2c14491f2a2970c5c4c64b5785620abc14582890412083c2d6824e918f0a2414388af916622f418688c684073edc0778b0f04a20abc152837907a60ac4145828923ea165c2d6936f040625cc127820904262d5c4578fa10fd23d142dc85210a4e419c5f64b5785620abc15282b3267e22be11c914a840703bc1ad85ad04a20ac415293e70426080c0fa8b57115e076455c48af81de0d6c12880ad047222ba9b7d1f50b5a4dbc07753e7815a242a9b7cbad153200cc934c23923c547d654c803305160a24108917f8466478a8b8d1711ff9452e1ad917e9f6f0a2c14491f496af0a2414389811232021c44d4a1586320c1c50a4b4f845a083a578c3bd090903be5898b0f15e203ba54cc0311ec9211e3a98ef08207009c07d40ef87c6) (ReplayFast.packedGroup 6 0x1c7c39689a9134a25a48f345e985120a1c2f48305229517a61448287122a0c0448b43b7807a0fa411c922686f31cdc39689b0851b1c0c15782a505120a1c39587330e720de44ee89a7133227644e6830b168e248441f817110ae19644b1420385120a1c7df8289050e0c1c18c898c83f7025c30f85b300962f6c5c482af054a0a2414391f306f6355c2e3835d131e267418689b0812f2b447db8b0f1f5e0edc04b828b051207ec5c98aaf17a600d41f1828d157907ee15282b1076e025c0fd8ad10c8a18d41018b130bd22ac41468539114117a656883b7012e080c5898623054a0ac40fd8289050e078c44b88990ffe355c180830d11361ccc453420385160a241018a9b0bd22e22101c2a5056207ec322863505120a1c1468539153200cc10187ff0a4e261c4c989a1010e246c1858d5684072a8c10191e28da71c4c6b143b79ef22b4404b83b705120a2c1f493df1f390d168158344876f0edc58789730c8a190431a8b8117822ecc050861100c62f2429c902b0a4e2edc3698b9f0d7a239a7cececd1d921f9c1fe8faf17113de6568809712e600b47da82031ef200cc7b24f79a3c62f4c1018f9c97c718d4323902b083d2b4604b8ad11ef22f8c5e982031ee13e760ed922697c7025c5688be31ef32b9457c83e304060ff43f787a303b6096a5f1c20302a92b467bc8faf17122f8c5684f799f5e0a2c1448b8900c22e049ef91d495630ac415782a50566149c5584bcd87be03ea1dbc5b30c16012c5c443458c6a191c20f8a60851b076415882af054a0acc0ed8ab0812f183c303828d0c1a0d141db8096957b4f7c91343b785160a2454c8033076d1ffe14582890bd300d41dbd3df23c5025e1468aa30c1a2f6c3078b89040600d404b809b0eda1e8c12e835d1aad025e3078203051a2a8c3068bdb0c0e0d1458783b707d22ecc55e87ff1ef21db45e685e9012d3de635c84ed08fe0f4c0188bd1875a41c22f4c13707da2f441ed828907ae4b7c23185e916963e7409c850116cd2af61dc8827268a16ea1a2cb0f068a2e245728bdb1546009c7c380350eb23b2455e93451ef12af6145828927be026a1a2c34516122a4c01a8abd1d92492e3f38f8e957b0a2c1448abc97c72a6c5d1c3e302052af69ef8966868b0a2c1448f9104660d1455e83e3171f22f420043459f0e1d64764896c851b1834303860f051a47bc58783451aa62e045c483e300c640ac5c786b909e20ffc3f487e71e8a3b242dd8ecd0b2e08cc9b24345a3de2c3c3208635054a0a2c1448f9104660d1436a8fb517462ecc5ed8d571d9a0d749254ba385120a1c031902b013e2e8c6b18be3118e1b0c85fc8bb060223025d1d0bf173e2e8c76684f1238142fe1ae88c6851b183c303802f23de2c3c14582891f2208cc85f828d23aa2b7a146d1d90eb23b24145828d12ce00cc01150bf97122b9485f8bb28b571f4400b83ad14720f142d5838d071e1024820547d867a02f43d653e3806a0f8c3a887d50fd23d449f183988eeb14dc3ba54759baa51d46e94de19bc20e321a3c3470df9111e2d08446a8f71aa47744cdb99b61ae466b463b8c76107aa11c3e3284551e610b82191a09047608e8d3692bb2ff40f08cd48e230f441c947078e221c1c4ae547780420842a3ac4dd09b2374242ac85524b5366e1ec85cc8fef0f043fb41118222357a543c4df1ec1257e6188c05022a316a267c3c10786133a4aacd631ab613946ab49538e16257a4a8c95112a61c144aa41119b3604423e7c7cf150e32629c0c3c5270151ce1e083a6a6574d641d283f307012a2e33786710e7504b609a932b0259044665a8111198d2a1e3e78c930232327a1d0c3a115162a1aa38c2270d864dba8f4c6a523d151be0a1919aa89720bc8c58926a7df4fbca25536d804e4db27fdc0271ff51f660a084dd08b21f62a36c5ad27ed51ae0158f4aa5af13b435c92d6a8d30f5c9cb54678d664beaa32d3fd1ab5518e09490fea8c300f48e9545f8d0e3bfc32985cca47f0f5c117923f28bb006c845545b87c604e44bac0991d9225d2a2cc14122a94dc679185fca47b0fd4872923ca30f09147fa46a78d4e1be2893c10d21fd41662799187233106e69b88df48367169c1064005837200140d94f0d8d5e0d22542ca851c5e076463d4a8583b6078462749d18c5e3c322b4ca23060229122b1cfa51e8a416213ec90704f90e861d089cf0ac627421d0c5690ace2a12069cf2500460e8406984388eeb457c893475582261dd409c800302ca1d548834ac587c62b129a5d15d233e4d2aa2bc3f11f8151561128f4aa8a7078489550a3804e428c25354518fd24a4aa27c5a107ea4382a26c5ad23e94c8608684d0a4ff0f449384f27a4064c82781c50f11953b3e9d0915a942f462c2014a11909a0f2c8724a0384220084085434f88e611c482041c383860d3a4fec577215d27e633582c9037a3b3a4b8c28705b20afa19cc3391e350c461918311142125ae17e8ff682a719340a98b4692d33c9c5a344ad895a27e44b584b7140512b64fe8969095a25c24fec4af096227f2181c303063a0c5450b4a91a4fe3c0c5488a4ca89701141d7802f213a01cc789929d26b1512601e9444a80300bca005447806208b487f890b025602b2a22d115233e49b2a21c41508fd3b860148ee0a4d70f44935540f805e0ebc0228074a80b07640ed8c5ca4ff)))) (q (q (q (ReplayFast.packedGroup 6 0xe9a48aca8115061c4c52348e78c164782463cfcb08363f648f648c1a2be513a45dc21301f522b61de85b69143116435c9102913f076401485e891371a847cb409587ae0252442c3ad08362182255c7e90fce0efc76484ab013121c61ae821504b9179e370903f0bce0ef429d84b908424d62436c3e312e921ae7d283bf238e120a433c22f1d79219601491b690c70f4ca0048558c1e07c4052903700e1214e237939c909716648bd4849843e443c40f88291d923eac77280011f71210625e82330dbe180241fc045076201d2409c22b21ce3bba403c02f27dd1ffe10c8d428f9708640ec922c8f83168c85c47bf8b563f423b2c40f098e11d239cd03b0ba51cde8ae8735a33e20ba399c5a707b20f32396ca6312091c960f192128e3f08e48ea469d843634ca349c40b21c11a2e0f1922c8aaf07e44dc40498092155c1d346599fce0fe2322c22d24e5190632e86358816107a2f4c0350ec9176e11c881f1052209c0fd87e10f4a1fbc42f825d0e1e456a2c1c4eb1e95125e05084968a73030c074448fa426478c1fe942303aa07743f38ec901320cf405e902e80af1254247849b00ad131601590c92211125e09889c6891316649db447d844a3e1a23dc0351de111e62d085090a1e0de61fa86091f890d1624b848886771c748ef42f582ba4792168c2e30d110ace20485f085631a9c32f85d283d710549fc4073884e0ef41dc84df00e6201425c85db1752462c1cb40738fda2ea2038c07100860104989407180e201cc0f58ec6853f0784250428b8dde1e1a136cb13012f025c5bb8b24812f2c94031907315810186030809704262d5a04bd3e1161e01841118b1881134d7c97d406180c20224136809715c909b6030808927c22c3c6ab802b04da1664044917b1eda2f4c35d861917b508264248f86812f08a4044828b0512242c133820880c32ddc031808920e609b40308089152649bc57c861916123e4c0258f4526c22b62030c04b04da0a7c0308b7715be025c57c82af8a4e487c409910e812f02240258061012e0ac4322855f04da18d4152861903e20ecc3458b090b224b4429093a0850f3d14887426d812e09b41578ab884db025c5eb826d16ee2c02136c09701122f5c03180a3175a012c2d986410c6a0a24143926f17da18645fa86d50d7622b445d88c104da0c0446342af812e2f5c5bb8b01053f00b402585b300c6191431a834507a614e42c18be307190a4e8c0876684070974384885e83eb08e41f7922681132c94044809705620a9402585b30c3a161410181f4851b191c31a841e84070ac41579067049e0f149b241fb87c2166440f87e1265e20a43d28ec90472217c772809d04ba490c19b93d7096a497434d90f881eb0f842cc932f1d9208e442f8ee5013a09749218693066e4f5c25a925d21f1022e01e93f081132c94589809700c6012c2d9861d0112172c045812b167a2c645858ac1246a2df2045c097009616cc07a8b130c3a0224031804b0b662cf458c8599011616ec3598293046240ac0ec8a968117018c2e58b0b0096207c4148ec91f562df4560902b20da2a5a044cb3d1e2e022458c804b0b322cb42d980630c8218d436190090db6207c41387ef01160464585889f16aa2cc2045c04b10c64bcc9018b0b08ae4af2044c04b0b322cb42d980630c8218d408681fb1582049458586db163211743619009238a20941c188710ffa2c7c045808917a212120fdc10d010240443f493a482a713ac76740f5962607ec04b86410c6a2c94031804b0b6618742b080f502a60a7c118812b0db6080c3618b2c8407080c1bc828d13610a7e144828712fe25f4180830d13020de4146415382a608e459e4153821a0ac41578bad049e25ec8e88895010e2b6207ac5610096025c0a980f50b322eb20a9c289050e17a448c8737051a054c18683131229054e1448287131a0c9448b40f58ac21c0c144828701ea054c4ce898d122e1cac39b87330e7226a44d289a7133e1a4c3268b4708fa21020a9c0f50ac2012c38182d108f20bd4159847b053e0cec0a989af0e56276a17ac7030d661ccc38f872d0b76219c4d989af103e0bd45a392c110a911ee07a82d108f211ec78d89b088f71cac2628f1b13b90ace38187370e4a1cd44d989ab08f60acc42544798ac21c0c3df87c11086214c5a3847b135e1ccc23c447b8e061cdc39a8379135613ac44244798e0626bc48f89d90e72221423e89ca85a31c0c143898f122a1cac39b87330e72266c4cb899913221a7419d864b08fa0bcc59a86c481eb018c0ac870305120a1c1ab80f5131a0cc423c89990d320bcc3de88590f960d9c16889970e4a1cd44cd899109be498a23cc3310e061cc438f872d1322266c4cb82cd06ce1f24159c85709be496a07ac56100c605640258703058611ec19883670f9a1f243e588430f76215c4038b4701ea1acc38f872d0b7621ac4ed881f05ea4b0492d40f580961c0c04b82b1055e0a941598bad07c211e45d3888527b221b44908b4301ea471223ccf1b10da24844ec91c50e6a11e44e6447b8ac2018c0ac809705620abc15282b3051225fc48b8659134e1ffc5d68ba707c211ea3ffc3570512018c0ac85610cb2269c161804b0b661c0c282899f0ffe1c944d484df24c63d0c8f347ff8a0a1904157873d0e023d341eb823088f70a24432847d08f6467232cc2c30e06) (ReplayFast.packedGroup 6 0x1a5c23041a9844634ca0cfc0fd00523da469a803707ba0e0c0cf81a923ae460c8c282db16f61fa43f387eb0c9e14940ea81dd0cd61f4c3a98795009e02fc8f18ad1050608f420287ae835346541ee8e0516ea2de434f419f805200dc1ee8383068e16648eb82db16f61fa43f387eb03aa07740d4819f0cd63d1476487d30ea616dc3ca804f017e478c8ae8ad1002a0a0c11e840501ee12cc34b8f9308c10d1e1288b7516f2123a07ecd35068e22ac07e8cc71e36384207ec8ab068e00a47b48d3507ba3ebc07e85a10c163e5c2628f871e961d6476487d321ca45743ca83f5095e38227cbc22124de378a07ecf971dbe03f27d7c3dd198a442476f874f19921f4c2d0860b0f2a43941fa842719853e5e78d8e12915734fc1a38f691a6a0134053822b0c2a14cc4554f1b83c247f207ec0fd2022265c6f148e5a7363302455c02905b622ac0d488e4868f0d1c5b64b73876a2bd25b6d26f1a790d1e1a38f690efb46c469f434796e600a47b48d35068e464c708434787a600a41ee822f0efa239c2d0860b16da0d1c8fc4b6d8c16168485588e700520f740318e0116da44240f088c1068e1d3c1c48dff26ce0fea3bec3dd1e361df476f8b7116de47e47c9c02907ba0e0c3f487e71d921f4c766915d252e1e5416d823b0bba08f406081dd077e446c7cb477da4de384a34fd1f90be700a401b83dd07061fa43f387eb1d921f4c3a98ecd22ba4a5c3ca8051037e0cf406081dd0e8e1edc3be881105ee14541df91fb08ba05121a3c0370fce1fac8728f930ea60f1c1fa85f30d3e01440e8834696e734d47b4802905b607540ee8b730c1e3e741ee882f0fce1f4c3ca84211d924c3c70583f522ba3e4c872813723593e761178b1e868f09e4391834696e70f7441787e70fa61e5401b87eb0ea6013c05f8ec90fd22dec3358383213e2dcc7018e151d9a45742ee823d23f60efc7cbc74708ba50927c9c0371d921f4c4b39305252d291e3778a469f2346948ec4f7988ca106c6714f699a624a2469a4f43842a3ca61ae825e8d3b1a748bc4f1b9c0a3b7c7004f19845a3c5e530841507b213442ea810d27893c566a091d31a791bee28786fa9df7463c5aa4ed18242406a247c03507c600a42474ecb87a6032c7cf846708ca3f2c820841d14c13b161168b1e9d431fa43f78f450f161e8c728c5bf000a0c6412f45798c6611d216cc3f51f450a0e14182850e890a6e33282d9053507160e285791e292fd68438f3297db050c1f681171d9520de330883693031b0c4c04be38a4e4c525edc4152351214672784d71ca11cbe01e83e90ef2000c8884343a29a10dc79141cd8e5e0b8c329834310a107260e481cd00451c7638e8f1893cf0f744f34bd1a86243da5e4c1db191525062318940821f043c85b939e839f010c0e74bc187d248648ae8ecd027e40ba4b4c9690e852ede5678bad8e6e512c8ea80c1067a40ba5d3c1d903c238d2044c08901eb1fbc3f387a3106203d23ffc2230ffd2e7e08d8227010123c62cc85db0b711eae1ee884d11e11b163d586c4972731fc63e885f189d26be6b58d891a7a26bc6a6437b855a0dea5c4c13926952e0613a8f3e96fb129c6744b77a4b214225abc17b00e92d1e10e8d3e8d33322462e86c318f50cc619890610d31055e6af821502ad1a6634c8331060e0bca5a1d0bd1d411bee1e586fa81f3043c07c4b358ce251ea598c04526550c4618e8310963f0f448d549dd8ca62772024c3f300912c6600d90c096170f648714b09a6824f52032c3e921a5017e02f806496030fcc9ae45a5878a16920cac3c303292be61ea942695b300ac91b4ad187064c222c4c589250d2b063bf8798957b00ac7c5437b85720dea4e0c2a913812ac60a08eca955f3cec9cf4a9ba2fe082a54cd0e50fcd03e6007800b1d8a3b2407c477587a21dd20f6c1ed22ed2a5e022937c928300bc1e1846b1e6650f41c64887910e0c0418c8940952708941118ce08b5f0f142d74a8388d24f72540c463083a106c4c94a6382963f324d7c3e5007a050404c91171fa903e609c80f8893726bc24d811b023e327a523c1cb1e2a17ea4eec72f05a1276e2758a5493b302a446749b391820f441c74109a8ee04224d8caf5121e10542908f6909091ee610f81f50472000477d454b875a28e2289cf451f4a13c435c934d20f90a86289880d0f720a842a549afa5a632524d4c6a50db5269e6ef835d1c0d26966ab84eb1bbd26666e984eb1ba10a9615382a9054a0ab415590ba8937126c9c7899919bd126e9698cbc85cb1cc479440eb8b923f4a061c49b1e15017617280c300ba03aa428c37b04563d3a3d5c8510f56499a4d0c33306c907960de81e485cf0b9c2e7477388c6128a070c99b0ee603824cfced124cd26760108f90933719ac0df947c839717ec0e586009333047c64c49978056088403f49938b623fba4c8c51d0045263e19981bb059244924c6c5a10c0e17ea4c3c4f1263a423a4c0c45d0232088c7b4848292ff13ac7c5497d94f229ec3898a4092f73d2487b4975879e49c420d841d253201141d7802f078e119c48c90810a3219224b4c5eb0e79258e10f80fa92433bfc94389e8923f3d247dc400d9d9216643d8800d1dc9246e07588f8923319d433983a2922f0164251454f8836192482093568a3f0f3c232846720820e2c20e83c707963f2c2a7851f003e)) (q (ReplayFast.packedGroup 6 0xf5c1478c1281eb01940dc8031138e454c0868d1f01ea16b48fa82d90a2237b216cc1b900ca03d42d691f50062454c6f18d1e81eb019416c81b91216084c72883b71b9e377407a8df2876f0f5c01e886b1a860edc6ed42d980ca06e401891531a3e271c08680bf07c60b641fe87e70b5a0bc48fa8c4285b302fc61f803d187649a46244065837241bc0328dcf05b21ebc5b88e011b311ebe0328dcf1c0222aa032c2d90f5e38047288b6f00ca37aa5b7c2d91ba62dbc5b840659b5a0192728ce011a7d1ebe01e82d91ca23a843d78dda9d4339442d988aa9ca30b6401681b9218222ac6ec4e138c224d1a707c6c324161fa47a2822325f5380616c802d037243026fac41d16c714d453045db905e149c98541b98372028416c43b7a3a6475c6eb87e920ce3d142908223221d06e669881b91a6903d61f18b630bb64d8497d80f507f906e60dc83b70b5a47d49fe8d3a9bc750e469d4b5f88be501a1dbc0ad076e2d7c6f1871f168e384c70a882f0a4e076c7504de3815a06e41eb83b716be2d1c83385211a82240c3b38f45221e34fa1dbd0f31bc608546a083b703b634f26f1cde71dce378a6f8c6bb09ca1e4698e85be877713944388f8307fd004e00983bb0f2206d26f7c03d1e2937ae01e8dd90f5e374c6a186c3007a0f741fe91e30fd21f9c7a28ec90fa64574253833d037e08fc3cb87ff101a3cdc2df47af87a6474c6eb90670a421ffc4cc8ece837334c43d781b9115636665b78d991b5a37745a386c307c60f4c1fe87e91f4a3d1488285bf201237b429083bd09b2510c5304dad87c60f4c1fe87e91f4a3d146d68b470d8640242df83bd0b2e14847718a61082a11fc26c8f609b5b0f4c88294649b3337c41e9910527fa382a5b7cdeb07c60f4c1fe87e70fa6441449384271bfd2d7e01e83d31bce2d7c6af8e0120ce14844d2c21911e122ae455886b16c637cc5b78ddc90d736b441741b98f5e02b401683d91b32443487981b91bba37ac6f68def07c6116426c8b550fd21fbc3d1821503b6097c1ae8df5045a43fc304810d10de21aa0dcc3d9221a0f741c1802d1a7220bc3f487e71f4a1f4c493822d21fe04344d28d3b08b213647de886b0c1206e24d2c22d134938066f391d31bc536664558d991a6936b63f38ec91b5936666cc8dad920635026cccec9134f1f9c94948aba59622ac6f547af815a347c3d789a716e2373c6ec8dd31a8616b408c803d1b32475439b89e70466050c29d93f71ba936666e98d430d860f4c83389990a4224943ff85630fd12dc64d38d1f1b5a11740328ddd1be2046436183e316e1019668f80651b3204641ee83fd16c216b41ee83fd0fd21f9c7a28ec90fa63b3425382330a764fdc7058e09043a2f8a6ccc11908ba0ecc57a84151b31377e10e86c3136136662758fe880cb347c01e8d5f0b5a019439b91d513ce36641198e5080cb0f742d683d320ce148410c89871ac6183401e83dd07fa01943f38d5b1d9243126d6c9a71a3e37ac701803d1b5a1cdc8ea89e7028608cc29d946d1bfd36b66ef821d07a6347c83385210b5a00f41ee83fd0fd21f9c7a28ec90b7e43147ff8dff16cb183403249a79a3e269c6e78dd31a86117408c8dad1aa62dd4a3a8dd5124a2d8617887e6934f347c03189a708ba2d845b28ddd02320f8c27591f90cb21f9c20a82f114c223046f64b61805a08b487f810d134a347c01e845d1b5a20bca2589e723aa1f9c210853b04663b241788ff508f2457475d81370bfa13343048e0e934b16840318b61105e4ff44d287e91ab63e944608f16934f43cc2d08deb1bbe38041ee803d045a08540ed9227046619147fa84790a3a3aec2fe86050c120fd41bf89a71eb227b2728c53b27ed2dd62d08b749b5b1af4278921b12492de608c86c3087720bc3f487e71f4a121421d848296eb18240324b6b93ea021c4a547af9a3e02b45b583d30f5e373c6ed8dd31a8637641c1803d08ba1b0c2cc920323a6207c6eb85b70a42419a3d7d2cb0f5e2d8c6f98ddd1bd62dbe6f892ff043a176a3d7c3d31a3e2dbc38f845d1bce385408c821d0f5d2dc61fe87e909d649425b7cb691c0a377c7018b6f043a419c29088f096d72dac0564b6f9c0a3b9c7004b6b805a04c487f420f9e1a083a455ce051b5a240a3e3c52703b639423d7c6c307fa1fa47d28f45090a1d160f585be8d3f116426c93af09051a5e293898085b302fc60940fd8c2642e205fcd35232a02fc07e8b6f16e23da4128848e81fb34d407e9195017e013456c8cc522c6378c29093ca817f03f40148f691a6a02fc16c8f910bb209445668ac9091d193e1ee846123f10b6e112822319790b6605f80fd1a6a0b6456c8c9485b300a47c88cc8817f3da405f82db1a6a00c41eb860f07ba08a4122918725c60b6475d85fd0a764a5c3eb87eb07f6137c69d41a9806e118c3e384ff0352426a16dcf69017e0b6c69a4461805200dc1c1864e85b70f4c30785d9232a00a4128803707ba0e0c114918705b60b64230864f8fce0a0c1a3446187f62d547b043478fce17cc3e9866b252d0b6616c91051d750b6e2ec8b6b16d2123a0d4c1370842026479d8794833f19cc9a940bf81fa00a469a803707ba0e0c0cf8477035235048eb9183230a0b6c5bd87e90fce1fac0d081d503ba19ac76487d30ea61e5402780bf23c6457456882830e8a08f420280f70966) (ReplayFast.packedGroup 6 0x2bcc5778d5b027a088c68583b3141609440f883b3136e232c4f9898f04d628ea5f0c03d28b62d645f083f508de16b412292010a1e493c9494be19966183c85e929319621f9c1fa8ec90fa6439476684a7079608cc29d884d224217f25acc865007a02ac5ac850917c22f9485e8d0a97cb13cc1d988ca96b313cc43283dd16b22f9466a92f919c12f962d680ab07662d947814be1a88a301a5acc3dd17fa4be45ff4b5180ca102c44583b706c2329c279915b0fd23d145088c988ac7088c361811f0ac52d1617e9040933b4574766813704662674085488b876e0d8464f440b876e0d84652440581ae3dd21b0c065080a0d8420583d3168a2d4444583dd16b1222e01e83d307ba222c97c944516c639325a8c065158a0f4c5a8828f1b452d461ee92f91b552d16032840506c2102c1e983dd07662bd420a8b4516a200f41e983dd11164be4a228d5b220a35825a2c3b315ea0f4c83385350a5a2b1403184971a422b1401e83d307ba222c97c9445168a356c4468dae96c744146ad4b59851e350c3ff8b3496a30a3c6a186c3023e41625a1c223166b1b0c27991990fd23e947a2905a88170d84202806508160f4c1478d4e88172b141e9888b08163aac6e491051685102e1d98af5082a102c93a811f1abd102e03183b307a6419c29685350816222c59a440b89e62bd420a8b51111642f42054b51a73e4504972440b87a6102a59ac3d31b26150e8828d8a881737345ac888d1b8d0d86202806506c20f4c205828f1c5d102e01e94451d2249a474d9105104237121b0cd8307a60a3c6a483d320ce14d4296852107662bd401e806304325114a0c8d8506c235fc2d683f50b62150a1b0c03d288a14841e983dd0c1a0d8474b92bb07fe1fa47a285bf0d76356a1b0c5750c1a16b429a852d07ea44142d883cd08162cd4820860517ca2d441198361159304e4926488d87ea3e7c2d88ef2904322349cf461589f23b3a202c065080a2b24279803d10ca3224a2d8c3507a6317430a8c8b22b620845084615807a441430a4ac9880a01944328c7a880b019420284f310ca308c5648b6322b61fa47a28a11182d2d8e1e9806509e60f745f082230d864be461291050a1230fc114918714020bf44d48f0b16c530fe85e8c5097c30f4c62f91052892356a566c6c300620f4c57a838f082a14847e19050959300f4a2d8c109423088c97e49af8d863e522bec3f50afa3df2240c903047245c2202cac900c90ede03283b7135e101487985d7007a42f49498ac510da342c3f384811965214e00c9166890304dc7648ecd0466432c0108852880b01944d783b7080a120484f83b68c2b5114641440580ca34d411783dd00ca1854018853309a21c442e7810d082a10124d7c3b7213e360231ac3f50d42150a1dbc065159a2f841db8dad21e60f4485e8ac51a164434659448190ca30221dbc63521e601941ec8481217a2b141db448180ca284408f83dd23321fc43c487e70fa61fa47d284f306b605ac493843f0902115ca2789ae94230f6485e8ac51ab644346d5463580ca13cc61f83b5121e2bd450885370c6930fe03284f30b420f7430391990fd23e94018853311662c2c38886b308ae116420a944f20b2047c6ad4be1959a019461f806507b22f8427c90f3217a3a448868b891b892f8603280631d8a2f840fc8a85076a00c44d984f90a1226da566c065159a33146d690f3194536b64328bf6998b019466290f31a9a222c6ccd0f31b2133160328cc51a6b21946104cc580ca0f748cc87e91f4a13cc2998c498b4e3c6261fcd0319a243cc51f8c04959b2b248798e9b1c5e022e0458fa0959313e420187eb0ea6483c60e4a9987b2169c7754a1187b216841e680ad07ea4f6a435c3f51a011f061ad900c8a870fd40e38ee90799101635990588117022c3f343b79c6a04b68868da2821302b486040f587ea16c2032c0651a6902fe1c287c080cb0edc05f806501ea04b420289e1021110169dd8e10825b0edc03280bf1bde03d430585a107a208ac12290cb21b206cc8f081990a3a14842fe85ff07ea3c8c391827903a24e443c64109a7122d6a07acdef0bb209445668ac9198a00f40848cc7105e149c8f193fd13ce1fbc661853b037e1d241fa80f519962eb433d81df0ae504262d0860b021200f4096439b845643ea096d31f086e330a084ccc127fa4a4c5088cc2817f0edc1cd860f017e0ecc0f8937921e600bc202806500c6150c2d680cb10d60f3c42291f5071a14d420d8fcb208247643ac8ec9007a457409b81091a3e431469d4109848a16b44b582fd004204b4084486b844a00ac8ec901128a221aa508c3f5153121ae9fe845b1bfd150e9fe802b1c164e2422dc3f507ba01fc7a5875909aa2842202c065076e0e6c30793fd19860fd42d691f521ca269c660439b817e0e6c9dd886a873702fc1d990f307ba0e0c0328cc9198e00f49fe91d723c61fa43f3823d1e8a2b4476487d322ba0e641cd8429080a150c22d8cc1108a148416d910e88b743cc6638ac9159a13ac991845b187e3b3c0a28529270530fe87982db198d02fe05f806517f630fc59b8c46987f427c1db4b7187ea3e7a2c8c6730cde16425b7c1370466417a455c4150e2121ae8798d3e8f5f47ac703469d9e5640a21dbc065192a00ac8bc869d05b308846a141b9a36a4dca07ac6111ded019603280f5017e))) (q (q (ReplayFast.packedGroup 6 0x1f943f484d11a963d1410994671e9906a61ca806500de40ac0458c1502561ed42d983d707ba1cd46a5912d07ea06a444d8f4c8f6b2084037839500ca40c4815808b288e353a045cb2b01160e543da8b2d807e0192595c7b500f60e540d6403f87ba0ff43f387d30fde1d243d187e90f16086401f4af383c64c0a045caf3072a1ed4032807b01160ccc3da839500f6022c1ca87b500ca01bc01e8ee7288a34ac21b8d2e95e70e543da882100c91ed6944806f07ba0ff43f387d31d9240ac579803d24d245744938c39026e108481687b495e740ac1ee83fd0fce1f4c764803d24d2457449390c5026e1084612902d183d23c69cb8d8a9117227c6c9406f872a23c4032806f111523c659c8af307a601bc1ee8d2911e20a3c6a448f1a67e35645958b2f165a027c4858213021a0f4c1fe87e90fde1f9c7a2878b0f461f1c6c090670766148429a852d15ea23c41788d85111a35fa59ccaf3013e00c40378b5095e741cc579428b81ea0a2a579c06f1a924a2460e449787ea3e7c2d6820e80df0e540378b6100ca125c59c806f16c20f741ca806523321fa47d2807b035a1584279849715e52d86839806e967321946084b119a861ffc5884b1989e60192331c66314c11ed69fe8c328a2b3b243e98ecd094e08d428a82f7101a1ed2108c5ad250503567708c1e80df01ec1ee839500de01940d69199158a1fbc69087a303b648bc691406f80de0354016809f0422242c1098d4316e62c4636185da88772d845aa421181aa00f48e98561105e512c8ea89e70fce19b411981bf046e14ec764915d0182084410c82cc8423457404f802d0422430ca368d92842343048468d2c81ab10ec06a91951829035641787eb0ea600f44f3853b23c608cc3f487370b66474c2b083dd070603540a191750422165c9fb8b0ba512309221dc43b24de305221dc03d23a615841ee8383105e512c8ea89e70fd21f9c3f58421046614ec764875322ba04dc06a9175218a165c108843b27ee364a21dc22d0c8a083400d8b1921fe060c9184211a4de307a06ad211182101be01e838316162c445f2929316221fa47d28f4500de35341e9933f07661ffc0868d430d865052037c7e70fa6249c21084a70a763b24766823322ba04dc3f48b110b66027c01683dd070610ec06a8d2f0b5a01ba06ac02d013e16cc22e91750b2e01bc6c88d61076608643618119136101be9b293f707ea18143388ebb0dee08449bf80710042007c02f80d500dd10ee8ae843b1a56356c22e8b78887711640a18d23267e1b0c086843a962300f459c92691622353a59cc04b007a0f741fe87e71d92430c6968b391b1e364c1e990c50766419c0658d8b15ea14d44464b11a1e63532585c159007a0e0c5858b1117c22f9699191e3047234825f0c1590c9d2c4601e83dd0706308460a8c1107a600c410c932307fa478c61285ad0fd21f9c1198a0b1d92309c862860d10ee307a585cb0b07ba193c1fe8b7b0fce19ac764906d16223e4a585c03d184230546088c2308ba14cc275929323961fa46128fa50b42181c585488b87ba34a444583fc8b3f1edc2cf4b899b06175c60e4b73a182353a5accb751aa52d468608d82968b027c86047358e6a2412599c59723b50b361ee83fd0fde1d243d187e90f163d143e382cc8667076c1998d5e8e7308b42d38b190e711e9e3358f9287331e8c878433390f248ba14ac4f3080d00fe29383dd03b643c42b680050ae6097c12d866b0a8209fc32682c7052a0ccc3d387ad007e10a41cc4af3a5ca10545b94ad18f8e316a4cfc245230e3aec2fe42cd8a4e176c0ed825f000a15cc166827f133d291e1fa8a46947741545aa49f3a7fa27cc6ad84150d864fea505cf45211e420c28949f389d64ff44d78d6320d6356a4d7c6c3269a4022456c4d520710d1e59d8347252521e67c18fa088f311e446f483b87ea11bc891452587a64412203c2b903d641421b0c46f277d0ae636188ad135d06b60328361011606b4a2690bd1941053e15e82b9029e3dfa142c3cf1f8106b60458ca3035a01941b0808b194e36b41e784f920ce14847678223193106b6045836100ca32946538ca3284213e401e91cb21e614cc1ea911317f9068627e84e71a21022e1b0806500c6022ca3490bd10ca307c85e8d8907ae37d41d9906715ea14b420d8fa10fce3b248ae8137273e42f45998d2b0c920bf496f41058b4220ea045c36107ae11dc032808b020a06844328fa10fd21f9c7a28ec9273e06b414783d71a9a419c29087ff221d06b60188c15020f0f5c89d8c10820b01940318865184a20841eb8d2f025211a47d087e71d92457409b8107020a02e46c88b41168a419a0d0c599007a0e0c10c8239120612040fa9419242e1d9c3b681ad0a4a14a40d086691e8a2b443d1801525f61a6c9538285080d022e1b083d700ca21e46c9808b051e5084611408b8116353a43cc36100ca21e44db89f30bae46c461049f3807a00c4a2390f309f2472c11692e31712368a4dbd42100c921e643c89b70bae46c464549b79b32511a43cc3dd00ca21e401480db212a04e48d892eb1b9521e60268065015a039c27c80db10f221ec1da8533138e1254530498f8bae3092445d19f273d1f063e08d5306be350a205c70911d90ede912907686c301941db8361007a102c44584f316a221945ac8be10a12091485e886d180e) (ReplayFast.packedGroup 6 0x116e5e881d68857087c9e74413842e00ac2788f8a882322f494943bfa0fe21da1a7c3b323520d3c6719040868f11cc44d41d782c200f403783dd072a06b40eb8b1319aa334456a90f3005e0ecc9fe8cd307ea13ac94987ef0fce200c76487d3013645742538233026e14ec8358cdb1aa616b430283470dee1bd40388291031221321a3c7d3094e14ec493842107ea0ecc87990e50c0a1b7c37a87170522111442683470d0624020ebc06f193e05842ec806f07ba0e0c0eb804b05ee2bf468983d1005e4ff4685910d1966117427592930fd21f9c7d283bf0a2a1a5446088ab08fd0bde03790f319490a8601e8ec90fa6026c5b7915c84a713c41ff87e9130e144c11bc52117b5075e2d9803d0bb201bc1ee83fd23c61fa43f38233046a08dc3c58ec90fa6457425389270a7619ac060825315ee16b49fb8d0b147610ac2cd859d05ee202c0eb881084a70f741fe87e70fa6129c33589270fde200c3f48f45007a478c11b8395035a05842ec84eb1d62109410c82530d72144c4c3907d083210f42ce82a10e2e216c375425387ba0ff43f387d309d6249c253853b007a478c119806f0766094c6544347876646a4820858510a6104a148c3c308d6410483342538c1a233c2fe8a550e4e0624a0641d7843220243db82910a52075c0024161868e05841298411189e314c62a8b1f0056084c4bf441184a605841a3841118f631f487b802b042e181c3ac8ec90fa645741ee8f4b08b6249c2578c7888232f44129c161068e01bc605806f18121684303806f07ba0ff43f387d321ca0fd47588c0682c317cc0b0810d107105862f98027068e01bc05485d907ba0e5420882531c6238bc58f821302c11046949841108c1094e01383dd23fa20bc07d87e704a625da2f9c3470bb201bc1ee8395035a056441d8cd719a22b3c56985f307f62d542788b5919a520ee1a3806f1076341468185a10c0e48443a787d321ca3ac4435483b872a27cc0d64821a8624762327c21f212d05867c381611e9640444568064868f0d1c32747a788b63142327c399182a087c5ad439980de2fda1a3c395068e05640d6822502c10d1e2ec83dd068e009c4b1864f1a910d1e0379289192d03561eb808ba8ba44e2037c08b01aa00c41eb913b00dd0356045806f02520354a158395011601bc06a8399011601bc09480d528560d1a1ccc12907ae08b41cc812908d208b43998f5727d60fda1ccc0ad012503563d3808b01aa40ac1ca807b035a0194037803d07ae0e6427c90bd1c6e441471f8a1720990e6604580d50f4e40ac1ca807b035a01bc094802d012a084c03281db1f421fbc1cc8d5e8f6b21e487847a781160354815839500f606b401e882f0fd23d14032944523a601bc094802d012a084c1eb87a71aa2352c5998ebe8f4f0354045902b072a01ec59681ac8bdf1b1c25140d581aa17bc611888b1a9d17be06a808b00de04a44e380ad007a0f5c1ca85ef1846353c6c590751dc103561a3808b00de04a44e380ad09a2084c1eb80d51e9a1acc3d391831aa11e9e01e9269161517be9f591db0a02052c06685ee868f022c03783d7220a0352166c4a30836488a06ac0d527fa352a06ac3dd07fa1fac3a993fd01a9023609280a3138d022e046807b072a022c0d682cd068e1e9c6c28edf17111e9e1ca808b00f606b416683471a923b9c6c24347859a0f4c03783470f4e44346bf47a780de0234166834707a644147494347872a022ca248064859b023403d8395011606b4032803d00de0f744369199288a474c3f387d3124e21941668347131e364a1a3c39500ca04dc210886507a60d1c2eb910d183d0d1e41d8d8a859b0e54032807b035a1fbc3d1803d23a60b346a881db245e3582166c39500ca01ec0d687ef0f460f4c1668d4f221a352a166c3d303b648bc5b1408d811a0e54045806507a60b341a3828f18390d1e1e9882f0fd23d147d28295051e305a166c3d300f60e5404581ad105e1fbc3d1803d13ce474c2b08065059a0d1c98d81db2606392a1a3c07b072a022c0d6803d105e1fbc3d187e90f163d14032944500de0d1c10c8d48868f3afc2cb8ee31c5a1f1c5b142cd872a019401e91d3059a00fc6a842cd905e1fa47a28fa5052a0f4c01e944516c601ba046c07b072a022c8ca81ac8117022c037803d024a028c11491dd011a0f1400d8a9a811701bc0458347232a0b3402d8b11189d0b36045834700de04942688213007a279c2a0944b0cda478c39b833d01820b321a3c8210f6a2cac6a48159007a0e0c014834723ae1f9c5bd82830f4d0d1e0ac8346965720843da8d4913e717645f0489b85fa2672410d2890f6b01bc3da805b18291ed6037803d24d21ed402d8c248f6b01bc02d83d301161ed488293fd18f11ed6037812509a2084c02d803107a60f741fe87e71d92457409b87d3094e14ec3f48f451f4a282c88289f31841022e045806f024a1ed48808d4e8f6b208438f8d9281171ed4937808a904301bc09291008f6b1764037812502b2022c01890ff0c9e360a0d4d0ff003619141198ecd0ed21d4c908408b80de016c018812521fe308a037c06f232a1ed2037c08b035201bc1eb828f18211ed6045806f07ae01ec1ca8eb90359022e04581a91a411cd628e899e83532084037839500ca04ac1eb8bf1007a01bc1ca806502561ed404583d7070606a46a8859923ae)) (q (ReplayFast.packedGroup 6 0x1f9c3e980b500de017ca2584a70cda15045db882f0fce1f4c253853d28961094336803d23c61cdc19e87ef0e92149c0d187a30fd21e2c7a283dd03b6086401f89870f8e15cc2ed825f000a19e435a836704fe18aa0adc15b02ba06b603780b51949057612880b5002a01bc1ca882f0a4e1fbc3f387490fa605740d181df15d22bac0d68b7c83bf0054293882f0fde1d240d181cf0fce1f4c12880b500de4ff4a2584a70cda15045d6944d15dd073e00a882f0fce1f4c12880b500de2bfc58184a7035b15045d641a383be19fc2b9415d905e1fbc3a488310fd23d143f3852707ba14fc9d3859923a6443c9aa83e7206617849eb82230cf619e434d833f06d21b9a0adc0b5002a01bc0ad8cd128c233642d691f527fa334a0adc0b5002a01bc0ad8d05016a0054037815b02ba16b48fa93fd1a19057600a80b500de05747738d1882bb00540adc1db105e149c10c85db0fd21fbc7a2878b0f461d243e385b9000a097c2b9859d0c9a0b0c33d86c4828b0f542d0860b048a08ac86c927311ce43ec32d851d033a0142096c3d11dc5030611f8ac1028902d63db8015025a02d42d0860b27fa4f3c110923d1ab502d61ee842b00560e0c1ca80c100ca00f4a308b3b22221a0c7d087e90fce1fc48088ec90fa601f4766915d2432129c493833d02b605743358541084a08fc5e0879703be19fc16a80b50345069630b86cf25aa204a078c3d10d9e141496a8a8b234e174a060c15907ba10ac0158383105e03ec3f487ef0fce40443a48ec90fa601f401e946116764754a25915d094e4ff419e866d0182150411f87970f321d1c3bf81df0cfe05142b980f10349062e1ba868c825b0f7407bc42b05b1017ea308014806f029401b4051848a461c31a9370806f182c122822b203a461c13d851d06d60ddc77b85fd07ea1aac37e40158316005402f812d04a2079200ac12d213e073c02f8029006e0e5441081ad02b204b4128806f07ba0e0c00a9191009e01440ee80d923ae1fbc3f3883110063b243e982831d9a45747dd8795047a177433585df133611142218f930f9209546828d090e2e1c6435d8362802b073c02f8395104206b409684630a0217642548029006e056403783dd07064644027805103ba07549f180d9194a2b0c55f859923ae478c9228b7b0f561fbc3f38233047a0f244188ec90fa60a8c8ae87950efe04dc2108443028a133412a80f7229a4cc400a42558cd6056412887030c320ddc2818a41050627e431c83370bc90796014803707062dec417866b0fce0a0c24741cf904201bc650930f00bd06fe9c38d0880bf017c0c5c06f1042328a02fc05f104204b403793cd10420bdc02fc821025a01bc0c58c0900be340c94987e71d923b343e984a7037e14ec493842922ba0cf411987ef10061fa47a284eb00de4ff46858af715f609440e78d15047e16b41fa860524021e5c36f8d170e8e1ae433e8716839f2844670405f879e208403793fd1a16118c1ca81ad0a022bf42d9812d03ca2dc403793fd1a1600f40528afd0b6634548eb91e30fce08cc76487d322ba249c2538137084214ec266805f1a2e186c9a1405fa0d21bcc02f806d0336073a0f2c3cf0a0200bc128826d1ec60e345fa82b7029a090c79e87fb069a13320c5c395104206b4096806f03164ff460381e5180a0f3c2318b7108c6140401e806f181a475c8f187ab0fd21f9c11983c91e8a3b243e9915d124e129c09b8421099a0954607914d041a084c9e342558a76140454a825104da18641bb81b717fe088c88792fb0a421acc87a93c083cb01bc9fe8c0725261fa43f38f450fa6129c29d81e5269230320f2ca1117fd062e1d9812d072a20840d681e500de0294a1d871f03e2227403c8159058a13ac94988cb0fce062c76488c31d9a08cc12a827720c61ae417288d2858b00cc052889d04a209b40ac8aed1a0e0dc446191e319be0954111937483cb0e5441081ad025a01e407280a503e22274128826d00de0f3c017943b0e3e2114393838d008614842968f1f255e157c45a88c9119a09fc162866d085206f40f287930f5a0cbc7b1866f160a23442208ece9043214c410483b805620ea429c12d279e427c3d3483ba54646e241cc38d00364072410d395279d204627b8c908f6f4f3c3d3c22527111c9e05281f1005e0ecc44e8077071a069c14c88b48e3f183c128826d03e200bc9bc88548be70bec7fb412d80de04b42f98c9685b300ac16c80fa8be704b42f9468387ba4ea22f9c02b05b24cd2096d32902590cc6183833088b71b0c5788f6a825b04b438f845a8a53109c46b445b80de329a039c07307ba13ac1fd87e70706446a215c02b285905860138962825b04b40b0845b27764ca471d93fd0b4247d471a4161825a0584215845a8a2b4c9c7d045138056085c9d444af87ea118c28087aa885743cc21593fd079e23c2215c3cf27fa10ac9cb8d4a88b704b49fe83cf272e075e0378ca082c304b40b081d7277600ac22d93c318aa181c9fe87a688b7084c58f85ad27fa47d471b41d7a65205860378c97025a01bc94485ad27fa47d4603412d83ae04b40b093291c5d058609681d702c243cc22d8b371c61116e03790f328f24f3a096c1d707ba116c257802b27fa38d427592931e961fa411290111c7640a41e8812c895f116c0eb816121e620846a7446182423ef21bcc5a106f1) (q (ReplayFast.packedGroup 6 0x11493892991eb614dc8a3455f9e261536a0781f7055610d2028c051098300dc6b24051806e01442608ce91c3615061f1842a8a7b510487b44c58d3a4a4a260c05109821312266c2171a85131601b8c9a898300dc1f1802b0b06085c6a244af875e427482980491db1014604b80a50c1600bc87985a1095e071c0e08050895f029401790f307e601421b6c119087509f6404885923e1014630583d10b420914115901d214a239c13d851d033a014439185fc84930924378836d04f9129e3f48fa500bd06562d083f5032a0f32252c3d1053a199429b896e888f1c344ac40b987b208b405c8125012502e61ec8738806f02e4128826d072a111c0a28036888f427c05c43c9805601f21a1c4e925b501e67638078838b182c122822b133e461c75d8fa3088e205c8f481c504f10b5608c8cac817302e416a42f78c0e16841fa81c707b23edc11680f51e6a42a20d4c3d5053a199436884a4817300546a383e907aa0f2400a81a9221a02e417b8c6f19ee00a40ec8129071204dc9f986dc85ef005417b8129045a3d5c36e8137266e457217bcc03053f00a40ec9279214242ca05cc3d5221a005425780b9094e005485e8cbe81730f5487e8015024e11a48778cff007a355c10a80b919f2076c7948e830fa61e7205cc01507aa43f4573812708d243bc2e585a10c0e3ac43ee876f22ba3b341a3899d026e08cc1a190210bfa02e42a686491e6a1b442e641a987aa0f2400a85a105ee0a7c8ed81a9015a35d400a8d570b420f548ed815108c208b410a8888835316841ea83c905ee0a7c8ed8015025613040d48c6e898316841e483d5053e04ac01e83e921fe006c3228233266e026a14fc015195a0a7c8ed8cf685ef0f541e480150b42130481591db02a20bdc23084c485ef00541e484c11aae16841ea91db205605446de8df9042a04e417b44c59aae40ac10a82f689830054656829f086e33da257ccf7094f00b4a3142f7805a43fc116802d218243ec79f82f712c911860a08f2c889f045469343c98792113c230429f807a0a7a230c0151aea4cec3ac90f6889f10dc16a444196522c94324442588c2355a0a6c14d10390b5616a8037007a00546a38b1f21e6084c8668c1a86d3086c6ab42d5806e3b1416a42a39e6a2a6201bc015006e35ca14fd337218900de01b829f002a35dc60d938d098900de15183c9072a00dc14f8369002a34dc3978d2686d30a7c1e8803d07d20054886811d1a6e35d40158ab0853f00546bb8015084a110414f90b519390a7e1e88015193a08bc85580151a6e00541ca8b29193a0a7c0188368853f306c6ba8029053d110600a85d719390b961e885a1214a17442ea860905c9109615183c9802a351a151c0151ae600546bb83c9045a094400a839505460ed40fc82c5130608546ab42a38062430404f85a1045a42947db801516520a8c1f3c0151a6e42f46ba43c987920b5400a8d57024202043b087590f463b243e98ecd0466076c7948d7d1d620de46ba43dd822e349a1e4c21705a90e661da855686d3483446043678a6e1a4c20f43638e42477a19bc6a10af21b5a197d14507990caea028d4285ef0cac6ab42c5858a0bdc638432b8f8237f46e842f7858a076c62642e58d421b5a16cc30d11310b5600a8c9c858b07640f08e28858707644ae42a387a2513c07a846b118219249248a608507305c0908c1c84ff304408b895e84ab089c10f8d42847b045c60841e5a37a2e7a0efc3cb0541075e35d832a839f04846a141a387ee3bba0aec4371941056e237944e820b0ed405788ce817f00fc6a140b587aa1824082406f8cf629c202fc4d926a100fe22e9310802b00548ca815d007e017c1ee84eb07f61f9c3e984a70a76249c2108ec91d9a08cc8ae8137017e01bc05a815b0ce20f4488683f508ee16cc0258f9f1182115c4b784150f9e196205ad3fd016a075a0aec01500be0f7427583fb0fce1f4c05a806f034502fe05a839880bf00fc05a806f00be301405f8c0d27fa10dc60340bf816a0054037921f1dce4e9c3eb8bfd180e1fac2318403102613dc607405f807e02fc05a806f02ba334402f8d070c16168401e80b500de4c7c6808b7507ea3424872924a82bb00bc1e880b500de02fc576803d0b66012c00a856103b63b9c98f8d071a0216845ba8d091366230427b867b1f1e1c443f787e70fd6105494387491d921f8c227857122ba3b34210853b026e08cc0ad84c1035a01ac4e540bf8b66012c00a8561072a05740a2815d016a00540378395017e019427c84030fce1f4c0d1d21f194d02fe01e931f005e068c2d9804b016a00542b0806f014a140405f8921035a017c68e41ad89ee238205fc6170d9e2d4c4678a8b017d068e01e80b5002a01bc8e98d0e82bb00f405a806f072a4c7c0ae81a300ca06b421b8cd2835b005427c84030fde1e8c01e931f016a01bc0ed922f035a2dd46ad41a3807a4c7c05a806f034612bc66941a3807a4c7c05a801500de068c0d6c43703b634447c787ef0f463d0c6ad41a396ea32820aec0b5002a01bc6538ee7192d00fe01f81ac82b70fd426983cb0c0900fe0ad80b5002a01bc41785270fde1f9c3a488030fa613ac0d1803f04a251840e7803d0e6e478c9fe944b094e0cf4119866d0a8208fc5d6879b0c4a2bbc42e85ad24021bac58386b921bd00fe00a882f0fde1d2429381a302b6) (ReplayFast.packedGroup 6 0x228c03f86090ebe31dc3fe842482bb056c028805f058a1334015814500fd056e1f9825104da1a4a0a2c75d01ef1d4c859405f80be014401b814501ee30040ad803700a2181c2d08c59132e40443f483e311661b3c2008c6a82b7014401b814501ee300402f815b189643dc80887e9086e2ea4632415b85de03de02880f7028a2fda07bc05f028a01440ad80f7086e150462840f787be03da0adc0c100bd05160ad8037028a326a0adc05f0b66012c2d083f3037e056c1ef805f15060514014805102ba0b0c1309233158d09861ef8a83005216cc025826106f2139464b839b806a0eda0aec15b02ba017a1bcd2331971098605a85370a5e3f2c9ee415d89520e6a0adc14502ba017a0a2c14506f200a41ef84df0d0505160ad805f006e0514937826086f3056c1bc805e84c3098470f4379806e10dc6b442ef80be05162d9804b0289098601a90ce837f181c2a8898d1e5e168430381c707aa0f348a7852b0169056e02f80c1099a2e8a060c4370735017e028805f037e03040ad826118f20f7c351842b189d098601582610af2313a130c5b300962aac1e885a10c160f8c46088bb0ba1056e937815b037e030402f84df04c1056e0df80c100be49bc0ad8035219e0bbca0f8e2e85df0984a0f860b09ee4d1c74e426187c600ac4928f4b0fce0884764896d04663f24723415ba83e3a42060c1bf00a20304130815b0cb630520adc3e30856056c62842618d46017a0adc4eb005624943f490112052056c60840c1a4de017c06083df09b209847e4823323823c1a130c0c1037e017c13082ef006a433c6a642ef89b20f7c254802b07e6182c5d48f4b0fce1fac1098ec90ea625b4859823303a209e41bb862484c3030426c83df037e017c130802b1e9646fc10b8dd684c313641ef802b07e616cc02585a10c16071c2fe803507a22fb468f832f14a642aa060c4eb037e09840ac85d907c600ac32680c084c3017ca0f826105de19e46eb42ef907606fa130c4eb037e09840ac82510bb2030601583e3006a27ac49287e90fce1fac8088ec90ea640a404c809b216602f419e81d50181098602880a7048a182c23c41bf80be01441308c0507c600d40df8d0106f2340c7e4823312ce3b241774379837e340401a83e300522bb41f985b3009616840f08ef107121d3c3a981431d921fac657809b203e08cc68490e107a20cbc3048adb08e611c434e41bf806a0f8c1f983791a063f242a88233131a259c37781be86f300d41f18ef10e9e1d4c76487eb013608cc1bc8f8f1a111ad61de84b884c3017c13086b524de507c33c8cd48d6b01445fb426184c2017c35a941f19451ad60f0802907c649f485946a387e616cc025869387a2168430581c71f4608ac8c390d9065e3aea130c05104c2301c1f183d1221a2fe427593e9181e2ffc33fc45d02324872130c45909b20144305805f07e616841308bfb0282269c2f2c3e31d921f7c420868084c3014402f941f18120f4426c84a90c1616cc02585a1124a17943f3867f07a20fcc2d0860b038e2ffc3498bf9065e411c85585cd0d4611c4130869d8d9619242aa85fe8d27046417845e580a2017ca0f8c0907a21364254860b0b42179433fcc0f0cf6517c2838a7884b30d5c12c405f80a200dc02f867f21ee1d743a98bd12422318a33fcce9180219e61f191f9098b463c908412d9df6484202fc051006e017c631867f1c35017e02880370cf204b402f84c50d261a746ce46938d261a76a1893e68d27427c6db44c59896427c633412d80be00ac9378037098a30b202fc0370b42017c349812d1c391a4e01b869307a2443434dd09f1cc51a4e1e8910d24de319202fc03700560f7c02f8c4b1c3600d426c866d1c3e1a0e5298b1e80bf00dc02f8c630cff49bc84f8e5c80bf00dc02f84d907be00ac7a5821304422c7c721467d806a19b202fc56109b20f7c0158f4b16aa084c3f48fa5076a0f4447386b300be105441c4679999a3004338d26f213e33b2336cefb1de119ae01592b48ccb0d5c999465ba57243da2eec2151a8d0e6e1f9839b0c4912be8f784ae89770f8c0a084e709750d8e20e88c680a301442ee83628bfb0f7c8c4433b84420cea1b1c36300a11306015836784423d2a1b1c3f30b420f449388367253109ee1e8832f253101468798050812313f42738e6880a3130413d805100ca00dc1b18e1f0a2a33b41ec802d045a024487f80371c3e390c10a85fc8cb30f8c4bd464d842e3d2a1b1c05104f600dc1b183d9005a08b404890ff1a8a08b41ec80370bfa08546aa45fd80ca17f421b90fb06fe13e43e0850d13d917f603285b3009600dc2fe910d0c9a06541bf84f90f82143c4f6464d97762b145a445fd8a124b244ff860917021f044f6436380a2019413d803706c61334666821519b90d8e1f1836303b610ac3da8cdc86c70f8c666833b89f251aa13dc60b048a08ac8c390cb003614740ce8ef70bfa0fd4956880f069a3c8c36583630e460cec13d827900ce01ac6f0912f11f119165628da88c6b386c5628d9c80a3430c02845db8056176a315c0591ddd1896305822b230e3c8c7d145e586ee09ee3058245045609ea2efc3e309ca0bc48cb457987c650b2028c0510af217764ba93dc8af300dc2bc85831ac9176e26f82171f15160e64d802b266a133611084cc8af3014404b90f3028901461e88051075e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12362d1848d07ee43822e8ca050e1a27ba1a2c345088d16964a78a3306162882223c093088e1c543878a8e888f024c526870b14910c4e4ab8447128904b60968312861b22fc475830d1171168637f86f9054e18bc344446d878250420ebc21d03ad09fe03d827e852311b4148457983b22f22274c63f09d1103e381840e8adf0ecc38f43cb8cea20da107c3cb041d15a623591288a570fac2f344ab87da12aa28fc3e1105913d61e78a8089d318dc4b544db806e4fda256c3ad0a3d129e1c2880689430ebc2d24497830605fc03b44918c6218f436b44799ab6355c93a8e4088eb126428544738156237a238c0651bd110ee08a8d248627292c4a28313145910960c0818d09450146028840f084a13d46fc443787e6011415180491d8e01d218eca79063a29ea12bca4113fe095c4e4442589d2136c6fb440f89fa47ac2728dfe881751d427392ee880323a4476870511d50ede53e8a7b0e122902028c0511af90de6a1b8d568647231420588ea863b1c1453e43119fe6355a184c8eb11d21c4c46242d9912e0b644534307825a28b450d830d14950c0e05d802285ef253449b894285ab221c499893b060e24d2130c2d504c10b964a8870712a6256a16ac91527fe29fc3848a42854719d496342618122358a0e3c8f5140a11144fd41c586ba29020adc15b0ad228d20adc15b06320c34515415b94260c1c50c412d942a289c1808a3681ef22bc85f8307063222c2079cd5726c60b5467a409394fa29e43868a4080bf017c0798311143a0c2451740918122024c51183151489024e191831d143102464f18a01063227b202fc357060603ca028d2bb0f5d00de01b805101223592028c05100be024c07b85a1038903de128826d0259024e02f80931f6e03da049c0510122306c02f8031012602446ab805102b60b141ec90d507e61684116820f05ca066429085dd1da9024e0ad82a2812301440e38037183200dc0e3809300be02449158d44812310dc8d9923f045e019487d8091076e11848cd41c78b42017c2d9804b012604b402881c587b24354955846707b208b41079161003602b409590fe825b0f6486a83f3086e1684305822f11ce071c87d90c70aaa402a07bc12d04c1024e04980f703890bbe20a832e838b014401b8c1881ef017c0e283d90b420fd41e6846b05ee03da161c35d1f0903de02f85b30096071407b83d90b420fd41e6846b01ea00a4049803700620bbc3928bc305850bbe01885b300962e14161d143045a0b9207bc3d90b420fd41e680f50c1608bc0e380f6838b024c02f8051006e0b0c0e282ef1d8a017a197c4a716a90bbe1f1802905de2a1472d83890942050c032803121fe04946d942ef83f200a41ec8031036a08b448584d105de060c19784d906f219f470f437983b208544c2432f9c3a1c9473141c5806e024c1f1805f038a396c1978f9d1cb90cbe01481e1071212840a18065114a36ca0e2c093065e07141bc43b7a34236d21bcc05f045e182c39a901c866f00d4a22432f80be0f6411788e70d6600dc04982c3065e2294032432f87c6047c2798d69149e4a2a161ce411ab600d43368e431f3a19e46a1409380be0f6486a809308d61a8c1f985b300960144018822d218243fc17280ad030605bc98c87748127017c35182c30062024c1ec90d507e601442d0822d218243fc10790a5015a04340c1818102de007c14e8379066e0854197840f08ea1a843579324865f0fcc1d5832f095a307a1bccc5b1ab610ec6154305914626244d18087123a0c2c1828313132a26b416b89d4866f313c614836d18a109861ec90d507e616842a88261131a007c75d8b4e85871a8c151c05f00a206d611681be825b0f6486a847108e60fcc2d08607038e0a8a05acc8d03b6354a049c6a300be0f6486a85b3009601442d080b5025a03d4235822d092e4584049801b033a43fc0c1816f26324294324419589ee354a049c0ad0262024a07bc19501ed04b602f83d921aa02d435183f300a200c4a1481f9025a182419b82ef036a08b486090ff05ca06040c18f59127a27344c289ab13960c74369415da44a3bc2096c0510d46017ca14803107b2435405a83f30b420b0c177822d218243fc96a820f0302060c3508833003e11d420783ab065e1d0433b81b507b243542d0822d041e0fcc00f92d50d4211d420783ab0a760b0c2908029025a15bc40c8757216504b61ec90d50b4208b4107819928523534096815d1da90cbe2fa8ebb03650bbe0568fe2858729843208d9a84c30fcc2a8898d07561aa43b240f78ba220cc96a40b58d4602d4303860900be0f6486a846f005206d47ac840301ee1faa0dfc90b09a2049405641b583b207846a6415d9c8e0854717412d825a362205ac3f30b42017c1ec815d016a17420aec22d00bd03e62799300816b16840e385b300960cba02fc05f006e02d46b240c18e06141a05ad41f00be3274015815d07e6017c0288d570442030416281f9015210dc9ee846708ca06fc08a808311021d843ac849109161e8c3c78d471e52098430480b5151618ac2909143036a03e45b3426185e23a120dfca831a4d0306060815d80be32740ae805102b607e402f82c50152098413f81be84c3355c01582611c4a36ec0a2900684c3355c09081bf826622020aec05102b607e402f82c501520f44015910d02ba31b46268c6f042e) (ReplayFast.packedGroup 6 0xbbe6ba831323de0ec4177823906363d7c87b88490f721d8429081d110624d3c2c7431b84320f8c32c83ff15de0222177cd0f17a23a520dec1bd1a950b9e00a8e1c837b362c69d8d7506260b9c0de82ef015a039c43e80db183d0bbe8f783d720ce148427c821905dd0c4e6ba8309802a35a2173cd75060235d417383b10a122a1c52a4301815a142454388de85df3b3c6c642e780ca0f8c00a8e5b1cca4be46ad42e384323b3a16bc0db01ce24320decd4b037a362a168d06723de0b3625392708563087ca1941bd9aea06f4055801505a20ac416682d3875a233a158c3cf005e0ecc833838d094e0ac2168c015079e0b4416983ad0fa228e400b804722ca0e32169c01500ca33ac9f28c6485a347bc032851519d50b367338ceb18ca087c91c42b1902a01942898cea837b35d42848a8708e500e610f859904720fbc42487b91dca217c48191552486178c0de918d00720d043b8426b825614146fa83cf01963b2c02c82cd2085099601f913f0909034e90a80d2834f0fcc096c0591f3d03863818037025a173c07086e10d0505de0fc82c513ad04b604986250dc2138401b826481c3024c31240c187a23e0496240938e0604b413580e10a1a00dc32f801501261b844768183031a256452680c10da2124c9de829d14520c5c6aa4093802a1c0c096826b02ee038404983df09ca00dc1588493277a069a158c7030a0e09ae27288df002a00dc381812d0cbe29f437080e10a66024c2d9804b04d60ac4a148a61178e1232158d0f3015109ae00a84e514fa1b8429986b3006e09aca148a6105de3982135c03709ca29f437080150d661c0c79881c519e2391432d8e60838b2e5c9de41a799e225ec711416387a24a64253927e81c304b438180e102c605de0bb85c9121613440c1847482ef00c438884930a0d058e07087030a1a038401b8703025a197c0b186e111da062448983b70a0d058e0708015006e1c0c096816302ee030436884930d0e49fc8228e6c82ef058c07080370e0604b404980c10da21a1c82281f91c7a15e4451416381c200dc381812d0cbe06340b181770da2124c34389df24fe17041fb834482ef1c0c28380e082c7024c05440e1806e139413286e10e06024c070868906fe07146ed40e1806e139413286e111be1c0c096865f01c21b44343844702ee17744bc8f250286408469740e1806e1394049812d0e06197c00a88df04ca1b840ac86e30cd212440b1804d1676499453c844702ee061c4e092a512f224342ac8a0f017a0b4c0708a7682c71c0c9328a79088e05dc0c389c1138625e44868559139202f41698a770ace06f42a48beb0ee104b60b1803709ca069c370826501261c0c168850d07a21c0c01b812d0932141a096c3d10e0609ac37f90b10d4e4c1c15882b5054e173417180871e3e07dc04f812d065626b44e9871313a90b46381850d07a21c0c01b80c109320b420d3c4e50e0600dc0d382d70a190b8e38183090b420c8a16bc03709ca024c0d383d10e060b5c01880c1204a04ac8158921031a07e413586ff21621a9c37c8693056a173431787f7053a42bc1c2812d14b6393216bc03709ca024c0d3870301820d9c168c26b260e179a138c42b19e109ae548818d0801069e3818a7b04ca0c4c38289bd14f1058e2d388b28127427c04984e50e0600dc0b186e10a1a09920b1c0930e0600dc168865f0a1a139446f8163034e1b44381868682c7139446f85b300961c0c0b181a7888e09ac13889ff13920b5c0d38a2082c7124479886b30cde20d43298f2113ba192451082e914821a944868a330602379c0b18e4a85a300dc04984e50e061434381826506261b7c18e82e306360b42049d09f01261b8427282e686cf0f443818037250e3bfca2f868f0d0e24844ef846d07160aac1548633002e0ed421a851b075509963818a7d260e197c13242e78e0600dc17383670cbe23b40c4891301820ede36884930d0e299c2258a8e86cf00dc17383d10e060edc24c862b06cd12662d0928728be23b40c19380876f00dc06082e686cf23b40c68a9085cf1c0c173860906350c4e38183128127024c2b08366812708ac049431b8e06237c1358313876e09962d0897c812742d427283d10e0600dc15883670c6e0994368809309321a1c822818d0ba20c4c2fe8ce5063619ec52445fd814a06342e8822124de317a049c3d10e060ac431b86d113fe237c049836b05ae29942fe40938e061a1c0494265806e13941e88703056218dc283870311be436441986a5036609941318093106a181a31bc3d12541173e353865f11650d9e1ef84e5213e005485a85b3009600dc7268bef1a2a39b40e0836719150b461688f210a6e173a0b1c1630d3d174638185d10cf913f627e86a286870504946911706850b9e381863714fa0d5c32f835112fa0b9c13c46a38a1a1a2234ec7030a161a22349c6a70df21aa41e6452b8fde1f9c41887df0a5507160e28de68d130dfc3e08a408d07138453e467d8562282232dc1210d3d19364cb8ef910e119068e0906c8c7f13dc32c463794fa4c1c520462b84560ac2312c0371af50d9e01483668c1732149378ea28c13197c53e460793fe17f651081a7139117d605481f9058a228a2f3c3d1006e0c2454880a90dfe1a9c37c82b5054e173431f86a9215e07dc87083f7075e503c0f793588bbb29f44bc84b714d1)) (q (ReplayFast.packedGroup 6 0xd541f28d57060a080410382051316016417f817707610bfe34589b902023a3a0bbc01313a2019c15582c503f20e6420083d306aa0c244c481bd1aae0c141038201040a00c42828397137204041c290b1238605dc17f84b112c1016663b823900b231d21f2ce8b18e248b40d38e8886ab0aac00981f9058a1004184803107a60e642198d5707ce0f940fc82c5131226e41aa83050b5a0804102810087cf355c63683e7076110ce1848e791aae0f9636189d51e1e298432e83e48803004c15585f48733004c15582c507310f9e78786c313a90f964d4830485df048417743b9a25e10cc14f89de8557004c0e482aa8743027c1db41c9875e0114017940107820e947b98f2503920e84204829f23510e860f7854c8557019c00981bd0556016c8158d5706820ee453080ed1e160e842138e531c9e214434b8db08773355c2908f0f0742109c7278851130236c21d0cd5714e61b0c6b94341a25e10cc14f8a6085df3bd476842ab8682004c0de83b903ee0bbc1d88d7683ef00bc21984391e4a18cc15582bb0082264434681f7074235da1dcc341002606f414f843305de08646bb823103b62622177c06b0a523592033cd370026019c0fc82c501ce0bbc479439783f20b144e4406780ce004c4318396876f0f4c9389299095e129a1d8c5270e510e7e0a092dc872f0f9c6b2410582a225e2033c067015e039c43e82ef1a6d019e0338105075e0f3c422927101560c2c253410580ce0ebc0de850914aa138c26b8df680cf004c0828013037a019c64e912f1aee35941f2842714a2235c1c2806b14da27142b283970faa40440158fb880cf019c0178013015627a446a839f11ae10fc21e887d121223a21cfc433053f18cc32140eba39e43b2033c1bd0a1202ac03384d711bd019e72790bd1bed004e0de806701d60f4c14f83ad121e2bd4009831d073e04ac20d84d104260ec40ec922d17b22f5c1d58e8e876331dc5528aa30757141425685ef20810e7e1d68af5082a243c29083b106aa0e7c22c84d104260fb41d58d7a876331d463682190b3216e441287fd0662355a1d5c00d27690e7e22c810d1bbe355a009c3ad0062004c056915302a211844474013875a2bd418e8c1b06aa0eb457a8415121e148405689c7121600d40868213214e004a1aac7cb1cf90cc622c84d70d8611fa14fc067037a306c14f8d64802737ec22c83eb03b200a400987b281d7327407581bd06aa3ddc3ac839f1eee1d6476483ad1af60cc451c439f9d9241b21aac06718350cc633a94030b564a3c7e840eb80ce06f460d8c9d01d63592189c331117d0bbe06d8c1a81d749dc7bb405180a2237a033c1bd00ce03ac18491ef062634dc1f681411aae0d6c92682391af503ae1d9806715ea243c0de82ef013e40ac4858d57225e03b40758d731aca1b0c21388da85df0ecc03381bd121e14841848d6505de34da184c21d1aad0bbe01e8141222a1d9c3b58f45100a4a14929418785f20d52033c067038e061c64e41c787660664a0781c71e262a5c9ac83c10aee419a0e3c02f24e20e441e0874b1ee5066602283b31e2215fca399066830f019c8f7821905de0ecc0cc8a9726b20f0483382d10a424a74a078189030e00ac7dc8761104e443c2df933d1d1d066603391ef043200bc1d981991e2600ac1c885211f721d84413910f1af5066603391ef005e20fc0e887b91af5019e1d981bd00ce06645728ce719fe109c3428a510cde00bc1d993a3225e10e41c882b70b0e48220ccc1bd043206641d98a51084e35920ccc3b328060662033cc9d0766233c1d981bd00ce500c89b8bb280cf086417783b3038e06240c38067005616547dc85210ec2209c2df86b30e8635f20e3c3b30432066411881c6833300bc33a93a3225e10e4792839105560adc02085212412008c0e881990f190bbe1d982ee853719443258a2485330a6414d807485a714242718a54837b352c6c583091aea0b4c0de81f90756076c4dc83b5137200c41e98d5b043a0c144c48207040208144c581010472182a080c3f3208e18042ff8ebb073e0404011405980b2411a1d5cc83174e48a21c5cf6b02420ee484b430985a606f46c480a906890b4e6ba81bd061235d40de82d30a823432169c01507160eaca0083c11ee614ec16943ab802a2784675438b9cc6342c5f38be90cb243dc3b087590f4620c476480391d460fcc7b98555210a0f3c7ae434583f2076c4514323882a0e1424385b514e90c261e9940106110c2e0178045075e42747618f5a85df02ac46742d383b6149c2b687f52415073678991a8837b352c6c58d75002a0bbc0de82d3025640ac6fa902509a2084c1a283ad121e2bd4290831d06462dac0e6889f1d51073629683ad0a0a356c14e8a1f064a0c2c18b8a5f146228f43638289039a061c1e588f8868b40ac5de8e69177e319401a926904d6399a169cd75068a02a41a2801505a633ac632821f17450d9e11889f4868b0ecc1a0c231043227d2177c2ef1b150c4e1e9809f05a10bbe1778d7506260c22191caad134a3212189c3ad121e148457a831d06262f744d28e948627243c290831325250c761d6855107e642b42a543138fd23d1498b8d5a85df35d41778313002a0c6c732431386260bbc18dc3ad13b10c4e6ba82ef002a396c6328ceb28623dda177cd7505de343474980151cca47bc75383e10a79) (ReplayFast.packedGroup 6 0x3c9a080c101001902f6815833300c9019e2158cee802702f4033801302af00546b640bd80ce06f400983df02ae0f4c05e83af076e49c404f81c923de058426f8a55092a13441098d5f1a7e0d6c0a0924d0472364a0b0c3af02d24ba205ec15700ce2c3c00981bd017a05841d68af504be0eb448783d315ea106c0958179156e0eac6474179863a0eb426f8a55080614143f38ec902fd058605e8067002606f40b08c2302f2363a0b0c4df0736323c2828160817b055c0338013037a02f426f83ad15ea308c18e83df0c82364a0bfd06d1d5d02f603381bd002602f428484df02fe322416b8e1082c307e40b089c882ff308c0bcd41d1a7d02f60098067037a055c26f84030fde1e8c16981f902c205fc4e48183031205e40c684d111e625844d6821304b602f474c8679191102f619a82cb017a21a426f84030fd61d4c3f7874903c610541c289cf060a2acc55a8c7d256e0cbc11c82350a461a542cf43058cf2360a0f1ca61137e148461181e30ae6112c02a42d382c2155a135c3cf24e2106c1d78f330cc225d41f989191fb505a626c84e71c05055e0b483af00ce08c40ab89f482d30c6c009806702d105fe0fc8161114505a66528c23240e363a0b0c1d903b63222033c1bd00260584033826b02fe40ac03284e724da00543f787f10f461e2416983b3028251140198d5526060d6c0e8840502d10b4e00981bd04d6019c0b0817f2056019493687ef0f461fa43c58f45002a5114169821905350b4e21a8d6a853700040058fb31c8505fe1358067002606f414d83b302fe0b4c032417f84d60584033829b07662bd40de8013225e05fa14dc26b02c2004c0de830500ca005414d8d66860b058413581bd0026019c1a0817fa67e016c04f84df02b2235c46f8173030a05fc2838891118a21f425b82cb11da1c8475d831311d50a6e93687e91e8a3e9400a84e707323552144c62d0c7509ae033816100620f4c0de801307be01141d783b721024a64938809f0a4219841358975083607248f781c70532137c1ff87e71d920c14a2c83df07fe1fc43c487e70fbe1fbc3d187e91e8a11dc29083191762086482085bf0b721a4414d83bd0b360a2218cc0311ffa04ec5a082331a5e410409492e3200a13a2144cb3b175e0a22182c2e31a810a2625d84230e9909ae0b083d300ce4a6429083b7013e0ebc00981bd04d647bc97484d909ce38145b489a484d70584033803107a649c41d782ab287d019e0b08013037a019c18c840d04d6005460c8a3f00c909ae1ef801509be0ffc3f48f45060a31ac2828c591bea0a7400a812b09a2084c4a78a210b4a0c94144820125f629ec6b78f4f033e09aa206d163081a019493680150fd21fbc7a2878b0f4610cc6338c59086b08743e34433a4da1fbc3d180151ad62bcc6aa440d8a420f4c1ef812b09a2084c0fc801509be0ffc76787e91e8a16fc359840d18d631a42828916881b00540ec89c90a0a49bc7374319837a004c0b0806709be0c64200c0151acd0c661ef83ff0fd23d147d28015073231641ef8305898a0ffa179d42f14c1097e05689c7092a4c32033c06705e605840de8031015a454c2308151112102d605688a280cf05841798013037a0f7c09584d10426019c1d68df5121e2bd4290831d053a137c1ff8ecf0fd21fbc7a287a30b7e30946b080b503b2097a05ac31f063224e2033c16105e60f4c00981bd07be07e426f83ff0fd21fbc3f38f450f4620c4764806703b202d428281a710e615e4793810190be12d48aa406782561344109803107a6272448e825f04b614141198d63060a019c18f8207040a040497d85bf0a4e3ab2033c12b09a2084c4878af50a42107414e806685e7004c1808161037a004c1ef82f3075a243c57a8521063a137c20083ff0fd608643a98ecf242231fa200caf5082a243c2908b5524ea1fa43f5810d1f4a3d143a984d10732084c767921118bd0bd655389a518fd0bce1ef81f909be0bcc54283ff1392228c3f487ef0fd6060c7a2878b0f461d4c268821324222b4463d42f388b207e401883d307be2d543f487ef0fce3e947a287a307320cac43489c911461ec49018183031205e40c685970b3a134448e88f312c226b410982cb066a0bd412d87c904661eec42b82f30dca268c4eb86ab040a0d3438081010aad0e6698b81eb135d0d9e0ed8527283505860de801302c20d9c2ed83e486cf08641b341cda7da07321b3c3af06cd062e0c5873a82c305841cc8bf7192a02bc80743e789ce23921ccc01302c206f41cc821f07be137c1ff87e920224cb4040431789be25ea184c5ab160105861848ca9037a004c18483df02c2309a184c309002606f400a831b062e326a1f2c01519350e661ef8160872f11145284317802a0f7c0b08c188613004c0de83090a0a137c1cb4309802606f41cc84d50612327c26a830917ee135418483df09aa0ffc3f787a30152328c0f18317043a326218bc25f114632648da86c311720c5c34f430987be0ffc3f4901106110e6600981bd07ca0e6464f43e587be0ff43f49011043e3e1c60e839989b20e5e05488de86ab137c52a4309843e3e1c141808085ff1acc33242ab808a10342048b31004505de05582d0828b0f049384013802635e2033c995123a0c5c19292e080b3078c01381451eed004e00982ab058a07e4033839908020f4c01883091312))) (q (q (ReplayFast.packedGroup 6 0x99604f890b04264cfc08683a100b640ac6ab86c307a635946938d7707060fa401e845d0a4e077c3d985971af6291c07a8a611e162a22058c0b11a8d093639f87431d760b7418340b1816201cc126810d05be118c8778d7c849b02c401b807305be0f541328e8f047243cc7458ee71cb20fc47b99299049a0ad48574265806e0c5c13242df86aa02c2132d0f3068102c60588d4683bf1b0c1c1845d22ea1ec43ea87f904c9053628183af03be01247638941029902c60588c9c84b30f3c27a838c849b011401783af1ee6211492b93ed253a2d5c49841dfa3de1bbc0228503075e503c7ad8049120e10c47b340b19afa02c46bc41cb879e13d493840b180e602c410f8d57039635ec2cc823907de0a2c04d80011f723db43b0831f1105072e10f850301021d8441387a3106235ec11c91ff10be0bfc12e419983323c120e1c46302964fac95480cd2671068e6ab8121043e02040d18e57007a0fa4079c12101021d7c3fe87590fa63dac22d83bd227e0bba058cd791aae01cc10f905701621d842278080816303cc03981c3043e415c37785030afa0fd43d18045276602c20e1cd5720ae113c10f83f503be0a1472740f380e60b9c23b90570dde140c2be83f51aae03cc10d81c3161e02043b087a3016347bc2d680b1039608cc1268ec7281e074412c89068387355c10d847700e6415c07980810ec21d7c3fe87a30d860b9c8f780450dde140c2be83f50b5a02c40e58233049a0d6422e8485082a00bc1d7927127663d6c21b84cf03860b7c483435996963b1c12d81d1281d0b9e82b82e71caa370408b836903bd0b9e6b2821f20ae0f740ef418b8ab618c431e8fc703161e1a0efc6ef0a060fa40828081026e1d640ef882a851708e410d87670eda3d143d191ff063e09720fec1a3010107de7a392fe83471d647648761104e4bfc4818e5482e30efc0b8828a816316b40588fa680e702bc03980c1813e02e2039c0af006e01cc0608163066e0ea465440c180e60f9403980af006e33fc06080eb82c60ea419b40c199ee00dc67e8ccf21e633e4673853f084e076c075852103ee29bc0fe89c480e702bc01b85b30346012c03982e71aa614143678a8b018210742d190b90a5e3f2c77783f7062f0ea40b142e7a1e600dc17381630752176c75294131d510b9e00a803710360c5c6b44217802a35aa039c1a3015e43cc01b8217066e0b9c0398d45274e3542039ce3d1c5e01cc70f4217802a176c19b8d688347351c6ba80af06b218941e890f307d6068c94c89750a4200ac1cd8239042e076c913825b0016424c3cf43a992ea0f4487985050d9e43bc212817b107a503a1cdce8b0a0a1b3c877821704724aa40868e171b7d068e1ac81a3015e35947738624834702bc879803717a63a2c5ea85050d9e03042d1841b2172450c23381a286b3351c0578355a1e60cdc1a0c03706030c046bd433787a200bc87983af24e24a6429b82ab083d0aee15d855e864b109c8978a50863300546b843019aee3b9c6b241bd9cde504c73a416799ce3b9c67c410597be0202057c0af0026353a057c0af064a004c0de81671a8e00c41808141020a02b48a9815101ce21d406d8c14820b050426f83d3060a49c494c8521020a13440e4821323de0c62082c129092a0412180c4df07be00c41368337015a0fec4e3915306021f9a19bcb5d00ca00c41e99271253225d420d841d0a423f6c6ed915b1d9e1f9c10984d125c60c0608682f11a3d059e1928013037a059c00a840b0602374c2848341066e313a1a0ce1b075e2952180c167064a06f400983410a120c041d7835486633b3c1989274868300540328b7f170602746a14167864a004c0de8b8b170e37447128d57013b0fb426e8459211202743fc8599286902760a084592112047c3fc88011d921f7ca1a8789222a486404e84bd0b3a059c01d91f1067e0d62192c0af0026354c0de8d47064a0d041cd8d490a0a0f7c26f83fb0fd23d141d483df09be0fec3f38ec9120a34821d4c12b09a2084c1e992a90d664bec6a8439b860a0f4c0d38d4886830c141d083d3189e137c282812b09a2084c1a08c5722b6078c3f484571e8a519c251434187a6069a192c1bd00260c94057432f865e0cce3618d42864b351c5aa87e91f4a136422c8d430d860c94241833184264c82192cf451f4a1b0c3a2833086370c146a3409582560252169c029071109ae00a8ccc839b427402283af005e47bc16883c1039a0e920b0c225157902be0098d53037a05846a3831b04d602bc1698cbb201e2ff2169cd4304aa0f7c0819097023630ea135cd4304da005413582d3199909ae1e7927104d64a6405584a685a700541698dce86370c6c6a38c9707be137c12a83ff0fd240447c38c148637351c0b08d43002a0f3c18d8ccd09be4a642908223002a333476781a719b10c6e12a83cf060a4a6429081c923de137c18ccecf1aa10c4e33983a8860b00546a242d3a7622e7a0b0c30505a60c4c6688161002a0c6c666416189b211646a18015199a47bc1188cd904460582189c30504aa00ac5e642d3860a325c1ef8d4304aa0b4c0818c4f1a860b4c00a81c91c350c1666782551a86389422c84d705dd0b5e8f78cd485a7095422c84d905dd097e4ff808711bd078e4398f26831b1e8c4188ec9007106268aa84b5001905fe3ad864882f340ac64e416190de) (ReplayFast.packedGroup 6 0xdc0b38b5b0325070e00a82651acd064e01b8d791aae00dc0b3802b00fe1d843c787a3104e10d46bb418d802a33cc1258cee8317088499a418583fe4cd2034c19100d2064a0b8c3df1635059e10d821f1abd038626d8cf681830f8c5aa8459001a1f9a049ce5f1f7200e63ac8ec90ec220c43d18bb50072397a037cfad1abe087c66e406d8c4600dc310406b8ec206343ac402d805a1c0c035803700de01140368b13005e43cc1e883a102c649fc1d792990a6e059c4ba8921083603040b88093281638d2060c52f0a6e2c4c5c686490d9203041f8877480db01bc0358167226200b4381806f00d643cc0b3806d24fe106c4ba85b301c2012c01b81630742030436484930cbe49ac1bd844682cf01bc19b806a81c301bc03583d1253200dc016870321e60ebc93f816307420cdc4ba806d2262030424985c91aae03844fa821b19ed03061e88703084a179a037c06f060a351c037c06b006e00b48798167002a03040378ced19ba076c27b8215058501be1f18015018209c411c806e82cf01ac01680c121e606140b390f3030a062ca098e52831746ec4814185806e33f4744836903b643dc3b087a31e52355a037c4cd171d01ae035806f1a9d05c61f882a3132501be016806f030a0e84035817080db0ebc0364185830a40ac016806f00d6005431f8cee830b00b4037806b030a027c0e14185805a01bc035801519de104c72f406f80d635e2036c9bb0332503a035c02d00d640ac38186d900da0e8481584f7013e3ed448582130e061b641e9802f07f21fa45058015031501b66a3802d1aae1aec99f870306ba292c0be8185122229ec03683b314bd01b64de844d151901ae016806b00da09640e5806f079e49c420d92990cc214844ba84f715aa2c4c7ed8cd903a71ffc767406f89ee0f3c0178703199a09ac2808cd303a6097c1d9806f19a909ae017870314aa0ecc66a892127590966016806d00d61c0c12c8195039633441f183ff0fd23d143ff86b9256216fc66c852705ad0966036806b04d6072e036806b005a1c0c0ca816080db351c035c02d00d6072c036825904320f3c94c8521280247bc1f184f707fe3b3c3f48f450b7e1aec672406f92420ee4037425f864a0e3212cc06d039601ac016801509ee080c1d9840319da1fbc3a4825e840713dc00a8ae315be08641e7802f108a0e342908ecf19e23f841f18ceb1be23372036c1cb00d600b412c821900da0f8c27b83ff0fd21fbc7a287a310621d2412f8d0323de341c11c820325f5097e0ed867b0a4e15ca036c3af00d9096610c81cb00d600b412c83b3043200546748ced1f32149c84887e884b3072c035802d049700540368ce8839701ac31f802c80db0f8c129406b805a097c1d9806b00da1c0c12c8d7680d7097c1d9802f005a1c0c0e5806b124208646ab82310d7623d45028a07089a112c4ff849313ed01ae3818e790cf6092c2c6806a84bf072c0168219193a35cc01588450a423ee43b08827268a16fa12cc67b0495072e016821909da072c1d98d7703b619ec12c41cb8396327212cc5270ae61574847424b83b60ec477f89d2833300bc0cc41cb8d7200ac87b8f6d0ec21d7c1de88270ffa11fc11b908e83871c0c36c8d5f002a3f5c475418b91d61aec720406b80d623a20b8c63f194903ae11c852a817313dc33d871b1f1d02c677a92d680e73e9c17681d6805b02c407583a1063203ac04f80b901d6027c0e18073267e0e84815802d0396386c01e8e2f1c62386c281890b04260f4c29384891c660fd437781710b5a092c0c585fa839703ac04f80730162140c4858213267e13ac12f41c380e602c4075809f074202e400a83e30a06027c4858213267e40ac016825f09d6397472f8e41037b0ff40a6c7e90fde3d143c587a3086903ae0588073029a00dc0758d53002a43cc1e881bd19e634741f883af1ee64a6411c8f01141906f61e880150b66012c0de804507e24a64151915f094243820ded0f3037903ae058814d006e03ac182814d006e03ac03980b1029a00542d9804b07a200bc879850303962b8c12c84eb19d2118c5a986cf21de168c66e81c3049a17341b7837502fa10941c2903484b343cc67688df14aa01ac0ed89c8839702c40a6803702aa4c9c8eb4155802a35ba0a6c1551a9e05540588073192e354c18283f116260114151814d075e0e942188f73128249540f98d51109635320aac0b100e6055458781571b2a0fc41d780451ee62504151814d24aa495c16f8d9282ab02c4039815507ca32a41f883af12824954183825907e23dcc92b804527660ebc16f804507e20a8c0e58d0682ab02c40aa807284b30ebc28189da82ab096418c83f1075e250417382ff02aa365a17fcfdf1b0d0b9e1328d6284b30b9c17f825883e7154c0f98ec7281d096602283f105460ebc017830702aa2cf412c4155843e055212cc2591b090c1e02283f1054600bc7b2814c85ff099402283f105460f8c10f84eb07fe4ecc45e814d04723582173c01505ce0bfa01ccbb900710bfe10f8d67079e0bfc181c1551add0bfe1fa812c85cf00541328d5485bf08e45064265843a0e2a0aac23902a900e601c8e60816302c404f80b904c90b761d29215060509966be80b1205601cc6b98d7904ca00b604f83d30a0640ac01683b320ce2bd4330828901da107c785864700e20adc15a836f1611)) (q (ReplayFast.packedGroup 6 0x38420efd42116d9075601885a7214a0f4c1f890e10b6211ac107801f033a0a8c324409f813e2b647078c98813f027c090926f1945048684f8ca4813f027c93781211ab9027e84f809f1abd070e0e181d507c2077c03291990fd23d147d280151632079c2038d5483cf284466e41df802a41cc7078cdc83ab070c00a80271d6635520e1c0150386427c0ab41c3a4de35aa0c9c2270325066635c869e81ef0f4c35080c31e1e298206fc19901ee2cec653803507c613ac9498b150fce1fac06c80df1d921d4c78380991ef60cf40ea823f0f2e2cfc3a340f7838603dc013803707c613ac9c48f4a81ef03dc0e141cb83ce072a0e1c19903860054136926f1936328c0e5c3f3075a24640e541c3833209b493781c303be079e30783f5075a152c2a88919086210bc2d585fb1e5e1bd40f490410b1d077e00a8add15c2123a0e5c60f075a213c18441c9844e0bba0e1caf715f6123a0ccd073033106f635e80b986be02e20ccc19904da468c6a091a300ca03d45b6419984da066400a81bd1ade00dc6b641bd837a350401b8d3e837b06f401a80311ea61f9c3f587f11d921d4c3c489670466364c1178ebd1ac2043406d901700aa0d5c1af81d104f2185c6cb41bd806e06f407a8d8e837b00d47a988470fd506660cc94211a3d06661e9826d002a06640328d55163a2c840de8d6f220a35a20dec11f068602720ccc19924de34f46a080f5875a243c2968af507a6152c18e80f5079506660cc8d6103470f4c0d140ff8452461c04580ff1f3d068e11485ad230e022c07f9046833313cc7a987e9031b3e947a2840682fb1164a1a417b87b2169c9484175845606ca081c221020505166af8121a862265a07bd43108f903ce1128ba281c316647b5409f824250c4825405180da142c0284093a5fe08e441487a51ff901be381860d015d01ae2df85bb0a420ef47d8839080bf08cc29d84da80730054674402d8072350c035806f00be00b2037d0f323de0382016c06b005a01bc19b861c80df00b4036806b0072350c030803707e63dcc2f5809280d70c6c01cc039013e0ebc022802d079e25d4422806b00de49c4070806d0836129c877852f02f63dd475a8f7326b20acc1f882ba813f00e404f833701c30ebc017802d00c2187430f805b281e038c06786730aea07cc94c839107820f0c54b92551e25033e1d780451ee64d641598144813f00e40168061006e47bc1f9806d1ee617ac2f6809307e63dcc2aa8703008a0a8c1d78f5b009247bc2ec83a102b212bc0e480cf04624214254850320ae10c426787cf02663d9c0ba892f124624a4477833f0dd20b2c7b7409387e63dcc2aa804505460ebc7ad804923de0e8401781c9046242142819057128210c4267813324aa3d9c21b897103320c3c0f3896880e70fc42d8405f875e011401683cf12ea2114938841d083601ac253806f00da187428286cf21de171429784a5084a05ec02f8f751e3a066439e406f879e49c420d83af108a011402d8575281e4d6407185f080d70f3c938841b083a25d4022802d00c20fcc1518fda80b715ec2c28f7307824a6201cc02d01c243cc039861f00b61c0c1d990f3002a00e4815884500de14846b6806b002a33c456e81fb221d01ae4248d6e8073005438190f31f6a0ecc01780610072027c99f890f15ea06e408685850a6a160420a828901da01dc24b80710db605f439e86f3069a03dc23c4039802a01bc03580391c8a2e74720808923f101ae00a8e7119de397c11c84108073005401c8cf115ba33a404493a48073005413280931cc200e4000808105163b9202dc0e100e6016c87983b3108a40ac64e8d790a4221246bd405b9aae00b407090f300e6187c1d9802f00c2072c035809f267e016c4878af5042a06e42c285350b020a240768077092e01c436d817d0e7a1bcc1a6815b1ae603cc26b8e8081e71b0c95f89b080d701cc07090f301e601ac07040f39caa393c0d18ce680d701cc8798d5700d633f467a81f719f501ae6ab816700d639ec746812103f901ae0b38d5703462f3c5e58e7d120601ac145808080e701cc01680e10c1a43cc1d980f3205600540c68cef040633ca0c6c0150c7e35c2079c0151aaa00b430690f30db201847da8015076603cc0c68e73178a33bc72f84f7013e0f4c4878af50d7a238c29a852d111a141a0c6c015076643cc10e818d07a6243c57a83190a4214d42968289111a094c6f88e5a81e700540e18d6c80e703841d990f3005a01cc81588450a4232740678d570c1a35e4015807f0ec2209c7f885be80e70384039802d0c1a0ecc0308c9d013e4cfc1e9890f15ea161429a852d0512125c4468f59119501ce6ab81cb005a03848798d6502ce02043ac8ec90ec21f1403d8d570c1a3ed401e8ecd046601cc6ab80f31af1064e7b583bd05dd01ce73d80731cfd038601680e10c3a064c00a8d55005e2d141f2801504360c0a0c9c30101c300dc7da80e1002a35b46aa81bd042d03860c98179006e35e46ab81cb01c235920e5c10d267e3fca070c193005a01b47da8d5701c2016c6b981df1aea140c37781cb1a4d077ea048d2681c3038467a41cb88ba1b0c01e81df0b2e0a8440f87f9262e12142418521082a44fc4b787dd099e1dbc9bb40e199f2339c01e8d57043a00dc7da82310a4e076c98b92270b5a207c11987d304163ac428e80e08327) (ReplayFast.packedGroup 6 0x2b640b8802701f6089c6b04007822200440038ca1194e05c465484e507fe1fa47a28c9904464d82008cca1006a511464a400782e232841bb8505000e004459d8b03091d004628283770c324d040db803504da166402a810d02421cb400887e480ab12b41e784a3093e1b1c2a74007806a0ff43f38ec9013204dc3f587e30ea61fbc41889050242064406b942300aa001c6538599248a12ac25a84b30bc2328c2b384548243049c649411589be5152088c171193e00d401383fd01f6484ca1191e30fd21f9c9b6822703760b3c8088ec91ab62e845d2904b17562414a3e877b0245040e33a831281f3175495982a321d5029e1fe87e71d9234b44828d8a808f05c402380a701f2040c0889022820705c484f90230f522db207cc0f9198e3434088911c81f3427c11580f9020606940d0410388061f9c3f58ec90ea6040c23d8d0a820711845d540f98332054a053c04702e2029c01380f91abe05bc95a81151a5903e60b8909f0456040c07c80f112aa1d8c4cb40f18c2e03c207cc1710ec603e2081d09f02e20ffc3f49011132e0572053c0a709be3282053c0a7196a51bc68640a7a13e0492023c171008e029c09081a902064e2c8114103950e11a4409810312a906a60138171256a4e2c0b883ff0fd240447c38027256a427c07c846910260f44086850d11be128c2e181a911ba06bc45b40f9932e03e2090c121033211a40d0881325ee331a0d0c1a119861394665419987ce3402090c1210249011e077804702df137c6c5404786f2169c84f816f008e11a48f683db0205011e966804707f905be11583e302de049c57c8199006a3bc43a78ec912ce026411981370043432c01090208333345c2728d0a82df137c7af40ef81de357c84f815da4de357207cd26f1c8d03be07c80ef0442329207cd09f0b4e03e20a9cd03006a057207cc0f908d247b41ed84c1024b100c3f5875308f6328a07cc403008f1fa4808804681df100c3f490111f0e3292023c997193d00fe0238c15008e00fc18240c3806243fc11685a70e664294776408f81b634c201fc047007e023c07c40bf972a2e44247408f84da03d49378d4c807f011c07c80bf015a242c10980c3011e00fc07781251bb6468c6d34125875a243c29084771d9e13cc4cc40efa842376201fc21307c6065423b8d43166a266401f408f818603e41e98031015a023c086890b04260f8c6a180ef2522165c09283ad1a62353c2798acc824b06546a1890b04262cd469840ef806a084c23b840b03860eb44878af50a4210546a78ecf1bb6429c71c40c381f202b493d40bf808e0f8c07c847704da066409280bf075a243c57a85210a5a14d420a80c307e203bc1098d5102a6353a077c90b09a2060c0b780ed083e0f2c23584ca8187030c6d380ef1c71030e6a584d901860cc46d240c3a382241205fc3e30c3a06d41f883fd0fd23e940618da71c7e13ac05f40c387fa1fa47a280c30426065419992fa832b49bc71d40c387fa1fa47a28fa507a6242c2688181030604346a18d4f0d8616642d892fb0b6e14844878a610646030c1268194836b06d430e8da1038602bc71b8e3908ba242c26884f10306078a0dac61d095206d405784d1021a177c6904125808e066407c81bf024a070c1d68d4b15ea105448785210426073c1978e3e839f13647678d4e8387084c30e81b50385049609283d32522081c53141c39c6e38e495880ae836b18741098035095202bc3368e3d256238ea0ccc0f904da50a46a1819903460db404681b3845a07520d1d26f1b4506660da80f882f73b243ef809b097208cc97a40f9992e0f8c1fe87f11f56073c825408da4de38d2023c047011a027a04ec11f0332027204fc01518310236023808d01f20f8c83984eb184a00dc04f81a3184903fe1e980fe81f309b404680f907c613ac1ff87e9202205ec5ff91d91abd05ee1f184eb07fe1fa47a290110232072c4cb8c0b18121b0c111903c8233265c60640f9806e3092046c11900620f4c23b808d20e604c489c409f813e03e401fc3ff0fd23e947a2803e81f330f45628c2a807f101c01f409f988e2b1461b408d8232027c04684eb182e0f841ff87e91e8a3e946098407184500fe01f8d1e813f00c423b90b510ce04c40bd90b501f20f842ec83ff0fd23e9485a80f90062219c086822f229250a41e98c4901f211dc284809f0d661a7c60f411988ee070c3e7811907c213ac335411983862ffc0d98c0b17fe0f4408c41c397ee070c0708c168387308c0e1847705060f8460f84d90cd5070e1f8836083672fe4275803f0ffa1fb49d2411987c22fe427593a508ba046433f87e9181e3e9430b84830d66037e2d39384808f011c06f409f8a6e169c2e9829d0c2e09d41338687036642c41304047813e070c13681d103be0eb457a803107a644e4839890f0a5a14d423b8131082a043493a82290b66176423b829d01ce03b414483cb161a011c5438d5b1a7607a68ad8fe520a1011e1f8804683a3070c04f81df20e616642d9803500620f4c1f085d9045244e40868b6d09e646643f487ef0fce1fac3f88fa51e8a20c476487530f12101c997809b22d64864119823b01b6405c58b805506ae0b240e882790f5a186c3e487031341077e0ef90732852508469f4047874a0e8c948801f008e1d2c94e8e49057e0bac1b986fa83bf41cc0ef41e7a4de)))) (q (q (q (ReplayFast.packedGroup 6 0x4daa0c1c00703020242096c12d00d9060610c8ebe8233152ca0180a6822b00c41e980f5075a0a341c6410787960e8c2ba88ce81f3024400383ff0fd23e947a283988123005407c8091183103e60488157012203e40834091812205bc61140fd8aa216ac3068057015d024604880fd000e0944a2340fd82de02448988007006e03f460685db190903f6025816f0122001c11c8037226205c407e800704a207e40038239226209440548115023230245ff81db042a096c44988a3112a07d43cf85c70402002c000878b03620b6208cc5db000d04560038c071ee2320a07ec5a707aa2b2c1d68533277a005c44280fd26ae107408186490d9217541098007022a046460783bb17fd046645e8ba8822b301c6ad864d190d024608a803702de012c0038251023205c4a148091150a31fc63c8c5b047208541169173037e050c6184091a852001c12881f90062169c11690ff218206fc852810d0262060c0c0829d000e09440df92cf006e05c404582f304ae170c0488c1682330f642d39291036504560b78115000e0464602808b0cb104660b78115006e05c4003816f09d6061208ac037000e094408a8119180a2a1477e8c7e823300dc00384eb08061fa4808811907c206164bd8bf68233046462f4115875a0fc45658017074a10bc0e293bd0cae0f442d393bf022a131c3098c27252212fc3e7813305c905fe9738402812b069c036401b800e09448b08349015a006c04a416fa456001a0aec25103b207e44514125806a09447728767202213347c341158b4e0fc49df93bd116611ac5cb405787ea015a083c015006e35ba07cd23b000d03ce3079048811713ac04540c387c62d0a05fc4f303d1023e09b851e80af1bbc30685fa807f091c82e4007800e30540038057007e023c2ec8015017e2e0c5bf848e817f023c13680a70bb249bc05f408f860a00c406180f307c607e404794470c3a38ec057867b03c21c0c49089d2811f16cc30e808f07fa02bca1087e916da3d1409584d11a86084c9b040f380622b2c6a7808f075a243c29093c91a85030e1f8826d0132118c1f183fd0fce3b247cd81371efe1fac3a9826d024a2db427a912c811b0fc406181b280af001c01f8057060a00dc04680270309029e1e787d10a960eb400b8675071a3f8418e408d879e09b456a926f19aa16ac256904680af015c01f8007002a03cc6a280a7015203e41f18195011a009c5d484df0fd21f9c7a590111d92084c8258f9b120a436c0868137034608cc88586dc81f30eb41e7826d1a9e2b2c29993bd002e221420e810321d603f46a9802704da13dc99a88cb0426124c07c40f3800e325a053cc9715b2023e5cc8b9b091d015e00383e3007e02a464b802707fa508c3f487e701ae4044764904b1f36043409b818f011d00fe003803f1a91001e003809f000e00fc13680f3183a015c079826d007e001c60e80a7022a0f4c0189139021a308c08391310a22307a08ac15d184a308460b84f90a4e0452053d1b1184600c404c8107184a029c60f415da062304a079c00717ee2d6c1108c168033049c00c85350a0a015200cc3ad079e22144309357071e107400c90dc814f050c22f84df07c62ea4793925f0fcd022e26f8c78800f00fc003815d007e001c079826d014e015e81883d307e608a4122908b0b5a022c7cf918723ea0d2c02b846514ae122c86880e714c2195415b832082db0a7420e866281e7001c01f80f302bb100481889b681e7001c01f80f2824704e488c913c81e703cc053942100620f4c89c812300623e240948d3f22620f8c0148d3d1a7607842308388824700c47c4877c814f508405340f381e6057409180311f120eb4073816d00623e2427c80db27a505b6487852100623e246a080311f12475c69987e904460a1a0aec0f302e241cc54383f90fce3b2469c815d251a3a520aed2c922b61f9c764928d1afd04561118ece81e709b4079811502475084091415384463afa092c0351ff1048e0188f8916d903ce1f883ad123200441d680f302b2243c29a83f115ea039c20f842f161a0e8c4fe857514ba0e5c47e40f38132029a068caf507a604a496f877322de46bc068801d13e1029e8398d38800f00fc0038123014e005401b80f31ad9029e13681cb024a2cdc08883f3079e3e7c23483e3006e029a092c0f3006e49bc74c4123800e0f9413683e30396328c1fe87eb0ea611ea090c3cf025904461e7945681f71b3c30b80de808f00546774007800e011c07d8157213e009c00a926f0316390a07dc0150ce233ba023c3e515b20552003c03f000e03ec023826d022204841e7802707e244c404c8eab17e6456427a8e1525360434a294121a26202649f281e70132118c1e783f11fba16c489885011efa13d494d849d021a44cc8258393202200643f4856925a205fa088c0fb022204569378d808223427c6c140fb81e6011a077c50108c60f3c1f884f50b62264c94d849d085e1b5426584c924aa05b438e8448808f327c13680470132049427c8c9481330fc41d689190021011e23183f10a023df49378ca300230eb41e783f109ea16c41c68861003215a48204007807e001c1f28011002a35a40b880270229004600880151cca49bc34d401189be05c41ff87e71d92241400a8011213e03bc6dc401187ca00540138171256a0574077843a800f00fc1368047000e) (ReplayFast.packedGroup 6 0x16cc00291990fd21f9c7d28f45011e022204ac3af033a48541e0908481230e0412090ae811301141d7802f01125002047c4f30b32001402283af039a07c40508f75010a14849dc82b9011e18640be8d10811f166428488732236356a044c3c11ee6034c1d24085808a0ebc83c4061800a018c0038061010a341c1f18e051c961d8c5cf408580c2350404282250111022e19a80bb025e03a401182c105d21654290936f0d7e1b0c1b287cd0f92210c3dd8667067224ac102893e811350cc042c061000a018c0038ca681030ebc0228f7502060fc41d2842f086203a4342859520820bf4376874109864fd2030cb3700c200140318007193d018603084eb22b61fa403fd01123b101ce1f0937a80c30014031800700fe0b6c030807f04260f842cc800507e23dcc29d8063000e00348ad87ef1062178c11987e91f4a0ebc02283a5086201cc8d48081082a126c8a84073875e01141f883a5085e10c47b98103253a145c7ba807324e20f14105820d03360e042ba904104f20bec1be4073870e01cc1e540818a7616641f0915b0fde20c42f182330fd23e9400283af008a040c79991a9078a105410580bf25ca0e04655820b0336083417c8d630c3207b203fc00500c6001c006915b0fd23d1497d86c3197a0f842cc800507e23dcc29d8063000e00348ad87ef106217842f1833f09524ac43f48f4525f6498442d86c3265e1f9c764806107c2166400283af008a0fc41d28ad7243208ec75f874719c20b040f885f91ee9018600d8004804b16cc0028251004a01fc1288061004a16cc00283af121e016c29080af081e0b8a030c02504a216cc002806100ff02ac028c1cd0c3a014438180ae80c300940b882510b6600141d7890f15ea148420a805b015e1c0c207850b00be1a24702405f930e1ae48e482130fd213447d2941680b700141d78af5121e011430e805b0aea3dd4789935880ab3c4c7ba4025800a094400dc063000e02ac002802f075e0fc402291570749003627584f91981001e1d7804507e20e942178f7302060f4c4878af50a2e19842d88648800b0f8c0b78015183200340038251012216cc1f9802500be00141e7801b09ee046409680ae8037006c002c05f004a0034002816f0116015427584f71902415c13f405f804a00341f9818f050a062a012c00712f6001200dc111001b0f8c00a816f1832001403d800704a202a400d8091043e16cc030800d079e017c27b80af0c3a0eb43dc88490a4221841c7841d004a01fc118829d0ec222a441393d080bf006c26a8007000a017c048400d800e024410f816f01160fc411c800d01023adc275828b18b50036003823901221d648088ec9001a455422b808e80c3018400d84d502de02442d98abb1572204426f84eb190a31fc07783cf08c610743664061803613540038005012206140c7818b00bf017c086805480bf0f3c2cc821f0ee61acc8ff8f6d103e00049f84055800a001c32780908037001c0028091043e05bc20187e90fce4044764807f00023b946124005800a05bc04f400580be05bc5fb808507a6001c12880910b66015408c8005031e13dc04a80ae800b021402a811907e60f4c0b783e3072a0244003825107fe1fa43f787e70fe23d143c587a30e921e247cf85ad08ae11a4233801b042601840028435186a050c09d85e5012a3112002c16f0122001c1288a9d15423174195816d000a060a030cd5b086a320a002c59b0b3a16fc002825b0ca208cc11a80c080ab02140038251012216cc04484d5031e04ac27b80af00c2187430f83ad1bea243c2c080550cea0af4156891a811305bc1f1800701220ffc3f787e7106202246128ec9020102263f48f4502de02440038aad190a356c10e8088810b05bc045808507e60f4c0b783e3000e02441ff87e90fde3d143c587a31f3e16b422b80f71552316c07a810681ef024400383ff0fde1d243d187e91e8a0fcc1ca816f04a203e46ad8a9d15422a7c07a8219065631740b685b904b616fc2cd859d046608d435f80c18bb215b429d85450c0a202c36f880908463ce2042c16f011605bc1f1800704a202442d983ff0fde1f9c4188ec9010a31e463f8189172502160b78091000e03e46ad80c118bd017e02f816f17ed017e04283d307e23f04042816f022a017c1f184eb18f60ff43f480f70fdd017e042811502de024400383e307fe1fa43f78f450f161e8c3a4805f01f2041e21a8c7a80bf05bc02f8c5c81ef3d143d1874900bd02161e983f1012203dc083846302563d341e684d10d66165c10980850b75041e0b78091000e09440a7810709d631fc1f18a8504720864976410782de02440038403020e1fa42908fa51e8a298420a816d043a26bc63f8aa701134d84044416d8a4e31720a7c16f0122001c1d6890f0a42041c27582f4820f05bc048800708061fa47a28107043a4c5c7678c7e820f05bc003809105c6317a07bc03107e2024400382510b66018c05680f708c602648a9814f0c3a0f4c23183cd121607e40b684f51fba081c4518a61065644cc18640f7812216cc003825101ee158430e80ad068903de0038251015a271c1e983f102de02442d98073020e187434c80f711d5041e03183ad121e2bd42968106831f05bc26f84f91885017e2b08091000e094410c852703b6060c2b6825b0b2e017a0c5c16f09d613e4620418582de)) (q (ReplayFast.packedGroup 6 0x124c04e8065014a027e04f91d7011f1fa4808808e813f33b40d68cf2813b00142eb90f309f2100c3f49011011e33b466e80b919e5021e2d9804b000a43cc00483cf005e0ebc022897524e24a640b181030b46106c297926b0d92019c01680ab013e0184039d40f253a4d6415d80ce80cf4a64297816324e243cc0528061281e09cc13485d280c30ebc017806100ce17e406482a90ab2033a033c09d26b1006e00d80870012001403380d100e6388405e8e6a80e7006c04380c10036021c00480d101a6475c3f787a30fd23d142cc8005005a01940c0807281a7149c70f40d19ada00141e790670a4203063ff8005005a185403240678036021c1f080090182019c71040c181a22b64060852719d90346002802d00ca0f841e790670a420304710851319dd0306002802d00ca3b0466682190c29027e1e783f10d420b741e686ad01a1021e002800900aa0f3c9389299094e106c20e83af008a040c016897500c6027c0088781038e016c057870306fe143422390b10cbe0d442518087041902fe057870309f9027e002802d0155006e00d8d6d0036002400283cf15b20a3c64d4051848617ca00dc00500120f3c9389299013e129c052801b1a7e00141e792990a423b0400283cf253214841d78045020649c404b82db1d9e137c0288cc280370014004801b00a9018690a916d166101561e794008037002400d84f907c20ffc3f4901100aa265c6af4055800a0f3c05f929880370014004809f194a13e400d405187e213d200dc00503e2503c06b83cf24e20ebc02292990206025c29085991d9e456c10987e90fde1fc47a288310f1216dc0088f1326b214ec2ba929f046609e41ab816b064e3262004c0090802014402a801b00124a4c00a87e920220184047c9971aa90186002802d216a326a02ac00900aa01941f091990fde1e8c00a8d5500c20c12039ce1f1c86018611c924080ab006c004806500e6002400a8025800a175c64d401b8012055400481570012006c0328005005a029483784eb0012006c0328005005a456c3f4802500c23d148088599002a2a4c0a9805480c3456c3f48f4525f61b0c808801500ab476466e4025a2b61f9c76487e91e8a0f8400280a5012e50ec1d981f10066026c119936906324ac49dc82130a4209dc2c883708037006c0048015004a388c73883e325f23912012c015001235b400d800900aa13cc8ad87e91e8a3e9420380611a860864012406187a60014833852103a5015600d83e10012015494a821f060901561f08015199a4be466e401b8036014600481548037006c89a8004804b0f8427983ff0fd23d147d28015080e3b3c2938e428037002400a83e51aaa03846b64009811e037c0048061000a009403d801b0156058a00dc02500f60184004801b01560142012c00500aa009493f841502c60184004801b005e02ac0608e0d224e49d2060c00500aa00940b18061001202ac017912700aa0094002806124fe43cc004801b082a49d46ea8e090472076c543841524ea05fc10a8d5a804b0184004801b004a00141d78e0b198e376470a816900b6100c075801280ab030400283af07a23ccc29b852f00c2018c0228103005e49fc8798163001202ac1558649003601541e3817101a6105425084f307fe1fa47d290ff021a49d424380ef0d66188487f829902620bf46ad815b0e561ac2077c487129e1acc04392ac81a7006c03085088183006c03084f300120144055805b0d3a02ba02ac3af15ea243c0228f73074a4a7402a401b800a018400d8009800a0024030806301a6030406fc061004a360a060c0050012018403180c101a70ebc1e88f330a6e14bc0b1927f008a040c25090f3005e08ac15580910c924d647898f7504c609cc0ba86a501bd03060608061004a34fa060c0c1001205c49bd40c1800a027c0308025194a023e19b8004801300140308025011e002419b8e9e8013023c0028061004a002419b8e1480130184012808f07c64dec1f88005013e018c1d7804502060f8c6648d19094209ec9498009196d023e0028061004a023c06083371c05030604780c1000a0184012833707c200ac27c8de525690306002809f00c2009419b8d04811f023c0028061004a0cdc69f408f80e601840128005075e01141f883a5085e027c0318103011e1dd4652409da15e0aa429c408f800a0ebc04f8f3307a23292030c005075e0114081802f005a50ec04b80a51ec6414c15b82b5019e42bc75a9249235100960308171004a16cc047840b07fe1fa47d28f4500a202ac02d80af013a1c0c7198e2d1ba6142c370814112f20d4c53e409d8b66016c0578005075e2bd420a809d114238e2028c051000902762d98005075e243c02d8521277202ba047c08f00c2027474a8e0509ce001404f81611a0d027604e80610b6600140448005075e01140f88f75010a02fe2908ec0813b023c002809f00c216cc02283af1a0233040cc814124da1f9c7648681046602747ba909d03e209a42d780950415027600280850a423b3c1118cde811f0184047809d017e350204ecb3b000a027c6878cc916060274672408f800a01842d9808f011200141d7804503e23dd40428521044a2a1c76740bf844a50ca04fc3af0142243c2538af4811f01842d98005011e02240028045075e07340f880a11eea4e6c042852105b63b3a047c06102e2) (ReplayFast.packedGroup 6 0x300a0a6c0051aed05160028e86827700146394133800a3952098c0051af104be0028e2a825b00147124115800a33d2088c0051cf5041e0028e788203001473f40f9800a39da07bc00519ed03ce0028e8481e3001463740ef800a2c9a075c0051ae9038e0028d7a81c300146be40df800a2ca2069c005164503460028e7c819f001471340c9800a3742063c0051a4d030e0028dc0818300146de40bf800a370a05ec005185d02ee0028db0817300146cf40a1800a38a204fc00518e102760028d64812f0014630408f800a394a043c00519cd01f60028e4e80f3001470c4065800a31b2031c00518ed017e0028c4c80a300145734049800a05e2012c41b0049011e0028c1a801707d412d800b001a1e7a020c0051ae500e60028d468037001469b4015800a3272008d2911a5100363c58366800b0044002400985223e7a002c041000a0034016803900f602ac00a830b001100561f1801b0072012427c80470029012600682b103ca350a00ac0151c823d245cf4047803613e401c801507c6003400483cf008e247c1ff80010fd251148088b9f23ee01f2023c2550a62350a01cc011003613e400a83e3001a002401b8005005e0f941e98039008e3ccc1c68521082a018c02891990fd21f9c7d2878b1d9241446a1805f0ffe358c306804880c70f4c002801b0072011c799802f071a198400a83e3001a00b4031800909520194296807925f22b1403ecb631b5101e61e98b851119019623b801b002a0f8c0068009006e00142d78ee300ca4be43224065802a18d2023c3d3003600541f1800d001200141d98f53158a1fa43f38fa51e8a1e2c764806525f236a45b187ff008d019600682951a8500e600a80791ace001401783d3071a3ccc00d84f9002a0f8c006802d001200dc3ff8039225e0ffc02880650c1a16041bf87c10a1a031a01cc3d3007101e600d84f9002a0f8c006800507660fec3f487ef1e8a1e2c3d180791c36390421a8e5c80f3006c1f184f907f600141d983d3002a00343ff803900cb1f9c76487e90f163514024814d1ad501266ad80478536445201cd3970011006e002800d005a0194008c009000a0fcc7b9855523de0ebc006802d006e00bc2578bf507a602aa006c009001a006c00880370289006e01c8011001a002401b8005003647bc02a8e0300563e843f49011273201f2020c009006e055a01cc005001215bc0088037003601546c1401b801200dc0ab8011966e003600d8011000a025c0048037226a00340e58065007201040618046801b002401b8011003600140068d051a26357c6638fa1002a06f43f38cef1a360ebc1f98e1320023432006c0090022006c0028049075e01141f98f5b1ee6108429d8079001a338465e852725261fbc3f38749200215ac6ad867b1c26358a006c0090022006c0028049075e001402480451eb6108403c86c3001a126c09a8037129a252436c8e130a1101e66818cdf19823e8411185270fd21f9c7a287df0b7e054c35d83bd1a1212ec7098d008093019401c80c30083005466e401b801200dc00280a5003615bc1f98f730aaa42141e1909d012e0ebc022810300923b1c1b5802f054a038c1238863052e16bc82980110082017409987cf00f20bdc6af4079800a025c052801b20a6002401b856f075e16bc0228103213a0124763802f054a038c12383f31ee6155484283c300ba0044020836b10c60a5c7ad8c9f193201de361805a80bb052417c8a0280b704cc3e780bb05aa251c49d805d040a0c5449640419e1e1b6470980848037001489a8011001200dc00a80050ade33a467784eb19ba1b0c67683e30446149c3c84011801200dc002801123de0152008c005012e0024008801b01420f9200dc3b303e2183c9bc83cf20ce14d4017838d0a5a15bc76d8edd00ee010429c88c7054e0ba417085930bee03ca008c3cf000a00440328015051e002401b85d915ba33bc66e8ae119da13e4111852707c60ffc3f487e71e8a3b243ef85ad1d7e16fc8fa83bd0b36167436086bb19d6050425d8681097a108c13e4011802a00148158c9a8013006c0438005011e00b400d8009079e004403d805b002a05dc6b7405b80f6001400d8009002a01e404f4011800a002405e83b3011e00b40318015013a02e40228103017e004402d8050817f0f8c00283b3008a040c047802d00120f3c833852100c6006c6ed8de71c2a2d1c0088e0d00b637c4057409d8ac20014047802d003600241e780ab013902f6002808f005a006c004805500ca00547118e451ce239b41ad821d03b613e47c2408f8036023c043c08702a902e600d8d6e811f001400483cf051e006c653801b1ac2023c1f1801b0676350203cc56100360014004805500f1023e0048005014a006c1e7808f002a027c1688d6e813f0154736409d99e20b4468a408f80120014815801b0ac2015400a80799ce22784678401b802a006a028c005005a02fa025d0e9053a10744ef40258a6a0ecc820805100f1006e012801b010e0024002802d00ca00bc2c1822d25c613e46a28005005a019420187ef0fce1e8c764823922aa490409c8da8804b001400d8009010e0f8404e90f3004a019429b85b3009608ac0788687014a175c64d808f09aa027a047c087011d009627c8025011f023c1ff409d800a175c87983cf13be21142d3822b21b24eac2ea85890d66))) (q (q (ReplayFast.packedGroup 6 0x56a000c4770001014e0088038804302ec0ad4011819200840088019004e441c02987508043011c03a909f026201d40108067002247643b08827044a16640f880810106503c7f580848107006400880c9023a47643ac82250b32020c0be80ea810701f407c81410209020600c8011005e0ecc0f8825104da01ec0418045281e0fc454b843101d20b8404480410142038430c80808113010406b80190022032408e91d90ebe3ea4112859900f6094427780a1209e05940b580bf0c32022a041c0190022032408e808323b21d7c3fe822504a209b403d804101be02742778105026e056c09a93f520a23e3417e8415019a0d3a041c011019216648ec87591d92031c9cf904f00f901d6010814c80cf0084033909f0299013e015825104da00bc02a83af008a07c404c807501ae05b4027875f01d63ea4271911e80cf008402383cf00320044015804f0ec2209c0ad8221029a419c290910f02610086010808300ce0cdc02340678bb2011c1e8825104da49fc1d780452532106c08191430d92019a041c011005602740088019243e1f54029d011009f056c0b688fe80473ad494e80828043158400885d9004200bc011805300aa0ebc04480450b5e0fc41d3804f01221564041d2490721014e04d8010804700bc008802b0ac201ec00c85d9042605b404187590fa6487c04e8055075e02240228095026a0fc401182dd016e3d54137894a8043212c09d401187de02e4064802107a2005411784d1021a447484f85a700a6004406d84ef01ba031c0a680eb25223b7c04e401181b603e408380291dbe488403e813900210086010813081771b0c08f84ef0052441c3a88fa50ac607ac24340218172032400a80bb09de11dc00c804d01ce036c2cc803502b6047c36180fb00420eb457a890f159a105407690e90f063c2c18a88f680431b0c010814c81f713bc04e80291dae06343a840dd8226048a06cc00100c9032600c801a8177000402040b9808e44d400a40b58d86056a00cc019113e02d40234019807241cc0ac8018816b056400c80b3a0f600b2057c3ed02f5028e026815c814300ac902400792e6001a038c19f0f7d004e1288012809f066c120404b82e62dda024c2551f0d010e0168046803f15841da801e8043149c9aa88471045006600d8015003200b401c8125008d006600a802100320fbc128826d0082010c023909f02621664112847d0ec21d644138ec926b63c1c11d847d0eba1d4c3b087c5104e089401a804101de034c128802b000a056c36185bd225607741968f0901b2013a021c04102b601241108761104e010c87981308087029406f935b01c20ecc0179369048601c2010c043005a0082021c01904a209b400a8043029a012c0f080052255012e06f80470382027490f87d52022012600283c8808702840a6401f82ea435a00cc019003e00860bc804680330124015801f0042011c84f8131044a11f43b087590eba209c3a9815b0fa63b2484f813101de037c069801b04a209b49b080e10a0a0ddc30c8043013a026400c80eb018e05dc178404387de3c1c80c92c31ea210a422186391481009611280b2803f007c016801a803f0084128826d0036029406f8edb005e0ecc1e7801f00860e3c012838c8043012c01080a31a9a227c61040a38042012c02480af004e028c01c40afa8263052051c1d90bd1008602580a3029a012401583ef008e006c01a81e11dbe3bc41c4809d0e9e04dc8988ec901d63c1c0a182330042031a051c14d0092028642581308097012c0168d3d0bb203240558ee7030211c204dc7a70135012e024801b02b602942ec802f00960604050814d079e088404e921f0a7e1f6c3a480fb04560384490867b02fe15c40d589e481430534110809b82620abc04e400b844e020a000c0a3002a0004005408f81b6011a005c03102b2002c056890b22a6084c0ad803906b6023ca238130811f08e41f787cb159202f2000c00100770ecc57a841507ae419c29090f30ac245a401d8038811b0504060403b82b604c41ad823907de166410e848104ba49343cf879d0f42050409c813f027a3d143e18ec90fc21f8c2df809b10be4cbc2f186bb0d6e498401d885910b61ef440687f30502151c3138629085a497406e845308a20b1c0af832880e73b9c04e4061808e44740754001830a0004a23800103f205642ec81750c3a02d2000c001029a00c4a31803107ae05642ec808d008a0ebc94c92710556146416e806107e201ca046c15b07de023411c81db042a3b9c8b981390175023603c80b9155e487a000c0550bb2187400080a1028a023c240815a80030fbc000853f1dce487c09787d50fb6166429387ff1e8a20c40bf85bf0bc219dc33d86b30dbe354c05784ff0e75000603c80010265014e2eb822f04a209b497584d1021a011c88e814d0052036c1f78053212a04e40b080bb011a03020c2d16900170fbc018822925c6011c06380db005204e484a400183b60864005800103e9002e0ed82390432002a0c1c2cd253106060b1805480cf0f3c250806682ff40cc8e6921e81470104024c01b009200540239025014605e644f8038800b00141884177800a113a0bac005058905c6002844082df00147f6411d800a04720b6c00525b105a60028e8c82c300145a6415b800a355a0abc00515c905560028cfa82a70014592414f800a) (ReplayFast.packedGroup 6 0x423c2cd859d1f76106420b90148017001c00182510032003c00a800d00160084128801900060fd404e80c72502045c29d90a280430034020400b804e002482b815b000a002c3ac875d0ebe1f4c3a987fd00821b0c070809d09da0fa48138486801b009c128801900120fd423185011efa00340ad817700161d64426809c801f00242b78046800f001c0078015029a016401c401fa5ae0382003c009000e003c016801f013d003e00780150006384c0ad8005044e00ac0058761104e05345f181010d7640f2007d44d0005001e00480430012000c00383f5289a003c70980210046089405e823d0162018a011c0a5075e008a010c065014a0ebc010402392320944136802f20a642740228f63074a056c36c81b906d601da010c3f5123209441368065005e414c84e80451ec60e94709815b0db206e41b581010d76016a007c04702960fd42378f7f04a209b401783af1ec609141b586f7030d001e1fa814f00a2055c016802f014a0ebc829909d008a3d8c02a8941236a0e942d78e13048a056c36c836b022a017403b40038262000c00a800f000d000e0018012801f0054001800907e600b40078119075a152c18e8919280641942908021019e03c407c821f1eee1d84413908f01fa03ca010c31d20ca14842a5940307e60eb448c85ab0fa200cc21085510232002401683ed0046087c0108f7704121d6411987df00e2181430686df22fa3d6435a402180ca116426b802121ed008e02f812d08b2135c23e8021815e1d62007c003002a003c00480cf004201646c44021805a307a007c0030072000c007806d001200b405480a3008d003e0018015001e002401683f30072008402c8121020d00860908064801b172c006400381d6000c00a800f89ae11640e4815a8007010400a800904a209b400180a70ade011c003c0eb013a49e403f87d48007000c003814c8007000c0238009014a003c075802101c2138404e8b5f018d00860178921001202942348127029a03ac070809d028e19ec213843911b1000e02380090a0a18441bb934104a209b401780a5001e092404e80eb02b63d8c75880210faa031c0bb90110eee3d04001800a80430294282861106ee4d04128826d024e01a40cb80c50292039401f400d879e470c00685a906c5006e35c8fce8027010c00440118a4e41dc7699316801f0fcc02283af213a0e94042829f03dd003623483cc8013006c01280370002038c0098251026200440109469008213bc00480e7015a023c43d850f011e13bc0738251015a21ec43e8731016a21fa004c13107a6008c04e83e9007a00240a69105018e4e7c3bc8767001e000c006400987ea0f4c0a980df00110086098801301d60084020839f02b5008607580110062004c128802901ce02b40479153004100a601190bd01390046098801304a202ac00a821f00225134020811d2006491c07087590dde3b243e98029013a0c2c7fd804680530fd410f83e9007a043c0828ecd018e04dc119846f0b5a134c1ce86048023004c0988015043e09440558029013a0c2c008402981d605040b68104804302040a88874802700e40128021002651a4010801322d200ec014815a807704a406a402982de0182010c0210071008e1e991ef2801008601091350027004c00a402180420444010801302aa04ec06d803507a600040b484ef0eaa030c0ad811f0c06150a010c025008e010406d802309de00841da80e711f6143c30888fc8043008c01d80130042021c307802907ea084476b40238076004c00c804700820054011852509de036c01a80c7027205940a688470f0900ee00985090076013c07c80f1009613bc06d83f3076a039c47d404f808e00d494687690ea6013c7788106809f008c88e404b81ee03e407884ef01b603fc3aa80c080770064075803b00ca1f6404b403ba23a4a343b487d724f201f4011c11f02b5006613681ca802704c401c801304da008c00c804b00aa0102011c02302b5006600c803b0097009401585ad02b605b400587591d92027401e911501d647d4020403b8002072c02780d080330ecc01591b90ebe1ff400c815a804b0004071402389de064a00cc11b09de51c411b9050802704c4008c047011e0092003c47d202611ea000c0c9004600c403d80110032001c02980010211001e009802300a600ec025800700e5012e00980530076008c1e990670a42001c098809d0b32240c10c82928077008c03d80750276019c06c4013804601ec009803b00960006879800100e500ee011807b00ea004402f80cf000242f403c400180020cda009c01100321764029803b0c3a004c38184fb0d4500ee029804b0bb208e401183d3002200641d9906700762bd43308509083e1024041809d01d61f6402040838766071c9ac88f90aea022c00984fb141d012e01180750022006405680e7011e03c44e384e3028221ec0258874804701d400880190bb202ac02980230106011c0b18072810743cc023402380a6004400c80ab00ea176402380830112008c039408ba726093c15b92f08047060c1e7802281131874009870309f6143446f408380320044055807500a6011c01783b3002a022c04182390111022e11c81cd0113056c0b3835b14d60272039c0730299008e01783af07e23dcc0119052810701141f89157152d020609c808c80eb00440bc40678126)) (q (ReplayFast.packedGroup 3 0x51c21c8f79000a0134005803903b200346fa80cb013a05c493c8f3b068d00360fc83b5136a109c04e400b800641cc00440078d761b0c0804005808e000c0598008800704c4001800700160054a268013000a00340208039013a3ddc3af80c70ffa16b45b2801e801b002482b804101c213b40c9815a800b0054001800700160024a2680130aa20014006804100723ddc3af87fd003e031a006c5ad00ad00163e88017003a0eb40a5846f20ae042c0ad82550092001417687610ebe209c3e287fd001a1b0c035400d825a075c080400188ba0fa41c18035000208640ec9077244e1d443a782351f4a3d148ba87d30036) (q (ReplayFast.packedGroup 2 0x3bc2b0800116ca0382004c003001241cc01c4007801a002c0028035009a00e40ad801100de141c7ac86d9000e29ec0ec89cd0b162962008c041001f00440a6400d81d60034002800b001e046403780c701c2117c0a1809d09c24262007c3ed009a05d4063814305a5003607580030b5a4aac004812b08d2) (ReplayFast.packedGroup 1 0x4a00dc0988003000e0014292800902b600d42d691f50082031c007800102a603d404e400181a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30419 : (runProg 6 (evenMask 217) (s30419,get4 s30419 0) p30419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h18 h36 h38 h44 h56 h71 h74 h85 h94 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1070 85),Z5492,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6722,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2856,Z7475,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4752 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5851,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),Z6873,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3074,(R Z7809 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z663,(R Z5019 u36 36),Z663,Z663⟩,⟨Z1501,Z6094,Z1501,Z1501⟩,⟨Z2465,Z7022,Z2465,Z2465⟩,Z3263⟩,⟨⟨Z817,Z5316,Z817,Z817⟩,⟨(R Z1658 u94 94),Z6458,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2684,(R (R Z7279 u10 10) u74 74),Z2684,Z2684⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1112 18),(R Z5634 u56 56),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨Z2170,(R (R Z6760 u10 10) u74 74),Z2170,Z2170⟩,⟨(R Z2910 u104 104),Z7657,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z391,(R Z4793 u8 8),Z391,Z391⟩,⟨(R u27 Z1368 27),(R Z5987 u94 94),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2378,(R (R Z6912 u10 10) u74 74),Z2378,Z2378⟩,⟨(R u121 Z3136 121),Z7843,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z691,Z5086,Z691,Z691⟩,⟨Z1517,(R (R Z6199 u10 10) u74 74),Z1517,Z1517⟩,⟨Z2541,(R (R Z7176 u10 10) u74 74),Z2541,Z2541⟩,Z3293⟩,⟨⟨(R u18 Z887 18),Z5357,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨Z1811,(R Z6509 u94 94),Z1811,Z1811⟩,⟨(R u101 Z2729 101),Z7338,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1175 85),(R Z5734 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2229 44),Z6787,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2941 121),(R Z7699 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4847 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,(R (R Z6034 u10 10) u74 74),Z1394,Z1394⟩,⟨Z2411,Z6940,Z2411,Z2411⟩,Z3176⟩,⟨⟨(R u7 Z733 7),Z5136,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u27 Z1572 27),(R (R Z6228 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2604,(R (R Z7200 u10 10) u74 74),Z2604,Z2604⟩,Z3315⟩,⟨⟨(R u91 Z964 91),Z5387,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),Z6586,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2784,(R Z7374 u104 104),Z2784,Z2784⟩,Z3596⟩⟩,⟨⟨⟨Z180,Z3891,Z180,Z180⟩,⟨Z1230,Z5789,Z1230,Z1230⟩,⟨Z2299,(R Z6848 u104 104),Z2299,Z2299⟩,⟨(R u121 Z2980 121),Z7785,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4886 u8 8),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1426 91),Z6067,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2441 44),(R Z6988 u94 94),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3219⟩,⟨⟨Z784,(R Z5204 u56 56),Z784,Z784⟩,⟨Z1626,(R Z6308 u94 94),Z1626,Z1626⟩,⟨Z2647,(R (R (R Z7246 u10 10) u74 74) u94 94),Z2647,Z2647⟩,Z3378⟩,⟨⟨(R u18 Z1005 18),Z5432,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u37 Z1961 37),Z6660,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2827 u56 56),(R Z7439 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5505 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2093 121),Z6727,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2887,Z7479,Z2887,Z2887⟩⟩,⟨⟨Z290,(R Z4769 u8 8),Z290,Z290⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5858 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,Z6878,Z2358,Z2358⟩,⟨Z3100,(R Z7813 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R Z669 u69 69),Z5029,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1505,Z6098,Z1505,Z1505⟩,⟨(R (R Z2483 u104 104) u108 108),Z7026,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3268⟩,⟨⟨Z821,(R Z5323 u56 56),Z821,Z821⟩,⟨(R u98 Z1758 98),(R Z6462 u104 104),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2690,(R (R Z7283 u10 10) u74 74),Z2690,Z2690⟩,Z3475⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3817,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u85 Z1124 85),(R Z5649 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 Z2179 44),Z6767,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2927 57),(R Z7663 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4800 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1380 91),Z6006,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R Z6916 u10 10) u74 74),Z2382,Z2382⟩,⟨(R u121 Z3143 121),Z7848,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z706,Z5091,Z706,Z706⟩,⟨Z1521,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1521,Z1521⟩,⟨(R u18 Z2559 18),(R (R Z7182 u10 10) u74 74),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3297⟩,⟨⟨(R u18 Z896 18),Z5362,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1815 u97 97),(R Z6520 u94 94),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u101 Z2738 101),(R Z7344 u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,(R Z5747 u56 56),Z1183,Z1183⟩,⟨(R u44 Z2236 44),Z6791,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2945 121),(R Z7720 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4860 u8 8) u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),Z6041,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2429,Z6944,Z2429,Z2429⟩,Z3192⟩,⟨⟨Z753,(R Z5150 u36 36),Z753,Z753⟩,⟨(R u91 Z1590 91),Z6260,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2619,(R (R Z7232 u10 10) u74 74),Z2619,Z2619⟩,Z3326⟩,⟨⟨(R u91 Z977 91),(R Z5399 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),Z6598,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,Z7392,Z2797,Z2797⟩,Z3614⟩⟩,⟨⟨⟨Z185,(R Z4299 u56 56),Z185,Z185⟩,⟨Z1239,(R Z5819 u56 56),Z1239,Z1239⟩,⟨(R u101 Z2311 101),Z6854,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7790,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4898 u8 8) u56 56),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),Z6077,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2445,Z7003,Z2445,Z2445⟩,Z3236⟩,⟨⟨(R Z802 u8 8),Z5214,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1631,Z6325,Z1631,Z1631⟩,⟨Z2662,(R (R Z7260 u10 10) u74 74),Z2662,Z2662⟩,Z3385⟩,⟨⟨Z1022,Z5443,Z1022,Z1022⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6675,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2834,(R Z7453 u104 104),Z2834,Z2834⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3792,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5587,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2106 121),(R (R Z6748 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2894,Z7483,Z2894,Z2894⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4780 u8 8) u56 56),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u18 Z1322 18),(R Z5871 u56 56),(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2365,Z6883,Z2365,Z2365⟩,⟨Z3105,Z7833,Z3105,Z3105⟩⟩,⟨⟨Z674,(R Z5052 u56 56),Z674,Z674⟩,⟨Z1509,(R (R Z6185 u10 10) u74 74),Z1509,Z1509⟩,⟨Z2488,Z7030,Z2488,Z2488⟩,Z3276⟩,⟨⟨Z826,Z5345,Z826,Z826⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6477,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2697,(R (R Z7288 u10 10) u74 74),Z2697,Z2697⟩,Z3496⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3824,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1147 u82 82) u94 94),(R (R Z5668 u36 36) u56 56),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨Z2214,Z6773,Z2214,Z2214⟩,⟨(R u121 Z2932 121),Z7675,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4826 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1384 91),Z6016,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,Z6927,Z2392,Z2392⟩,Z3155⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z5111 u56 56),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u27 Z1554 27),(R (R Z6214 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2578,(R (R Z7190 u10 10) u74 74),Z2578,Z2578⟩,Z3304⟩,⟨⟨(R u18 Z904 18),Z5371,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1854,(R Z6528 u94 94),Z1854,Z1854⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7362 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3876,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1201,(R (R Z5764 u36 36) u56 56),Z1201,Z1201⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6824,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2953 57),(R Z7771 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4865 u8 8) u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),Z6054,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2433,Z6976,Z2433,Z2433⟩,Z3201⟩,⟨⟨(R Z772 u71 71),Z5175,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1597 91),Z6272,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,(R (R Z7236 u10 10) u74 74),Z2626,Z2626⟩,Z3352⟩,⟨⟨Z989,(R Z5408 u56 56),Z989,Z989⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z6610 u104 104),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2802,(R Z7426 u104 104),Z2802,Z2802⟩,Z3620⟩⟩,⟨⟨⟨Z189,Z4363,Z189,Z189⟩,⟨Z1244,(R Z5832 u56 56),Z1244,Z1244⟩,⟨(R u101 Z2320 101),(R Z6859 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7794,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z619,Z4922,Z619,Z619⟩,⟨Z1457,Z6082,Z1457,Z1457⟩,⟨Z2449,Z7007,Z2449,Z2449⟩,Z3246⟩,⟨⟨Z806,Z5221,Z806,Z806⟩,⟨Z1649,Z6335,Z1649,Z1649⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z7264 u10 10) u74 74),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3405⟩,⟨⟨Z1034,Z5462,Z1034,Z1034⟩,⟨(R u101 Z1995 101),Z6702,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2841,Z7458,Z2841,Z2841⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1108 18),Z5601,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u44 Z2129 44),(R (R Z6755 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2903,(R Z7652 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4787 u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R (R Z1356 u74 74) u94 94),Z5966,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2371,(R (R (R Z6906 u10 10) u74 74) u94 94),Z2371,Z2371⟩,⟨(R u57 Z3112 57),Z7837,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z681,Z5077,Z681,Z681⟩,⟨Z1513,(R (R (R Z6190 u10 10) u74 74) u94 94),Z1513,Z1513⟩,⟨(R u121 Z2523 121),Z7034,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3289 u56 56)⟩,⟨⟨Z830,Z5350,Z830,Z830⟩,⟨(R Z1787 u36 36),Z6485,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2703 37),(R Z7296 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3542⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1158 7),(R Z5709 u36 36),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R Z2221 u108 108),Z6777,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2936 121),Z7680,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4834 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),Z6022,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,Z6931,Z2403,Z2403⟩,Z3172⟩,⟨⟨(R u7 Z726 7),(R Z5123 u56 56),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u27 Z1565 27),(R (R Z6224 u10 10) u74 74),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2589 u82 82),(R (R Z7196 u10 10) u74 74),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3310⟩,⟨⟨(R u18 Z909 18),(R (R Z5378 u36 36) u56 56),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u37 Z1880 37),Z6579,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7367,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3587⟩⟩,⟨⟨⟨Z172,Z3882,Z172,Z172⟩,⟨(R Z1222 u8 8),(R Z5772 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2278 37),(R Z6830 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),(R Z7775 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4880 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1422 91),(R Z6058 u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2437,Z6980,Z2437,Z2437⟩,(R Z3208 u94 94)⟩,⟨⟨Z777,(R Z5189 u56 56),Z777,Z777⟩,⟨Z1618,Z6284,Z1618,Z1618⟩,⟨Z2642,(R (R (R Z7242 u10 10) u74 74) u94 94),Z2642,Z2642⟩,Z3372⟩,⟨⟨(R u18 Z1001 18),Z5415,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1941 101),(R Z6624 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2806,Z7431,Z2806,Z2806⟩,Z3647⟩⟩,⟨⟨⟨Z193,(R (R Z4741 u8 8) u36 36),Z193,Z193⟩,⟨Z1249,(R Z5847 u56 56),Z1249,Z1249⟩,⟨Z2333,Z6869,Z2333,Z2333⟩,⟨(R u44 Z3066 44),(R Z7804 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z640 u5 5),(R Z5013 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u85 Z1487 85),Z6086,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2453 44),(R Z7012 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3258⟩,⟨⟨Z812,(R Z5294 u56 56),Z812,Z812⟩,⟨(R Z1653 u94 94),Z6343,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2677,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2677,Z2677⟩,Z3446⟩,⟨⟨(R Z1038 u82 82),Z5481,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6715,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2852,(R Z7463 u104 104),Z2852,Z2852⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1072 85),Z5493,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6723 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2857,Z7476,Z2857,Z2857⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z4755 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5852,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),Z6874,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3089,(R Z7810 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R Z665 u69 69),Z5021,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1502,Z6095,Z1502,Z1502⟩,⟨Z2471,Z7023,Z2471,Z2471⟩,Z3264⟩,⟨⟨Z818,(R Z5317 u36 36),Z818,Z818⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6459,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2685,(R (R Z7280 u10 10) u74 74),Z2685,Z2685⟩,Z3470⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3813,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u18 Z1113 18),Z5636,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u44 Z2171 44),(R (R Z6761 u10 10) u74 74),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R Z2911 u104 104),Z7658,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z393,(R (R Z4795 u8 8) u56 56),Z393,Z393⟩,⟨(R u27 Z1377 27),(R Z5998 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,(R (R Z6913 u10 10) u74 74),Z2379,Z2379⟩,⟨(R u121 Z3137 121),Z7844,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z694 u10 10),Z5088,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1518,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1518,Z1518⟩,⟨(R u18 Z2545 18),(R (R (R Z7177 u10 10) u74 74) u94 94),(R u18 Z2545 18),(R u18 Z2545 18)⟩,Z3294⟩,⟨⟨(R u18 Z888 18),(R Z5359 u56 56),(R u18 Z888 18),(R u18 Z888 18)⟩,⟨(R Z1812 u97 97),(R Z6510 u94 94),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u101 Z2732 101),Z7339,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1176 85),Z5735,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2230 44),Z6788,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2942 121),(R Z7701 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4849 u8 8) u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),(R (R Z6035 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,Z6941,Z2415,Z2415⟩,Z3178⟩,⟨⟨(R u7 Z739 7),(R Z5138 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1580 91),(R Z6250 u94 94),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,(R (R (R Z7227 u10 10) u74 74) u94 94),Z2606,Z2606⟩,Z3316⟩,⟨⟨(R u91 Z967 91),Z5390,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),Z6588,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2790,(R Z7376 u104 104),Z2790,Z2790⟩,Z3599⟩⟩,⟨⟨⟨Z181,Z4183,Z181,Z181⟩,⟨Z1233,Z5793,Z1233,Z1233⟩,⟨(R u101 Z2304 101),Z6850,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2981 121),Z7787,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z596,(R Z4887 u8 8),Z596,Z596⟩,⟨(R u91 Z1427 91),Z6068,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2442 44),(R Z6989 u94 94),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3221⟩,⟨⟨Z789,Z5206,Z789,Z789⟩,⟨Z1627,Z6313,Z1627,Z1627⟩,⟨Z2649,(R (R (R Z7247 u10 10) u74 74) u94 94),Z2649,Z2649⟩,Z3380⟩,⟨⟨Z1008,Z5436,Z1008,Z1008⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6670,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R Z2829 u56 56),(R Z7440 u94 94),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5544 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2096 121),Z6728,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2889,Z7480,Z2889,Z2889⟩⟩,⟨⟨Z293,(R Z4771 u8 8),Z293,Z293⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5863 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2359,Z6879,Z2359,Z2359⟩,⟨(R Z3101 u108 108),(R Z7814 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z670 u69 69),Z5033,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1506,(R (R Z6170 u10 10) u74 74),Z1506,Z1506⟩,⟨(R Z2485 u104 104),Z7027,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3270⟩,⟨⟨Z822,(R Z5336 u56 56),Z822,Z822⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z6463 u104 104),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2692,(R (R Z7284 u10 10) u74 74),Z2692,Z2692⟩,Z3489⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3818,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u85 Z1125 85),Z5656,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2181,(R Z6768 u94 94),Z2181,Z2181⟩,⟨(R u57 Z2929 57),(R Z7664 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R (R Z4809 u8 8) u56 56),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1381 91),Z6008,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2386,(R Z6921 u94 94),Z2386,Z2386⟩,⟨(R u121 Z3144 121),Z7849,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z712,Z5099,Z712,Z712⟩,⟨Z1524,(R (R Z6209 u10 10) u74 74),Z1524,Z1524⟩,⟨Z2568,(R (R Z7183 u10 10) u74 74),Z2568,Z2568⟩,Z3299⟩,⟨⟨(R u18 Z898 18),Z5366,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1817 u97 97),(R Z6522 u94 94),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u101 Z2740 101),(R Z7349 u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3566⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3873,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u85 Z1187 85),(R Z5748 u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2239 44),Z6820,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2947 57),(R Z7721 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4861 u8 8) u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),Z6042,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2430,Z6945,Z2430,Z2430⟩,Z3195⟩,⟨⟨Z754,(R (R Z5153 u36 36) u56 56),Z754,Z754⟩,⟨(R u91 Z1591 91),(R Z6262 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2620,(R (R Z7233 u10 10) u74 74),Z2620,Z2620⟩,Z3339⟩,⟨⟨(R u91 Z980 91),Z5400,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),(R Z6605 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2799,Z7393,Z2799,Z2799⟩,Z3615⟩⟩,⟨⟨⟨Z186,Z4303,Z186,Z186⟩,⟨Z1241,Z5820,Z1241,Z1241⟩,⟨(R u101 Z2313 101),Z6855,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7791,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4899 u8 8) u56 56),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1446,Z6079,Z1446,Z1446⟩,⟨(R u44 Z2446 44),Z7004,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3237⟩,⟨⟨(R Z803 u8 8),Z5215,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,Z6327,Z1640,Z1640⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7261 u10 10) u74 74),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3386⟩,⟨⟨Z1025,Z5452,Z1025,Z1025⟩,⟨(R u37 Z1972 37),Z6693,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2837,Z7455,Z2837,Z2837⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3794,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1095,Z5591,Z1095,Z1095⟩,⟨(R Z2112 u97 97),(R (R Z6749 u10 10) u74 74),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2896,Z7484,Z2896,Z2896⟩⟩,⟨⟨(R Z297 u69 69),(R Z4784 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u18 Z1325 18),Z5954,(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨Z2367,(R (R Z6901 u10 10) u74 74),Z2367,Z2367⟩,⟨(R u57 Z3106 57),Z7834,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z675,(R Z5053 u56 56),Z675,Z675⟩,⟨Z1510,(R (R Z6186 u10 10) u74 74),Z1510,Z1510⟩,⟨(R u57 Z2490 57),Z7031,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3277⟩,⟨⟨Z827,Z5346,Z827,Z827⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6478,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2698,(R (R Z7290 u10 10) u74 74),Z2698,Z2698⟩,Z3508⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z1148,(R Z5689 u56 56),Z1148,Z1148⟩,⟨(R Z2217 u108 108),Z6774,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2933 121),Z7676,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4827 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1385 91),Z6017,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2395,Z6928,Z2395,Z2395⟩,Z3158⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z5115,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u27 Z1558 27),(R (R Z6216 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2579 98),(R (R (R Z7191 u10 10) u74 74) u94 94),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3305⟩,⟨⟨(R u18 Z905 18),Z5372,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u98 Z1860 98),(R Z6570 u104 104),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2753,Z7364,Z2753,Z2753⟩,Z3577⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3879,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1202,(R Z5765 u36 36),Z1202,Z1202⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6825,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2973 121),(R Z7772 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4866 u8 8) u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),Z6055,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2434,Z6977,Z2434,Z2434⟩,Z3205⟩,⟨⟨(R Z774 u71 71),Z5176,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1598 91),Z6274,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,(R (R Z7237 u10 10) u74 74),Z2630,Z2630⟩,Z3353⟩,⟨⟨(R u18 Z990 18),(R Z5412 u56 56),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z6614 u104 104),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2803,Z7428,Z2803,Z2803⟩,Z3642⟩⟩,⟨⟨⟨Z190,(R Z4659 u56 56),Z190,Z190⟩,⟨Z1246,(R Z5833 u56 56),Z1246,Z1246⟩,⟨(R u101 Z2322 101),(R Z6860 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7795,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z621,(R Z4948 u56 56),Z621,Z621⟩,⟨(R Z1469 u21 21),Z6083,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2450,Z7008,Z2450,Z2450⟩,Z3247⟩,⟨⟨Z807,(R Z5243 u56 56),Z807,Z807⟩,⟨Z1650,Z6337,Z1650,Z1650⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R (R Z7266 u10 10) u74 74) u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3432⟩,⟨⟨Z1035,(R Z5466 u36 36),Z1035,Z1035⟩,⟨(R u101 Z1996 101),Z6704,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2847,Z7459,Z2847,Z2847⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,(R Z5604 u56 56),Z1109,Z1109⟩,⟨(R u98 Z2148 98),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R Z2906 u104 104),Z7654,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4788 u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5982,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2374,(R (R Z6908 u10 10) u74 74),Z2374,Z2374⟩,⟨(R u57 Z3117 57),Z7838,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z685,Z5082,Z685,Z685⟩,⟨Z1514,(R (R (R Z6192 u10 10) u74 74) u94 94),Z1514,Z1514⟩,⟨(R u121 Z2525 121),Z7035,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5351,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1788 u36 36),Z6487,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2706 37),Z7304,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3543⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1167 7),(R Z5710 u36 36),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u44 Z2224 44),Z6781,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2937 121),Z7682,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4836 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1390 91),Z6024,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,Z6934,Z2404,Z2404⟩,Z3173⟩,⟨⟨Z728,Z5125,Z728,Z728⟩,⟨(R u27 Z1566 27),(R (R Z6225 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R (R Z7197 u10 10) u74 74),Z2594,Z2594⟩,Z3311⟩,⟨⟨(R u27 Z941 27),Z5382,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1883 37),Z6580,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7371 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3589⟩⟩,⟨⟨⟨Z174,Z3883,Z174,Z174⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z5779 u36 36) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2284 37),(R Z6833 u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2977 121),Z7782,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4881 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1423 91),(R Z6060 u94 94),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2438,Z6981,Z2438,Z2438⟩,(R Z3209 u94 94)⟩,⟨⟨Z778,Z5190,Z778,Z778⟩,⟨Z1620,Z6286,Z1620,Z1620⟩,⟨Z2644,(R (R (R Z7243 u10 10) u74 74) u94 94),Z2644,Z2644⟩,Z3373⟩,⟨⟨(R u18 Z1002 18),Z5416,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨Z1958,(R Z6626 u104 104),Z1958,Z1958⟩,⟨Z2817,Z7432,Z2817,Z2817⟩,Z3649⟩⟩,⟨⟨⟨Z247,(R Z4744 u8 8),Z247,Z247⟩,⟨Z1251,(R Z5848 u56 56),Z1251,Z1251⟩,⟨Z2339,Z6870,Z2339,Z2339⟩,⟨(R u44 Z3069 44),(R Z7805 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z642 u5 5),(R Z5014 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u85 Z1488 85),Z6087,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u44 Z2454 44),(R Z7013 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3259⟩,⟨⟨Z814,Z5313,Z814,Z814⟩,⟨(R Z1654 u94 94),(R Z6450 u94 94),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2680,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2680,Z2680⟩,Z3451⟩,⟨⟨Z1040,(R Z5484 u56 56),Z1040,Z1040⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6716,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2853,(R Z7466 u104 104),Z2853,Z2853⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1073 85),(R Z5503 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u57 Z2076 57),Z6725,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2858,Z7477,Z2858,Z2858⟩⟩,⟨⟨Z285,(R Z4756 u8 8),Z285,Z285⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5853 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),Z6876,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3096,(R Z7811 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R Z666 u69 69),Z5022,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1503,Z6096,Z1503,Z1503⟩,⟨Z2477,Z7024,Z2477,Z2477⟩,Z3265⟩,⟨⟨Z819,Z5320,Z819,Z819⟩,⟨(R u98 Z1752 98),Z6460,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2686,(R (R Z7281 u10 10) u74 74),Z2686,Z2686⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3814,Z35,Z35⟩,⟨(R u18 Z1114 18),(R Z5647 u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u44 Z2172 44),(R (R Z6762 u10 10) u74 74),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2925 57),(R Z7661 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z396,(R Z4796 u8 8),Z396,Z396⟩,⟨(R u91 Z1378 91),(R Z6000 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,(R (R Z6914 u10 10) u74 74),Z2380,Z2380⟩,⟨(R u121 Z3138 121),Z7845,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z699,Z5089,Z699,Z699⟩,⟨Z1519,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1519,Z1519⟩,⟨(R u18 Z2548 18),(R (R Z7179 u10 10) u74 74),(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3295⟩,⟨⟨(R u18 Z890 18),Z5360,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R Z1813 u97 97),(R Z6511 u94 94),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u101 Z2734 101),Z7340,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1178 85),Z5736,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2233 44),Z6789,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2943 121),(R Z7703 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4855 u8 8) u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z6038,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2416,Z6942,Z2416,Z2416⟩,Z3181⟩,⟨⟨Z747,(R Z5144 u56 56),Z747,Z747⟩,⟨(R u91 Z1584 91),(R Z6252 u94 94),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,(R (R Z7229 u10 10) u74 74),Z2616,Z2616⟩,Z3317⟩,⟨⟨(R u91 Z971 91),(R Z5393 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),Z6592,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2792,Z7384,Z2792,Z2792⟩,Z3603⟩⟩,⟨⟨⟨Z182,Z4267,Z182,Z182⟩,⟨Z1235,Z5799,Z1235,Z1235⟩,⟨(R u101 Z2307 101),Z6851,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2982 121),Z7788,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z608,(R (R Z4890 u8 8) u56 56),Z608,Z608⟩,⟨(R u91 Z1428 91),(R Z6070 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2443,(R Z6990 u94 94),Z2443,Z2443⟩,Z3233⟩,⟨⟨(R Z799 u8 8),Z5211,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1628,Z6316,Z1628,Z1628⟩,⟨Z2651,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2651,Z2651⟩,Z3382⟩,⟨⟨Z1014,Z5440,Z1014,Z1014⟩,⟨(R u37 Z1969 37),Z6672,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2830 u56 56),(R Z7441 u94 94),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5547 u36 36) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2100 121),Z6729,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2890,Z7481,Z2890,Z2890⟩⟩,⟨⟨(R Z294 u69 69),(R Z4772 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5869 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,Z6880,Z2361,Z2361⟩,⟨(R Z3102 u108 108),(R Z7815 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z671,(R Z5038 u56 56),Z671,Z671⟩,⟨Z1507,(R (R Z6172 u10 10) u74 74),Z1507,Z1507⟩,⟨(R (R Z2486 u104 104) u108 108),Z7028,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3271⟩,⟨⟨Z823,Z5340,Z823,Z823⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z6464 u104 104),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2693,(R (R Z7285 u10 10) u74 74),Z2693,Z2693⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1131 85),(R Z5659 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2196,Z6770,Z2196,Z2196⟩,⟨(R u121 Z2930 121),Z7673,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4811 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1382 91),Z6009,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z6924 u104 104),Z2388,Z2388⟩,⟨(R u121 Z3149 121),Z7851,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z5100,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1526,(R (R Z6210 u10 10) u74 74),Z1526,Z1526⟩,⟨(R u98 Z2570 98),(R (R Z7185 u10 10) u74 74),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3301⟩,⟨⟨(R u18 Z899 18),(R Z5369 u56 56),(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R u98 Z1847 98),(R Z6526 u94 94),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7350 u94 94),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u85 Z1189 85),(R Z5749 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 Z2242 44),(R Z6821 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2950 57),(R Z7728 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4863 u8 8) u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),Z6043,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2431,Z6973,Z2431,Z2431⟩,Z3196⟩,⟨⟨Z760,(R Z5155 u36 36),Z760,Z760⟩,⟨(R u91 Z1592 91),(R Z6264 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,(R (R Z7234 u10 10) u74 74),Z2621,Z2621⟩,Z3341⟩,⟨⟨(R u91 Z982 91),Z5401,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z6606 u104 104),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2800,Z7395,Z2800,Z2800⟩,Z3616⟩⟩,⟨⟨⟨Z187,Z4307,Z187,Z187⟩,⟨Z1242,(R Z5824 u56 56),Z1242,Z1242⟩,⟨(R u101 Z2316 101),(R Z6857 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7792,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4900 u8 8) u56 56),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1447,Z6080,Z1447,Z1447⟩,⟨(R u44 Z2447 44),Z7005,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3240⟩,⟨⟨Z804,(R Z5218 u56 56),Z804,Z804⟩,⟨Z1641,Z6328,Z1641,Z1641⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7262 u10 10) u74 74),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3388⟩,⟨⟨Z1032,Z5457,Z1032,Z1032⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6694,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2839,Z7456,Z2839,Z2839⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3795,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u18 Z1106 18),(R Z5594 u56 56),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨Z2117,(R (R Z6752 u10 10) u74 74),Z2117,Z2117⟩,⟨Z2898,Z7486,Z2898,Z2898⟩⟩,⟨⟨(R Z298 u69 69),(R Z4785 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1330 u10 10),Z5956,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2368,(R (R Z6902 u10 10) u74 74),Z2368,Z2368⟩,⟨(R u57 Z3110 57),Z7835,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z679,Z5075,Z679,Z679⟩,⟨Z1511,(R (R Z6188 u10 10) u74 74),Z1511,Z1511⟩,⟨(R u57 Z2499 57),Z7032,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3283⟩,⟨⟨Z828,(R Z5348 u56 56),Z828,Z828⟩,⟨Z1765,Z6479,Z1765,Z1765⟩,⟨Z2699,(R (R Z7291 u10 10) u74 74),Z2699,Z2699⟩,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1154 7),Z5691,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R Z2219 u108 108),Z6775,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),Z7678,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4828 u8 8) u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1387 91),Z6019,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,Z6929,Z2398,Z2398⟩,Z3166⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z5116,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u27 Z1559 27),(R (R Z6218 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2581 98),(R (R Z7193 u10 10) u74 74),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3307⟩,⟨⟨(R u18 Z906 18),(R Z5374 u36 36),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6577,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2771,Z7365,Z2771,Z2771⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3880,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1206,(R (R Z5770 u36 36) u56 56),Z1206,Z1206⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6826,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2974 121),(R Z7773 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z560,(R (R Z4872 u8 8) u56 56),Z560,Z560⟩,⟨Z1420,Z6056,Z1420,Z1420⟩,⟨Z2435,Z6978,Z2435,Z2435⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z775 u71 71),Z5177,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1603,Z6280,Z1603,Z1603⟩,⟨Z2632,(R (R (R Z7239 u10 10) u74 74) u94 94),Z2632,Z2632⟩,Z3355⟩,⟨⟨(R u18 Z992 18),(R Z5413 u56 56),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u101 Z1939 101),(R Z6616 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2804,Z7429,Z2804,Z2804⟩,Z3644⟩⟩,⟨⟨⟨Z191,(R Z4734 u8 8),Z191,Z191⟩,⟨Z1247,(R Z5839 u56 56),Z1247,Z1247⟩,⟨Z2325,(R Z6861 u104 104),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7796,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z628,(R Z4962 u56 56),Z628,Z628⟩,⟨Z1470,Z6084,Z1470,Z1470⟩,⟨Z2451,(R Z7010 u104 104),Z2451,Z2451⟩,Z3251⟩,⟨⟨Z808,(R Z5264 u56 56),Z808,Z808⟩,⟨Z1651,Z6341,Z1651,Z1651⟩,⟨Z2674,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2674,Z2674⟩,Z3441⟩,⟨⟨(R Z1036 u82 82),(R (R Z5469 u36 36) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1998 101),Z6710,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,Z7460,Z2850,Z2850⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,Z5606,Z1110,Z1110⟩,⟨(R u98 Z2160 98),(R (R Z6758 u10 10) u74 74),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R Z2908 u104 104),Z7655,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R Z4789 u8 8) u36 36),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R Z5985 u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨Z2376,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2376,Z2376⟩,⟨(R u57 Z3118 57),Z7839,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z686,(R Z5084 u56 56),Z686,Z686⟩,⟨Z1515,(R (R Z6197 u10 10) u74 74),Z1515,Z1515⟩,⟨(R u121 Z2529 121),Z7036,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3291⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5352,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1791,(R Z6497 u94 94),Z1791,Z1791⟩,⟨(R u37 Z2708 37),Z7334,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1168 7),(R (R Z5713 u36 36) u56 56),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u44 Z2226 44),(R Z6782 u94 94),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2939 121),Z7683,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4838 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z6026,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,(R Z6935 u94 94),Z2406,Z2406⟩,Z3174⟩,⟨⟨(R u7 Z729 7),Z5127,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u27 Z1570 27),(R (R Z6226 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2597,(R (R Z7198 u10 10) u74 74),Z2597,Z2597⟩,Z3313⟩,⟨⟨(R u27 Z945 27),Z5383,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z6582,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2778 u38 38),(R Z7372 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3591⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5783 u36 36) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z2285 37),(R Z6835 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),Z7783,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4883 u8 8),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1424 91),Z6065,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2439,(R Z6983 u94 94),Z2439,Z2439⟩,(R Z3210 u94 94)⟩,⟨⟨Z780,Z5191,Z780,Z780⟩,⟨Z1621,Z6304,Z1621,Z1621⟩,⟨Z2645,(R (R (R Z7244 u10 10) u74 74) u94 94),Z2645,Z2645⟩,Z3375⟩,⟨⟨(R u18 Z1003 18),Z5417,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u37 Z1959 37),Z6653,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2819,(R Z7435 u94 94),Z2819,Z2819⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4747 u8 8) u56 56),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1252,(R Z5849 u56 56),Z1252,Z1252⟩,⟨Z2345,Z6871,Z2345,Z2345⟩,⟨(R u44 Z3071 44),(R Z7806 u104 104),(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨Z647,(R (R Z5017 u36 36) u56 56),Z647,Z647⟩,⟨(R u85 Z1493 85),Z6088,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2455,(R Z7014 u104 104),Z2455,Z2455⟩,Z3260⟩,⟨⟨Z815,Z5314,Z815,Z815⟩,⟨(R Z1655 u94 94),(R Z6452 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2681,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2681,Z2681⟩,Z3463⟩,⟨⟨(R Z1041 u82 82),Z5487,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6719,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2854,(R Z7467 u104 104),Z2854,Z2854⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1077 85),(R Z5504 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u57 Z2083 57),Z6726,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2886,Z7478,Z2886,Z2886⟩⟩,⟨⟨Z287,(R Z4757 u8 8),Z287,Z287⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5857 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),Z6877,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3099 u108 108),(R Z7812 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z668 u69 69),Z5026,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1504,Z6097,Z1504,Z1504⟩,⟨(R (R Z2482 u104 104) u108 108),Z7025,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3267⟩,⟨⟨Z820,Z5321,Z820,Z820⟩,⟨(R u98 Z1755 98),(R Z6461 u104 104),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2688,(R (R Z7282 u10 10) u74 74),Z2688,Z2688⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,(R Z5648 u56 56),Z1115,Z1115⟩,⟨(R u44 Z2175 44),(R (R Z6763 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2926 57),(R Z7662 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z4797 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1379 91),Z6005,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,(R (R Z6915 u10 10) u74 74),Z2381,Z2381⟩,⟨(R u121 Z3142 121),Z7846,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z701,Z5090,Z701,Z701⟩,⟨Z1520,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1520,Z1520⟩,⟨(R u18 Z2554 18),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3296⟩,⟨⟨(R u18 Z894 18),Z5361,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R Z1814 u97 97),(R Z6512 u94 94),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7341,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z5737,Z1181,Z1181⟩,⟨(R u44 Z2235 44),Z6790,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2944 121),(R Z7719 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4857 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),Z6040,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,Z6943,Z2420,Z2420⟩,Z3187⟩,⟨⟨Z751,Z5146,Z751,Z751⟩,⟨(R u91 Z1586 91),Z6258,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2618,(R (R (R Z7230 u10 10) u74 74) u104 104),Z2618,Z2618⟩,Z3319⟩,⟨⟨(R u91 Z973 91),Z5394,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),Z6596,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2794,Z7389,Z2794,Z2794⟩,Z3613⟩⟩,⟨⟨⟨Z184,Z4271,Z184,Z184⟩,⟨Z1237,(R Z5813 u56 56),Z1237,Z1237⟩,⟨(R u101 Z2310 101),Z6852,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7789,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4892 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),(R Z6072 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2444,(R Z7001 u104 104),Z2444,Z2444⟩,Z3234⟩,⟨⟨(R Z801 u8 8),Z5213,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1629,(R Z6318 u104 104),Z1629,Z1629⟩,⟨Z2656,(R (R Z7259 u10 10) u74 74),Z2656,Z2656⟩,Z3384⟩,⟨⟨Z1021,Z5441,Z1021,Z1021⟩,⟨(R u37 Z1970 37),Z6673,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2831 u56 56),(R Z7442 u94 94),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5568 u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z6730,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2892,Z7482,Z2892,Z2892⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4774 u8 8) u36 36),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1307,(R Z5870 u56 56),Z1307,Z1307⟩,⟨Z2362,Z6882,Z2362,Z2362⟩,⟨(R Z3103 u108 108),(R Z7817 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z673,Z5039,Z673,Z673⟩,⟨Z1508,(R (R Z6174 u10 10) u74 74),Z1508,Z1508⟩,⟨(R (R Z2487 u104 104) u108 108),Z7029,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3274⟩,⟨⟨Z825,Z5341,Z825,Z825⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6470,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2696,(R (R Z7287 u10 10) u74 74),Z2696,Z2696⟩,Z3495⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3823,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1137,Z5661,Z1137,Z1137⟩,⟨Z2207,(R Z6771 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7674,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z405 u104 104),(R Z4815 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1383 91),Z6014,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,Z6926,Z2389,Z2389⟩,⟨(R u121 Z3150 121),Z7852,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z719 u74 74),Z5101,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1553,(R (R Z6212 u10 10) u74 74),Z1553,Z1553⟩,⟨(R u98 Z2573 98),(R (R Z7186 u10 10) u74 74),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3303⟩,⟨⟨(R u18 Z901 18),Z5370,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u98 Z1848 98),(R Z6527 u94 94),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7351 u94 94),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3875,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1199 u71 71),(R Z5761 u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6823,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2951 57),(R Z7770 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),Z6053,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2432,(R Z6974 u104 104),Z2432,Z2432⟩,Z3198⟩,⟨⟨(R Z771 u71 71),(R Z5174 u56 56),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1596 91),Z6270,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,(R (R Z7235 u10 10) u74 74),Z2623,Z2623⟩,Z3351⟩,⟨⟨Z985,(R Z5404 u56 56),Z985,Z985⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z6607 u104 104),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2801,Z7425,Z2801,Z2801⟩,Z3619⟩⟩,⟨⟨⟨Z188,(R Z4355 u56 56),Z188,Z188⟩,⟨Z1243,(R Z5828 u56 56),Z1243,Z1243⟩,⟨(R u101 Z2317 101),(R Z6858 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7793,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,Z4906,Z618,Z618⟩,⟨Z1450,Z6081,Z1450,Z1450⟩,⟨(R u44 Z2448 44),Z7006,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3245⟩,⟨⟨Z805,Z5219,Z805,Z805⟩,⟨Z1642,Z6333,Z1642,Z1642⟩,⟨(R Z2671 u36 36),(R (R Z7263 u10 10) u74 74),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3390⟩,⟨⟨Z1033,(R Z5460 u56 56),Z1033,Z1033⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6696,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2840,Z7457,Z2840,Z2840⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z1107 18),Z5596,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u44 Z2118 44),(R (R (R Z6753 u10 10) u74 74) u94 94),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2900,(R Z7640 u94 94),Z2900,Z2900⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z4786 u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R Z5962 u10 10) u74 74),(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨Z2369,(R (R Z6905 u10 10) u74 74),Z2369,Z2369⟩,⟨(R u57 Z3111 57),Z7836,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z680,Z5076,Z680,Z680⟩,⟨Z1512,(R (R (R Z6189 u10 10) u74 74) u94 94),Z1512,Z1512⟩,⟨(R u121 Z2516 121),Z7033,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3285 u56 56)⟩,⟨⟨Z829,Z5349,Z829,Z829⟩,⟨(R Z1786 u36 36),Z6484,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R (R Z7292 u10 10) u74 74),Z2700,Z2700⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3835,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u7 Z1156 7),(R Z5703 u56 56),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R Z2220 u108 108),Z6776,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2935 121),Z7679,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4831 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z6020,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z6930,Z2401,Z2401⟩,Z3167⟩,⟨⟨Z724,(R Z5117 u36 36),Z724,Z724⟩,⟨(R u27 Z1560 27),(R (R Z6222 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2584 98),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3308⟩,⟨⟨(R u18 Z908 18),(R Z5375 u36 36),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u37 Z1879 37),Z6578,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7366,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3881,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1212,(R Z5771 u36 36),Z1212,Z1212⟩,⟨Z2276,Z6827,Z2276,Z2276⟩,⟨(R u121 Z2975 121),(R Z7774 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z565,(R (R Z4879 u8 8) u56 56),Z565,Z565⟩,⟨(R u91 Z1421 91),(R Z6057 u94 94),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2436 44),Z6979,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z776 u71 71),(R Z5187 u56 56),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1606,Z6282,Z1606,Z1606⟩,⟨Z2639,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),Z2639,Z2639⟩,Z3359⟩,⟨⟨(R u18 Z1000 18),(R Z5414 u56 56),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1940 101),(R Z6622 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2805,Z7430,Z2805,Z2805⟩,Z3645⟩⟩,⟨⟨⟨Z192,(R Z4735 u8 8),Z192,Z192⟩,⟨Z1248,(R Z5843 u56 56),Z1248,Z1248⟩,⟨Z2329,(R Z6862 u104 104),Z2329,Z2329⟩,⟨Z3052,(R Z7803 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z631,Z4989,Z631,Z631⟩,⟨(R Z1473 u21 21),Z6085,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u44 Z2452 44),(R Z7011 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3257⟩,⟨⟨Z811,(R (R Z5273 u36 36) u56 56),Z811,Z811⟩,⟨Z1652,Z6342,Z1652,Z1652⟩,⟨Z2675,(R (R (R Z7268 u10 10) u74 74) u104 104),Z2675,Z2675⟩,Z3443⟩,⟨⟨(R Z1037 u82 82),(R Z5477 u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z6714 u10 10) u74 74),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2851,(R Z7462 u104 104),Z2851,Z2851⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R (R Z5613 u36 36) u56 56),Z1111,Z1111⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6759 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2909 u104 104),Z7656,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z390,(R Z4791 u8 8),Z390,Z390⟩,⟨(R u27 Z1363 27),(R Z5986 u94 94),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2377,(R (R Z6911 u10 10) u74 74),Z2377,Z2377⟩,⟨(R u121 Z3132 121),Z7840,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z687,Z5085,Z687,Z687⟩,⟨Z1516,(R (R Z6198 u10 10) u74 74),Z1516,Z1516⟩,⟨(R Z2537 u97 97),(R (R Z7173 u10 10) u74 74),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3292⟩,⟨⟨(R u18 Z884 18),Z5356,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1801,(R Z6498 u94 94),Z1801,Z1801⟩,⟨(R Z2722 u21 21),(R Z7335 u104 104),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1170 u21 21),(R Z5714 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2227 44),Z6784,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2940 121),Z7685,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4845 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),(R (R Z6033 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2409,(R Z6938 u104 104),Z2409,Z2409⟩,Z3175⟩,⟨⟨(R u7 Z732 7),Z5135,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u27 Z1571 27),(R (R Z6227 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2600,(R (R Z7199 u10 10) u74 74),Z2600,Z2600⟩,Z3314⟩,⟨⟨(R u27 Z954 27),(R Z5386 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6584,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7373 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3593⟩⟩,⟨⟨⟨Z176,Z3890,Z176,Z176⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5784 u36 36) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u37 Z2291 37),(R Z6837 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z7784,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4885 u8 8) u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1425 91),Z6066,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2440 44),(R Z6986 u94 94),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3211⟩,⟨⟨Z781,Z5192,Z781,Z781⟩,⟨Z1622,(R Z6305 u94 94),Z1622,Z1622⟩,⟨Z2646,(R (R (R Z7245 u10 10) u74 74) u94 94),Z2646,Z2646⟩,Z3376⟩,⟨⟨(R u18 Z1004 18),Z5431,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u37 Z1960 37),Z6654,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,(R Z7438 u94 94),Z2824,Z2824⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4749 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5850,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),Z6872,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u44 Z3072 44),(R Z7807 u104 104),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z654,(R Z5018 u36 36),Z654,Z654⟩,⟨(R Z1496 u94 94),Z6093,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2464,(R Z7015 u104 104),Z2464,Z2464⟩,Z3262⟩,⟨⟨Z816,Z5315,Z816,Z816⟩,⟨(R Z1656 u94 94),Z6457,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2682,(R (R Z7278 u10 10) u74 74),Z2682,Z2682⟩,Z3465⟩,⟨⟨(R u85 Z1069 85),(R Z5490 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6720 u94 94),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2855,Z7474,Z2855,Z2855⟩,Z3747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30419 ok30419)
