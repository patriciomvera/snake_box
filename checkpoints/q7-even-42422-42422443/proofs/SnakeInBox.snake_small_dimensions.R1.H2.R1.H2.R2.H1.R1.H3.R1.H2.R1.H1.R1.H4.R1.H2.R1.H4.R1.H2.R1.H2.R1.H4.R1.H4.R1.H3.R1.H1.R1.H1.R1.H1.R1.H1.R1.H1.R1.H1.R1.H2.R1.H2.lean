import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s17646 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 8117414143935113560072) (lf 1204359) (lf 1204359)) (node (lf 130304812916909) (lf 127554355527716) (lf 130304812916909) (lf 130304812916909)) (lf 68725987057693) (lf 141303956119745)) (node (node (lf 5838675991) (lf 9445669791436188024844) (lf 5838675991) (lf 5838675991)) (node (lf 3825639449) (lf 8560289146082511536176) (lf 3825639449) (lf 3825639449)) (lf 15504023779) (lf 3539287)) (node (node (lf 1302559) (lf 6936714446720102334490) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8707908158857985982556) (lf 12819325103) (lf 12819325103)) (lf 16040960235) (lf 1425454)) (node (node (lf 125905692598437) (lf 90170691190816) (lf 125905692598437) (lf 125905692598437)) (lf 1925339) (lf 140754200363192) (lf 125355600674856))) (node (node (node (lf 13355835527) (lf 9445777875628221857800) (lf 13355835527) (lf 13355835527)) (node (lf 131404458762415) (lf 130854501072956) (lf 131404458762415) (lf 131404458762415)) (lf 1826911) (lf 3244303)) (node (node (lf 10268893321) (lf 7305604285601620901902) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 8560280145480326545468) (lf 1531963) (lf 1531963)) (lf 134706081112293) (lf 3482023)) (node (node (lf 122606352326799) (lf 140747824168986) (lf 122606352326799) (lf 122606352326799)) (lf 141300197744829) (lf 130307833233580) (lf 138551351017536)) (node (node (lf 15503515811) (lf 9445579730438756728864) (lf 15503515811) (lf 15503515811)) (lf 22549364817) (lf 70926889361469) (lf 9297996781644673400884))) (node (node (node (lf 11544002701) (lf 8117288045344570212364) (lf 11544002701) (lf 11544002701)) (node (lf 1369129474381414440) (lf 1802332) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1008928926708973726) (lf 3211569)) (node (node (lf 981886983952621714) (lf 127552879132686) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064438813) (lf 8781650085962545086532) (lf 33539064438813) (lf 33539064438813)) (lf 61029808136231) (lf 1245208)) (node (node (lf 53330676293661) (lf 107762474844186) (lf 53330676293661) (lf 53330676293661)) (lf 9445602264933595480224) (lf 2007267) (lf 2064508)) (node (node (lf 128104984289447) (lf 8191345248612301635616) (lf 128104984289447) (lf 128104984289447)) (lf 14295916741) (lf 9445872510601273245884) (lf 136354743648356))) (node (node (node (lf 10537345171) (lf 7231916387398939181068) (lf 10537345171) (lf 10537345171)) (node (lf 12416622757) (lf 107763951239216) (lf 12416622757) (lf 12416622757)) (lf 141302345490653) (lf 3547567)) (node (node (lf 12684861595) (lf 122055320911886) (lf 12684861595) (lf 12684861595)) (node (lf 106115557073053) (lf 8707863116264642429008) (lf 106115557073053) (lf 106115557073053)) (lf 57731273498665) (lf 123155906297886)) (node (node (lf 1008911880453079192) (lf 127553684439066) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 14027382921) (lf 16980549861) (lf 8265105201110486532124)) (node (node (lf 8560118009301034107016) (lf 130852890460196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8255152219) (lf 70927023808609) (lf 9445453616455050592264)))) (node (node (node (node (lf 106505) (lf 114358336749576) (lf 106505) (lf 106505)) (node (lf 130303739076749) (lf 8707854084876131860516) (lf 130303739076749) (lf 130303739076749)) (lf 12839492374438441861148) (lf 1157564758855778496)) (node (node (lf 14429659287) (lf 129751768203276) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 8117450201319434911804) (lf 8120639513) (lf 8120639513)) (lf 15772442787) (lf 3162463)) (node (node (lf 52229017165851) (lf 8191093043734633545754) (lf 52229017165851) (lf 52229017165851)) (lf 17114325167) (lf 16846282987) (lf 1474612)) (node (node (lf 1026915284316102818) (lf 1310752) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 7449747535) (lf 16980599019) (lf 6862999537914772619308))) (node (node (node (lf 1122313) (lf 78074720927756) (lf 1122313) (lf 1122313)) (node (lf 855780697969049742) (lf 122058944790596) (lf 855780697969049742) (lf 855780697969049742)) (lf 69825364418591) (lf 3408153)) (node (node (lf 12416393353) (lf 87970459942926) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 9445732868219250393148) (lf 138001394393243) (lf 138001394393243)) (lf 134706081079493) (lf 3424633)) (node (node (lf 122606218076303) (lf 8117360110635189665818) (lf 122606218076303) (lf 122606218076303)) (lf 106115557171377) (lf 1957999) (lf 138552693194836)) (node (node (lf 8486285992611741450374) (lf 8191237162221244547104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14698586323) (lf 139105067180253) (lf 9298167925027583557696))) (node (node (node (lf 1216014783430770703) (lf 90169349013516) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751766697) (lf 1949806) (lf 106114751766697) (lf 106114751766697)) (lf 1843297) (lf 3391797)) (node (node (lf 51129505521691) (lf 8117360104038119899150) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311917) (lf 8781713136357328388164) (lf 68723839311917) (lf 68723839311917)) (lf 131407277777063) (lf 105563585773596)) (node (node (lf 10625756967207516225560) (lf 8707745992987516633114) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 178127595274309) (lf 1859795) (lf 94568200896536)) (node (node (lf 128104984289445) (lf 9445732852826087604256) (lf 128104984289445) (lf 128104984289445)) (lf 1098999269653364932) (lf 141304358985967) (lf 139654620758136))) (node (node (node (lf 14295474323) (lf 8191201122429109239820) (lf 14295474323) (lf 14295474323)) (node (lf 16443154597) (lf 8781532981377116962864) (lf 16443154597) (lf 16443154597)) (lf 141302345490593) (lf 3227975)) (node (node (lf 121508719730843) (lf 8707854072781503954958) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 122060555403356) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1621361843598311464) (lf 102265856147496)) (node (node (lf 15235080355) (lf 8560280126788628873242) (lf 15235080355) (lf 15235080355)) (lf 15637979273) (lf 16443547829) (lf 136349911810076)) (node (node (lf 59926672416805) (lf 8191147092427720228900) (lf 59926672416805) (lf 59926672416805)) (lf 14832853203) (lf 70926889590849) (lf 8117306057544056471560)))) (node (node (node (node (lf 565261) (lf 8781587002582412951560) (lf 565261) (lf 565261)) (node (lf 1062952877965025420) (lf 122057602613296) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 123709890977949) (lf 3383707)) (node (node (lf 14429708439) (lf 8560280119092047478796) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 8117459208518689669180) (lf 16711622837) (lf 16711622837)) (lf 59930430971941) (lf 3408231)) (node (node (lf 52228882915351) (lf 107762474844186) (lf 52228882915351) (lf 52228882915351)) (lf 35738221944865) (lf 1639370194860933164) (lf 123157785346106)) (node (node (lf 1368103) (lf 7674638256163890004000) (lf 1368103) (lf 1368103)) (lf 5302181903) (lf 17114816731) (lf 9297996777246626889772))) (node (node (node (lf 11342651529) (lf 7231817308207136849932) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664227982) (lf 120959567364166) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 123710025195679) (lf 3178785)) (node (node (lf 32437673631771) (lf 8117306060842591354894) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451571470490) (lf 122058944790596) (lf 137451571470490) (lf 137451571470490)) (lf 9003074085041039229092) (lf 3219847)) (node (node (lf 7010483411371519295630) (lf 7231970438291049119770) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 141300197728417) (lf 140203773485231) (lf 1835104)) (node (node (lf 57727112224777) (lf 8707800039481580060704) (lf 57727112224777) (lf 57727112224777)) (lf 14698569875) (lf 141304224653501) (lf 126458065109076))) (node (node (node (lf 11678113926) (lf 107761535320076) (lf 11678113926) (lf 11678113926)) (node (lf 105564995961004) (lf 129757136912476) (lf 105564995961004) (lf 105564995961004)) (lf 70925010329681) (lf 3522871)) (node (node (lf 33537319477261) (lf 8781496933888400261134) (lf 33537319477261) (lf 33537319477261)) (node (lf 95509714830349899516968988) (lf 120960238452816) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 131407143297191) (lf 126454307012636)) (node (node (lf 123705863954589) (lf 114359544709146) (lf 123705863954589) (lf 123705863954589)) (lf 179226167328839) (lf 8121131061) (lf 9371657643955939688476)) (node (node (lf 101716705222793) (lf 107763145932836) (lf 101716705222793) (lf 101716705222793)) (lf 118211661586583) (lf 140203773386943) (lf 8781280757807751200776))) (node (node (node (lf 14295670937) (lf 8117450174931155845132) (lf 14295670937) (lf 14295670937)) (node (lf 1515687) (lf 120958090969136) (lf 1515687) (lf 1515687)) (lf 141302345375905) (lf 3178833)) (node (node (lf 103914654638221) (lf 8781713106670514438158) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228341807) (lf 140752253354076) (lf 4228341807) (lf 4228341807)) (lf 16712016103) (lf 102266124582956)) (node (node (lf 10773348927599370633253) (lf 8707863086577828479002) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 1044949476048404616) (lf 13872528070710125199416) (lf 123155906297886)) (node (node (lf 33538124849165) (lf 8117450188125295378468) (lf 33538124849165) (lf 33538124849165)) (lf 16846151899) (lf 14167680482238421270592) (lf 1114120)))) (node (node (node (node (lf 11208302727) (lf 129751499767816) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 108864268189756) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1008927827197329564) (lf 3293453)) (node (node (lf 31338296188937) (lf 8707908114877520871436) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416524441) (lf 127555966140476) (lf 12416524441) (lf 12416524441)) (lf 128108474425509) (lf 3260781)) (node (node (lf 105014166282395) (lf 122056126218266) (lf 105014166282395) (lf 105014166282395)) (lf 96718788228421268288241712) (lf 130307900350637) (lf 139650460008506)) (node (node (lf 11745435815) (lf 8117414157129253093408) (lf 11745435815) (lf 11745435815)) (lf 184724396580942) (lf 9372081034554964132026) (lf 117659287601196))) (node (node (node (lf 11544002701) (lf 8559982881516640485388) (lf 11544002701) (lf 11544002701)) (node (lf 11215908654132681343016) (lf 127557308317776) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 140202699612375) (lf 3195173)) (node (node (lf 837756402579759250) (lf 114358739402766) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026797) (lf 8560280149878373056580) (lf 35738222026797) (lf 35738222026797)) (lf 1892455) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 8560136011600552755226) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 141300197630113) (lf 139654017663150) (lf 1867876)) (node (node (lf 97318121824421) (lf 122056528871456) (lf 97318121824421) (lf 97318121824421)) (lf 64327672045637) (lf 9445872513900345131196) (lf 9298276029010826690656))) (node (node (node (lf 1269907) (lf 122055186694156) (lf 1269907) (lf 1269907)) (node (lf 11363716799950966136868) (lf 129757271130206) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 53332555735073) (lf 3309885)) (node (node (lf 10805813403) (lf 8707800029585975410702) (lf 10805813403) (lf 10805813403)) (node (lf 139100906021037) (lf 140751448047696) (lf 139100906021037) (lf 139100906021037)) (lf 1071984270166769830) (lf 94568603549726)) (node (node (lf 123708011454617) (lf 8781587012478017601562) (lf 123708011454617) (lf 123708011454617)) (lf 126458200121478) (lf 16980582645) (lf 105563585773596)) (node (node (lf 8560118009301034123428) (lf 120957285662756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118211594469526) (lf 2105473) (lf 84671522357256))) (node (node (node (lf 116560313385106) (lf 8117504218126684389388) (lf 116560313385106) (lf 116560313385106)) (node (lf 1368215) (lf 130853695766576) (lf 1368215) (lf 1368215)) (lf 9445746397716005126304) (lf 3293521)) (node (node (lf 14832345229) (lf 8117288053041151606810) (lf 14832345229) (lf 14832345229)) (node (lf 12953575611) (lf 129757942218856) (lf 12953575611) (lf 12953575611)) (lf 16712016041) (lf 1409068)) (node (node (lf 99517413499043) (lf 8781713113267584204826) (lf 99517413499043) (lf 99517413499043)) (lf 745551) (lf 140754200461544) (lf 116559507521576)) (node (node (lf 103915728511141) (lf 8117459195324550135844) (lf 103915728511141) (lf 103915728511141)) (lf 9224371956933029675162) (lf 141304358969569) (lf 96766150443016))))) (node (node (node (node (node (lf 1335431) (lf 8560136001704948105224) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 129753378816036) (lf 130304007577741) (lf 130304007577741)) (lf 68725718556701) (lf 1157564759124410592)) (node (node (lf 5838725143) (lf 120955675049996) (lf 5838725143) (lf 5838725143)) (node (lf 4362543129) (lf 8781650074967428808752) (lf 4362543129) (lf 4362543129)) (lf 15772459235) (lf 3195229)) (node (node (lf 18144022454295) (lf 7231862351899992031258) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819325087) (lf 8707908159957497610334) (lf 12819325087) (lf 12819325087)) (lf 15906726115) (lf 138550143057966)) (node (node (lf 125906229469349) (lf 8117306070738196004896) (lf 125906229469349) (lf 125906229469349)) (lf 1917146) (lf 8389615675) (lf 126455112319016))) (node (node (node (lf 13355901063) (lf 8781713103371979554824) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221903) (lf 114362363281476) (lf 131403519221903) (lf 131403519221903)) (lf 69825498701911) (lf 3260687)) (node (node (lf 88520954929289) (lf 84671925010446) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414197357364871227) (lf 8781641074365243818044) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 130307766132933) (lf 3391859)) (node (node (lf 87421577519247) (lf 6936768489915630878746) (lf 87421577519247) (lf 87421577519247)) (lf 106115691323553) (lf 138554371817644) (lf 139650862661696)) (node (node (lf 11745419399) (lf 7674728328156437577760) (lf 11745419399) (lf 11745419399)) (lf 1835217) (lf 68726792364093) (lf 116560715481146))) (node (node (node (lf 1171471) (lf 8191075021639542636556) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 1818718) (lf 97318524526761) (lf 97318524526761)) (lf 1144037465621479582) (lf 3309873)) (node (node (lf 1286173) (lf 129751902421006) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 9445732872617296904260) (lf 68723570860061) (lf 68723570860061)) (lf 13208364209916567371814) (lf 92369446043676)) (node (node (lf 10625612834976808796184) (lf 8117450182627737239578) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9445602264933327044768) (lf 2007251) (lf 2080894)) (node (node (lf 128104447402121) (lf 8560280130087163756576) (lf 128104447402121) (lf 128104447402121)) (lf 134705007206597) (lf 2089087) (lf 136354877866086))) (node (node (node (lf 12147957907) (lf 96766418878476) (lf 12147957907) (lf 12147957907)) (node (lf 12685058213) (lf 8191237171017337569328) (lf 12685058213) (lf 12685058213)) (lf 123710025212065) (lf 3195205)) (node (node (lf 14832345243) (lf 129751902421006) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472861) (lf 8781650092559614853200) (lf 139101174472861) (lf 139101174472861)) (lf 66527500754985) (lf 1294366)) (node (node (lf 1008911880453062808) (lf 129752707727386) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 15637995657) (lf 16980549845) (lf 9371909845535072895004)) (node (node (lf 1417261) (lf 7231916400593078714404) (lf 1417261) (lf 1417261)) (lf 6241869851) (lf 70927023808577) (lf 90169080578056)))) (node (node (node (node (lf 303113) (lf 8117504215927661133832) (lf 303113) (lf 303113)) (node (lf 130304812884109) (lf 107763951239216) (lf 130304812884109) (lf 130304812884109)) (lf 12839492372788973043740) (lf 1157563659344150720)) (node (node (lf 10671546515) (lf 130851279847436) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 8560172059089269456956) (lf 12953526453) (lf 12953526453)) (lf 1053968771944571042) (lf 3318163)) (node (node (lf 18144022421519) (lf 9445471640749164757018) (lf 18144022421519) (lf 18144022421519)) (lf 17114325151) (lf 1941613) (lf 136351522422836)) (node (node (lf 1026919682362613922) (lf 122056528871456) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5436465167) (lf 16980599003) (lf 7084360466799689891884))) (node (node (node (lf 145138219417609) (lf 5903651734897633214476) (lf 145138219417609) (lf 145138219417609)) (node (lf 1071961176731410598) (lf 127556503011396) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 105785658228184424664121374) (lf 3162395)) (node (node (lf 101715631349897) (lf 8117288046444081840142) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001528610971) (lf 8781695117560772362300) (lf 138001528610971) (lf 138001528610971)) (lf 134706081079461) (lf 3449251)) (node (node (lf 122608365592731) (lf 8191147086930162090010) (lf 122608365592731) (lf 122608365592731)) (lf 106115557171361) (lf 61030076833839) (lf 123159664394326)) (node (node (lf 1384489) (lf 114359947362336) (lf 1384489) (lf 1384489)) (lf 14295916691) (lf 139105067180221) (lf 9371954901322555981888))) (node (node (node (lf 96217938911367) (lf 8117306059743079727116) (lf 96217938911367) (lf 96217938911367)) (node (lf 864788446912544936) (lf 2097280) (lf 864788446912544936) (lf 864788446912544936)) (lf 53332690051153) (lf 3522869)) (node (node (lf 33537051025421) (lf 7305757407988951777294) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 120959567364166) (lf 68723570810925) (lf 68723570810925)) (lf 128108608413863) (lf 116558702215196)) (node (node (lf 10625756967207516209176) (lf 8781532969282489057306) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 15369674949) (lf 137455329886418) (lf 7895918118056491204636)) (node (node (lf 101716168319113) (lf 8707908125872637149216) (lf 101716168319113) (lf 101716168319113)) (lf 1761367) (lf 141304358887647) (lf 139654889193596))) (node (node (node (lf 14295670931) (lf 8560136003903971360780) (lf 14295670931) (lf 14295670931)) (node (lf 1098981675520925860) (lf 108863462883376) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 141302345474257) (lf 3342663)) (node (node (lf 10805813389) (lf 8781641049076476379150) (lf 10805813389) (lf 10805813389)) (node (lf 9298023808193998979228) (lf 127558113624156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1621361843598295080) (lf 1376296)) (node (node (lf 124255955353763) (lf 8707854079378573721626) (lf 124255955353763) (lf 124255955353763)) (lf 15638077577) (lf 16443416757) (lf 138548935098396)) (node (node (lf 33538393350157) (lf 7231970443788607258660) (lf 33538393350157) (lf 33538393350157)) (lf 16846135515) (lf 70926889394241) (lf 96766150443016)))) (node (node (node (node (lf 565285) (lf 9445669789237164769288) (lf 565285) (lf 565285)) (node (lf 1433647) (lf 127555160834096) (lf 1433647) (lf 1433647)) (lf 139103322218653) (lf 3227913)) (node (node (lf 7895918115861830975622) (lf 8707854071681992327180) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526441) (lf 114361826410556) (lf 12953526441) (lf 12953526441)) (lf 59930162274341) (lf 3309929)) (node (node (lf 52228882915343) (lf 108861986488346) (lf 52228882915343) (lf 52228882915343)) (lf 70922862567473) (lf 1639378441399517228) (lf 1523770)) (node (node (lf 3154452519) (lf 8117360113933724549152) (lf 3154452519) (lf 3154452519)) (lf 6375989263) (lf 17114816699) (lf 105564659515436))) (node (node (node (lf 92369178402950) (lf 7674539165976971395084) (lf 92369178402950) (lf 92369178402950)) (node (lf 1450033) (lf 1704016) (lf 1450033) (lf 1450033)) (lf 140202833862871) (lf 3211553)) (node (node (lf 1270064574955225115) (lf 96766553096206) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 137451705688218) (lf 129755526299716) (lf 137451705688218) (lf 137451705688218)) (lf 8707908163813707907236) (lf 3416479)) (node (node (lf 8191075032088930599054) (lf 103364428267546) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115288670369) (lf 140203773452463) (lf 136354475212896)) (node (node (lf 57727649128457) (lf 8781587015776552484896) (lf 57727649128457) (lf 57727649128457)) (lf 981902380739747986) (lf 141304224522429) (lf 136353669906516))) (node (node (node (lf 11678236815) (lf 114358605185036) (lf 11678236815) (lf 11678236815)) (node (lf 105564995961000) (lf 130856648556636) (lf 105564995961000) (lf 105564995961000)) (lf 53332689952801) (lf 3359035)) (node (node (lf 51129505521677) (lf 107761669537806) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187765) (lf 122059750096976) (lf 106115557187765) (lf 106115557187765)) (lf 1071984270166999238) (lf 1277980)) (node (node (lf 106113677910169) (lf 8117504225823265783834) (lf 106113677910169) (lf 106113677910169)) (lf 179227241070663) (lf 8389566517) (lf 92369446043676)) (node (node (lf 128105521225897) (lf 108862657576996) (lf 128105521225897) (lf 128105521225897)) (lf 122609976533143) (lf 1153061709118554334) (lf 84671522357256))) (node (node (node (lf 14295670941) (lf 8781532961585907662860) (lf 14295670941) (lf 14295670941)) (node (lf 1515671) (lf 122057602613296) (lf 1515671) (lf 1515671)) (lf 1153045214564942032) (lf 3211601)) (node (node (lf 121506840682637) (lf 6936696432321592819738) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341791) (lf 127558247841886) (lf 4228341791) (lf 4228341791)) (lf 16712016101) (lf 105564659515436)) (node (node (lf 95119098552483) (lf 8781650062872800903194) (lf 95119098552483) (lf 95119098552483)) (lf 127556637982856) (lf 1693423836756607032) (lf 138549069316126)) (node (node (lf 59927477723173) (lf 8191237164420267802660) (lf 59927477723173) (lf 59927477723173)) (lf 14967070875) (lf 141304359002361) (lf 120955406614536)))) (node (node (node (node (lf 13355786375) (lf 8560280116893024223240) (lf 13355786375) (lf 13355786375)) (node (lf 97318524477583) (lf 1540156) (lf 97318524477583) (lf 97318524477583)) (lf 1135030266232520860) (lf 3326221)) (node (node (lf 1261038684137005078) (lf 9445777877827245113356) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16711622825) (lf 129754989428796) (lf 16711622825) (lf 16711622825)) (lf 130307497681093) (lf 3309933)) (node (node (lf 88521357582479) (lf 127553684439066) (lf 88521357582479) (lf 88521357582479)) (lf 96718788228421268288241696) (lf 139104127639725) (lf 123158187999296)) (node (node (lf 11342766215) (lf 8191201133424225517600) (lf 11342766215) (lf 11342766215)) (lf 184724396580942) (lf 2072701) (lf 123156845821996))) (node (node (node (lf 1278093) (lf 87970325725196) (lf 1278093) (lf 1278093)) (node (lf 1369121227842879528) (lf 129756331606096) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 122610245099679) (lf 3457321)) (node (node (lf 981871590655615122) (lf 1163278) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311931) (lf 8707854102468317904964) (lf 68723839311931) (lf 68723839311931)) (lf 61029942616135) (lf 3539327)) (node (node (lf 1318945) (lf 8707709964190497603610) (lf 1318945) (lf 1318945)) (lf 7121298999747529801888) (lf 1144045712696983726) (lf 136354743648356)) (node (node (lf 92919941079177) (lf 127554087092256) (lf 92919941079177) (lf 92919941079177)) (lf 1531287650685304900) (lf 9445872513900345000124) (lf 9372063005305799114848))) (node (node (node (lf 1728659) (lf 127552744914956) (lf 1728659) (lf 1728659)) (node (lf 1387172460931514421) (lf 140753327095916) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 70925010313249) (lf 3350935)) (node (node (lf 88521223397517) (lf 8781587005880947834894) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138605) (lf 8191345275000580702288) (lf 106115557138605) (lf 106115557138605)) (lf 1071983720075411622) (lf 95668115193886)) (node (node (lf 864779649745649816) (lf 9445669799132769419290) (lf 864779649745649816) (lf 864779649745649816)) (lf 14027382981) (lf 16712114405) (lf 9150449837458353291292)) (node (node (lf 8560081976655523119240) (lf 122056797306916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 122060220711062) (lf 70927023841401) (lf 8117261021547782684680))) (node (node (node (lf 116560313417874) (lf 8191291194421656813580) (lf 116560313417874) (lf 116560313417874)) (node (lf 104465954029718) (lf 140749300564016) (lf 104465954029718) (lf 104465954029718)) (lf 1153045214564843680) (lf 3342673)) (node (node (lf 14832607389) (lf 8560009910810986151962) (lf 14832607389) (lf 14832607389)) (node (lf 12953575599) (lf 130857453863016) (lf 12953575599) (lf 12953575599)) (lf 1117020816129425576) (lf 136350985551916)) (node (node (lf 125905692565667) (lf 9445795899922336022554) (lf 125905692565667) (lf 125905692565667)) (lf 876623) (lf 1153058410180968632) (lf 123156577386536)) (node (node (lf 97318390243469) (lf 8707800041680603316260) (lf 97318390243469) (lf 97318390243469)) (lf 1810525) (lf 141304358772929) (lf 8117360100739585015816))))) (node (node (node (node (node (lf 1335443) (lf 7305793433487435923464) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 140748495257636) (lf 103915460010125) (lf 103915460010125)) (lf 12839492374438441861204) (lf 1157564759124410560)) (node (node (lf 10671562903) (lf 122055186694156) (lf 10671562903) (lf 10671562903)) (node (lf 8120705081) (lf 7305793462074738245692) (lf 8120705081) (lf 8120705081)) (lf 15369789603) (lf 3277149)) (node (node (lf 18144022454287) (lf 7305649328194964455450) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325179) (lf 8781695136252470034526) (lf 17114325179) (lf 17114325179)) (lf 16846266603) (lf 105565196386356)) (node (node (lf 125906229502117) (lf 9445471644047699640352) (lf 125906229502117) (lf 125906229502117)) (lf 5436465223) (lf 8523833403) (lf 136350717116456))) (node (node (node (lf 13356032135) (lf 78074720927756) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 1605700) (lf 131403384938639) (lf 131403384938639)) (lf 53332690001951) (lf 3326223)) (node (node (lf 10805780617) (lf 6936696425724523053070) (lf 10805780617) (lf 10805780617)) (node (lf 11585104751533025091610) (lf 9445723861019995635772) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 130307766132901) (lf 3252619)) (node (node (lf 122606218076311) (lf 7231916395095520575514) (lf 122606218076311) (lf 122606218076311)) (lf 141300197744817) (lf 1135037413930598572) (lf 123159530176596)) (node (node (lf 15503581351) (lf 107762877497376) (lf 15503581351) (lf 15503581351)) (lf 5839167571) (lf 114852675792889672658419772) (lf 138550948364346))) (node (node (node (lf 148439304486927) (lf 8560009903114404757516) (lf 148439304486927) (lf 148439304486927)) (node (lf 106114751783085) (lf 1900648) (lf 106114751783085) (lf 106114751783085)) (lf 1144037465621446814) (lf 3326257)) (node (node (lf 18143888236557) (lf 130851414065166) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221977645) (lf 8707908145663846449220) (lf 35738221977645) (lf 35738221977645)) (lf 131407277777123) (lf 94568469331996)) (node (node (lf 10625756950164884652056) (lf 8191237158922709663770) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9445602263833815416992) (lf 2056419) (lf 139654620758136)) (node (node (lf 101716705222821) (lf 8707854082677108604960) (lf 101716705222821) (lf 101716705222821)) (lf 14832804037) (lf 14093889002893577404478) (lf 138553901154406))) (node (node (node (lf 14295441555) (lf 7231970430594467725324) (lf 14295441555) (lf 14295441555)) (node (lf 134702859460773) (lf 8560172052492199690288) (lf 134702859460773) (lf 134702859460773)) (lf 141302345490641) (lf 3293509)) (node (node (lf 103914386186381) (lf 130851414065166) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 8707908152260916215888) (lf 139100905906333) (lf 139100905906333)) (lf 66527500738601) (lf 136350046027806)) (node (node (lf 11208532131) (lf 130852219371546) (lf 11208532131) (lf 11208532131)) (lf 15638077637) (lf 16980549813) (lf 9371954881531346681884)) (node (node (lf 33538393350181) (lf 96768029491236) (lf 33538393350181) (lf 33538393350181)) (lf 6376087579) (lf 70927023611969) (lf 6936714436824497684488)))) (node (node (node (node (lf 565257) (lf 8191291192222633558024) (lf 565257) (lf 565257)) (node (lf 1062952877965025444) (lf 1441840) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 12839492374438441811996) (lf 3318163)) (node (node (lf 14429642899) (lf 140746884644876) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 8781532987974186729532) (lf 12416622761) (lf 12416622761)) (lf 1876069) (lf 3342687)) (node (node (lf 34636831121423) (lf 96767358402586) (lf 34636831121423) (lf 34636831121423)) (lf 9371810785588751483038) (lf 68726792478765) (lf 138550545711156)) (node (node (lf 1026919682631049378) (lf 127554087092256) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6375989319) (lf 16980598971) (lf 9297969755648862617644))) (node (node (node (lf 92919001325703) (lf 84671790792716) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071953480082833550) (lf 129755526299716) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 123710025195735) (lf 3195163)) (node (node (lf 828750302635278472) (lf 6493992582353198022670) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 104466222637210) (lf 8117459212916736180292) (lf 104466222637210) (lf 104466222637210)) (lf 130307497435301) (lf 3473785)) (node (node (lf 122606218043535) (lf 8707655920994969059354) (lf 122606218043535) (lf 122606218043535)) (lf 106115557105825) (lf 69826438291503) (lf 139652339056726)) (node (node (lf 26940786647049) (lf 8191291205416773091360) (lf 26940786647049) (lf 26940786647049)) (lf 14698602707) (lf 141304224719085) (lf 136352327729216))) (node (node (node (lf 95668115988614) (lf 96766418878476) (lf 95668115988614) (lf 95668115988614)) (node (lf 864788446912544936) (lf 122060555403356) (lf 864788446912544936) (lf 864788446912544936)) (lf 70925010329693) (lf 3359031)) (node (node (lf 51129237069837) (lf 103363622961166) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714830349899919687724) (lf 122059079008326) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 131407143526599) (lf 123155772080156)) (node (node (lf 88521357631641) (lf 108861986488346) (lf 88521357631641) (lf 88521357631641)) (lf 15302557893) (lf 8389599349) (lf 8264852999531353325596)) (node (node (lf 128105521160357) (lf 96768029491236) (lf 128105521160357) (lf 128105521160357)) (lf 1540282755446358038) (lf 141304358887615) (lf 6493884492663606050824))) (node (node (node (lf 12147990681) (lf 7305793435686459179020) (lf 12147990681) (lf 12147990681)) (node (lf 1396149973103722518) (lf 8560181059691454447664) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 123709890896033) (lf 3162443)) (node (node (lf 12684894365) (lf 8707908115977032499214) (lf 12684894365) (lf 12684894365)) (node (lf 4362592315) (lf 129757136912476) (lf 4362592315) (lf 4362592315)) (lf 15638257893) (lf 138549740404776)) (node (node (lf 1351717) (lf 8781641055673546145818) (lf 1351717) (lf 1351717)) (lf 127557309087940) (lf 2039929) (lf 139648446742556)) (node (node (lf 59927477755949) (lf 7305793448880598712356) (lf 59927477755949) (lf 59927477755949)) (lf 14832853147) (lf 70926620958785) (lf 107761266884616)))) (node (node (node (node (lf 9597689991) (lf 120955406614536) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 129754184122416) (lf 26941189316623) (lf 26941189316623)) (lf 139103053717661) (lf 3195149)) (node (node (lf 1253401) (lf 8781650055176219508748) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 120958896275516) (lf 12953526425) (lf 12953526425)) (lf 107598678076773038304280612) (lf 3178861)) (node (node (lf 88521357615255) (lf 1261594) (lf 88521357615255) (lf 88521357615255)) (lf 70922862567457) (lf 1639378441399468076) (lf 136351925076026)) (node (node (lf 6912548903) (lf 8191147090228696973344) (lf 6912548903) (lf 6912548903)) (lf 7449731087) (lf 16846250171) (lf 9298023798844391161900))) (node (node (node (lf 1155085) (lf 8117261023746805940236) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 120960238452816) (lf 26941189365801) (lf 26941189365801)) (lf 123710025162911) (lf 3277089)) (node (node (lf 87421711769747) (lf 103363622961166) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548349) (lf 130855037943876) (lf 1548349) (lf 1548349)) (lf 9003056068993060733092) (lf 3539325)) (node (node (lf 8191210140627843104918) (lf 8117414153830718210074) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197695665) (lf 139654017663206) (lf 138553498501216)) (node (node (lf 89464347826477860678582308) (lf 9445669802431304302624) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1744981) (lf 139104664527069) (lf 138552693194836))) (node (node (node (lf 95668115988614) (lf 1146892) (lf 95668115988614) (lf 95668115988614)) (node (lf 105564995944616) (lf 140752253354076) (lf 105564995944616) (lf 105564995944616)) (lf 70925010329633) (lf 3522875)) (node (node (lf 51131384602653) (lf 114358739402766) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665325) (lf 129756331606096) (lf 103916399665325) (lf 103916399665325)) (lf 1071984270166999206) (lf 136349911810076)) (node (node (lf 123708011454623) (lf 8191291202118238208026) (lf 123708011454623) (lf 123708011454623)) (lf 15503909063) (lf 7852564565) (lf 95667980976156)) (node (node (lf 128104984289417) (lf 114360215797796) (lf 128104984289417) (lf 128104984289417)) (lf 122060220809414) (lf 1153061709118554302) (lf 6936669400828223897608))) (node (node (node (lf 98966516727954) (lf 9445615748240659480588) (lf 98966516727954) (lf 98966516727954)) (node (lf 1564839) (lf 127555160834096) (lf 1564839) (lf 1564839)) (lf 1013431976714698912) (lf 3244369)) (node (node (lf 121508719763613) (lf 7674566195271317061658) (lf 121508719763613) (lf 121508719763613)) (node (lf 8523341883) (lf 129757271130206) (lf 8523341883) (lf 8523341883)) (lf 136904835899561) (lf 123156845821996)) (node (node (lf 99517145063587) (lf 8707908122574102265882) (lf 99517145063587) (lf 99517145063587)) (lf 127557309087880) (lf 1693419988130267192) (lf 8265006128515753967656)) (node (node (lf 59926403915789) (lf 8781532974780047196196) (lf 59926403915789) (lf 59926403915789)) (lf 14698569883) (lf 141304359002337) (lf 127552476479496)))) (node (node (node (node (lf 10134610055) (lf 8781650052977196253192) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221927) (lf 120958896275516) (lf 131403519221927) (lf 131403519221927)) (lf 1135028616763703452) (lf 3162383)) (node (node (lf 1261038683667218440) (lf 84671925010446) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622809) (lf 140750105870396) (lf 16711622809) (lf 16711622809)) (lf 130307497681061) (lf 3342701)) (node (node (lf 122606352326807) (lf 129752707727386) (lf 122606352326807) (lf 122606352326807)) (lf 106115691421873) (lf 139104127590573) (lf 1572928)) (node (node (lf 15503532199) (lf 8560136014899087638560) (lf 15503532199) (lf 15503532199)) (lf 22549241934) (lf 70926889492573) (lf 136350985551916))) (node (node (node (lf 1409165) (lf 6936696424625011425292) (lf 1409165) (lf 1409165)) (node (lf 1369129474381430828) (lf 130855843250256) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 140202699612319) (lf 3440943)) (node (node (lf 981886983952629915) (lf 120955809267726) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064504365) (lf 9445723865418042146884) (lf 33539064504365) (lf 33539064504365)) (lf 57731273252903) (lf 3211649)) (node (node (lf 53328528793629) (lf 8781496940485470027802) (lf 53328528793629) (lf 53328528793629)) (lf 9445602264933595545776) (lf 1666398940121808978) (lf 1884262)) (node (node (lf 128104447402149) (lf 129753110380576) (lf 128104447402149) (lf 128104447402149)) (lf 121510330785989) (lf 9445872513899808129212) (lf 9372081019704308629600))) (node (node (node (lf 14161207443) (lf 129751768203276) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 103365904662576) (lf 103916265447589) (lf 103916265447589)) (lf 70925010214945) (lf 3408193)) (node (node (lf 103914654638235) (lf 9445669792535699652622) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138589) (lf 8707854109065387671632) (lf 106115557138589) (lf 106115557138589)) (lf 1908841) (lf 116558836432926)) (node (node (lf 1008894837821505688) (lf 120956614574106) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 15637995717) (lf 16712114389) (lf 9298023790048298139676)) (node (node (lf 8560118005452542083208) (lf 127554355527716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1794139) (lf 70927023841377) (lf 8781343808202534502408))) (node (node (node (lf 116560313417880) (lf 8707800028486463782924) (lf 116560313417880) (lf 116560313417880)) (node (lf 4362543157) (lf 8191345257408394657840) (lf 4362543157) (lf 4362543157)) (lf 1153045214430625952) (lf 3391829)) (node (node (lf 121508719730829) (lf 8707583863400931000346) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575583) (lf 8707863122861712195676) (lf 12953575583) (lf 12953575583)) (lf 1925227) (lf 138550008840236)) (node (node (lf 125906229436579) (lf 6936714450018637217824) (lf 125906229436579) (lf 125906229436579)) (lf 876635) (lf 140754200461496) (lf 9298167911833444024360)) (node (node (lf 130304007577765) (lf 120957285662756) (lf 130304007577765) (lf 130304007577765)) (lf 68725987057749) (lf 141304224751809) (lf 8560081958509419560968))))) (node (node (node (node (node (lf 10872832134) (lf 108860778528776) (lf 10872832134) (lf 10872832134)) (node (lf 130304812884133) (lf 8191345250811324891172) (lf 130304812884133) (lf 130304812884133)) (lf 12839366271999406669852) (lf 1157564759124213952)) (node (node (lf 10268893319) (lf 127552744914956) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 107764756545596) (lf 8120639529) (lf 8120639529)) (lf 15504007331) (lf 3342685)) (node (node (lf 34636831121435) (lf 90170288537626) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819226783) (lf 8781713150650979549278) (lf 12819226783) (lf 12819226783)) (lf 16040943843) (lf 123157382692916)) (node (node (lf 810742502202319010) (lf 107762877497376) (lf 810742502202319010) (lf 810742502202319010)) (lf 6376005711) (lf 17114833147) (lf 138549740404776))) (node (node (node (lf 7305658333200028598407) (lf 7674485122781442850828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 120959433146436) (lf 131404458745999) (lf 131404458745999)) (lf 69825498701855) (lf 3375385)) (node (node (lf 12416458905) (lf 7674566188674247294990) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 8781650081564498575420) (lf 105016045559963) (lf 105016045559963)) (lf 128108474179749) (lf 3375481)) (node (node (lf 105014032031887) (lf 96767358402586) (lf 105014032031887) (lf 105014032031887)) (lf 141300197744801) (lf 138554371768492) (lf 1736788)) (node (node (lf 15503515783) (lf 8117450185926272122912) (lf 15503515783) (lf 15503515783)) (lf 14430150867) (lf 141304224768237) (lf 123158187999296))) (node (node (node (lf 148439304617999) (lf 7674584201973245181964) (lf 148439304617999) (lf 148439304617999)) (node (lf 106114751783081) (lf 1933420) (lf 106114751783081) (lf 106114751783081)) (lf 1144036915530088606) (lf 3375413)) (node (node (lf 33537319477275) (lf 96766553096206) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311925) (lf 9445777908613570691140) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777095) (lf 95667980976156)) (node (node (lf 10625756967207516225564) (lf 8560172040397571784730) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1613893) (lf 2056403) (lf 139654889193596)) (node (node (lf 97318121808009) (lf 9445723845626832846880) (lf 97318121808009) (lf 97318121808009)) (lf 16443416773) (lf 14093889002893577273406) (lf 138555109113976))) (node (node (node (lf 12147990675) (lf 8117414146134136815628) (lf 12147990675) (lf 12147990675)) (node (lf 16443220149) (lf 8707746005082144538672) (lf 16443220149) (lf 16443220149)) (lf 123710025113761) (lf 3162439)) (node (node (lf 121506572230797) (lf 8560280120191559106574) (lf 121506572230797) (lf 121506572230797)) (node (lf 7084401006900703232156) (lf 9445795929609149972560) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1621353597059760168) (lf 139648580960286)) (node (node (lf 15235063971) (lf 8191345245313766752282) (lf 15235063971) (lf 15235063971)) (lf 14027366537) (lf 16443547861) (lf 126454307012636)) (node (node (lf 26941055082509) (lf 8117360116132747804708) (lf 26941055082509) (lf 26941055082509)) (lf 14967087323) (lf 70926889590881) (lf 90169080578056)))) (node (node (node (node (lf 303117) (lf 8707800026287440527368) (lf 303117) (lf 303117)) (node (lf 1062946280693858444) (lf 120958090969136) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123709890978005) (lf 3547567)) (node (node (lf 10671546503) (lf 8191345237617185357836) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 108864268189756) (lf 12416622745) (lf 12416622745)) (lf 59930430971973) (lf 3391845)) (node (node (lf 52229017165839) (lf 103364428267546) (lf 52229017165839) (lf 52229017165839)) (lf 1581121) (lf 1639378441399517284) (lf 105565599039546)) (node (node (lf 1026919682631073957) (lf 140748226822176) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 7449731143) (lf 17114816747) (lf 7084387488397454164012))) (node (node (node (lf 10268778631) (lf 6936669403027247153164) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176731410574) (lf 1622086) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 140202833862875) (lf 3277083)) (node (node (lf 1269787) (lf 90169483231246) (lf 1269787) (lf 1269787)) (node (lf 137451705696443) (lf 120959433146436) (lf 137451705696443) (lf 137451705696443)) (lf 134705543946405) (lf 3187075)) (node (node (lf 122608365592719) (lf 8781442897289941483546) (lf 122608365592719) (lf 122608365592719)) (lf 141300197728433) (lf 140203773485287) (lf 126458870415456)) (node (node (lf 57727649128485) (lf 8560226086891635212320) (lf 57727649128485) (lf 57727649128485)) (lf 14430134419) (lf 141304224653533) (lf 138551351017536))) (node (node (node (lf 10604372102) (lf 103363488743436) (lf 10604372102) (lf 10604372102)) (node (lf 97318457409704) (lf 127558113624156) (lf 97318457409704) (lf 97318457409704)) (lf 53332690051105) (lf 3424567)) (node (node (lf 51131384569883) (lf 8117414147233648443406) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 127556637229126) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 127008828350631) (lf 125354795368476)) (node (node (lf 106113677910173) (lf 8117459189826991996954) (lf 106113677910173) (lf 106113677910173)) (lf 1630279) (lf 8121131093) (lf 86871887822876)) (node (node (lf 128104447385737) (lf 103365099356196) (lf 128104447385737) (lf 128104447385737)) (lf 122609976631495) (lf 140204578824383) (lf 7674476113383164837896))) (node (node (node (lf 14295474329) (lf 107761535320076) (lf 14295474329) (lf 14295474329)) (node (lf 1564857) (lf 114361021104176) (lf 1564857) (lf 1564857)) (lf 141302345474209) (lf 3195211)) (node (node (lf 14832378013) (lf 8781695092272004923406) (lf 14832378013) (lf 14832378013)) (node (lf 4362592287) (lf 130856648556636) (lf 4362592287) (lf 4362592287)) (lf 128108608659625) (lf 98967589650476)) (node (node (lf 55528357437477) (lf 8560289133987883630618) (lf 55528357437477) (lf 55528357437477)) (lf 114362498449544) (lf 1693423836756607080) (lf 116558836432926)) (node (node (lf 59926672416781) (lf 107763145932836) (lf 59926672416781) (lf 59926672416781)) (lf 14967070931) (lf 14167680482238421467200) (lf 114358336749576)))) (node (node (node (node (lf 10134560903) (lf 122054918258696) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 107764756545596) (lf 61026184060943) (lf 61026184060943)) (lf 1135030266232520916) (lf 3260685)) (node (node (lf 18143619768329) (lf 9445732841830971326476) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 122058407919676) (lf 16711688377) (lf 16711688377)) (lf 130307766132963) (lf 3195245)) (node (node (lf 88521357615247) (lf 120956614574106) (lf 88521357615247) (lf 88521357615247)) (lf 70922862469153) (lf 139104127639781) (lf 138550948364346)) (node (node (lf 11342766243) (lf 103364830920736) (lf 11342766243) (lf 11342766243)) (lf 1712209) (lf 16846119099) (lf 116559775957036))) (node (node (node (lf 147337511141389) (lf 8191048000041778364428) (lf 147337511141389) (lf 147337511141389)) (node (lf 35737416605737) (lf 122059750096976) (lf 35737416605737) (lf 35737416605737)) (lf 140202833862815) (lf 3326241)) (node (node (lf 120407194837147) (lf 107761669537806) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026805) (lf 8191345268403510935620) (lf 35738222026805) (lf 35738222026805)) (lf 9003074085041038983332) (lf 3359103)) (node (node (lf 8191210140627843104910) (lf 8191201130125690634266) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 141300197695649) (lf 131407344877742) (lf 139653010145376)) (node (node (lf 89464347826474012186542088) (lf 120957017227296) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 51132995625029) (lf 139104127525053) (lf 139652204838996))) (node (node (node (lf 1237139) (lf 120955675049996) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 127558247841886) (lf 1482805) (lf 1482805)) (lf 70925010313297) (lf 3277117)) (node (node (lf 51131384569869) (lf 8191291195521168441358) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021045) (lf 130855843250256) (lf 139100906021045) (lf 139100906021045)) (lf 1044962122311188646) (lf 138548935098396)) (node (node (lf 106113677893785) (lf 8707800036183045177370) (lf 106113677893785) (lf 106113677893785)) (lf 15503777927) (lf 7852564533) (lf 102265050841116)) (node (node (lf 128105521160329) (lf 1343524) (lf 128105521160329) (lf 128105521160329)) (lf 122060220809366) (lf 1153061709118423230) (lf 7674539163777948139528))) (node (node (node (lf 116558702772370) (lf 108861046964236) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564823) (lf 129754184122416) (lf 1564823) (lf 1564823)) (lf 1153045214564941984) (lf 3260753)) (node (node (lf 12684861581) (lf 87971265249306) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 140752387571806) (lf 4228243487) (lf 4228243487)) (lf 15638241449) (lf 125355869110316)) (node (node (lf 125905424130211) (lf 8781695098869074690074) (lf 125905424130211) (lf 125905424130211)) (lf 127557309071496) (lf 141303956185273) (lf 105564391079976)) (node (node (lf 59927477723149) (lf 108862657576996) (lf 59927477723149) (lf 59927477723149)) (lf 16846119067) (lf 141304359002305) (lf 129751499767816)))) (node (node (node (node (lf 11208351879) (lf 8707908112678497615880) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155279) (lf 127555966140476) (lf 105015240155279) (lf 105015240155279)) (lf 1135030266232471708) (lf 3211535)) (node (node (lf 10805780631) (lf 6936669404126758780942) (lf 10805780631) (lf 10805780631)) (node (lf 9150449853405299277976) (lf 8191345264005464424508) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 125909316706469) (lf 3285391)) (node (node (lf 105014166282383) (lf 130852219371546) (lf 105014166282383) (lf 105014166282383)) (lf 106115691421857) (lf 138554371817700) (lf 136352327729216)) (node (node (lf 11745419427) (lf 8707709967489032486944) (lf 11745419427) (lf 11745419427)) (lf 184724396580942) (lf 70926889492541) (lf 102266661453876))) (node (node (node (lf 11544002701) (lf 7674566187574735667212) (lf 11544002701) (lf 11544002701)) (node (lf 1369129474381430824) (lf 140751448047696) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1144037465621479638) (lf 3178801)) (node (node (lf 981886983818403986) (lf 122055320911886) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570860085) (lf 8560289157077627813956) (lf 68723570860085) (lf 68723570860085)) (lf 61029808365639) (lf 3309953)) (node (node (lf 35736342749209) (lf 7305793443383040573466) (lf 35736342749209) (lf 35736342749209)) (lf 9445602264933595545760) (lf 2056437) (lf 2031736)) (node (node (lf 97318121824393) (lf 130852622024736) (lf 97318121824393) (lf 97318121824393)) (lf 14832804051) (lf 9335178535360133824700) (lf 126459138850916))) (node (node (node (lf 14161240211) (lf 130851279847436) (lf 14161240211) (lf 14161240211)) (node (lf 12685090997) (lf 7305793455477668479024) (lf 12685090997) (lf 12685090997)) (lf 123710025212113) (lf 3440961)) (node (node (lf 10537361549) (lf 120955809267726) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472885) (lf 9445723872015111913552) (lf 139101174472885) (lf 139101174472885)) (lf 66527500755045) (lf 117658348077086)) (node (node (lf 1008911880453079196) (lf 122056126218266) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 13356277897) (lf 16712114357) (lf 9371810766343270563868)) (node (node (lf 8560118009301034123400) (lf 129753378816036) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6376104027) (lf 70927023841345) (lf 7674566185375712411656))) (node (node (node (lf 2080579607) (lf 8781587004781436207116) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 8560280138883256778800) (lf 3825639465) (lf 3825639465)) (lf 6913040483) (lf 3408215)) (node (node (lf 8117414157133615939724) (lf 6493992588950267789338) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114341567) (lf 8781650099156684619868) (lf 17114341567) (lf 17114341567)) (lf 7449976939) (lf 105564793733166)) (node (node (lf 99517413531813) (lf 7231862355198526914592) (lf 99517413531813) (lf 99517413531813)) (lf 181426532859982) (lf 136905574121656) (lf 9371954888128416448552)) (node (node (lf 103915728511117) (lf 122056797306916) (lf 103915728511117) (lf 103915728511117)) (lf 53332555767837) (lf 141304224555201) (lf 103363220307976))))))
set_option maxRecDepth 524288 in
private def p17646 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x144c34b86990d621a7c3208685146a102422d8a3f08920c442e58443070208f41098538882f168c20b452f8006062220bc38515a10c360018186859b000402742a190a628ba12bcadb10f62d545704041882e1aac23d8a2f070a2b545178391070a235451784170a5e1aac119834110a611241c2864f018e010409489508083031c06181ed06220f9c517838506f61ebc2cf85130d2e1a64358869f0c821af432b85f10b86111c11988270082095c11e82cd04260a8402a830d003e007433e820c8f5f2db44ad464f945e105c3558853070a193a3acc59f0f5d193e188823306821d64188864f15b1214e1c289aa904f08f41098055000200745bd807a8d5728bc20b838d070a1184569452f88920e441c2823310a611841a0852f104e236445388dd01a20c44364864f8b3e2d82297c44910a611841c2864f06221aac43e81eb01a214bc5b346ab870a112442984610d56193a429c391071a0e1443d8ae111ae26b40f780d106222cf4297c6190c2a1a2c35886430c6608f40a382130202014a20bca2f082e14bc3efc385072222e2297cad70a5e18ee1c28a3a8a5f08cc1a0852f0bdf0c4438e452f83da0f9c1198341071e0e141bd89b51366167c18985130d2a1a5c35786b10c56190435e852f020204a447a8385047a084c3c98b8101861f7c20c83c5001a268a297c3e716d2110c3ef85c30bde15b41f38443048206ac0d989af070614bc3d784fb0ac218ea3c9c37901651aae0f6831104660d043c9464f86f626c44da883f03da167c289869b0d16186401b80c301961aac47a4417945e0e1451d8a2f071e0e441c68385082e214c4ac88d711b60f9c2e58b71087e0244327495995ae0dec0f685130d2e1ac432086950d5e18ac1c78385173e2d5c1888379047a084c02981010252256406380b2973f0e3c1c289b316af2dc4096864e90a70dec0f684170a261a6c3458619145e0e441c28b3d10a6209c5b388a6967b0e341c2887b16ce26b2429ca2f03da0dec20b85130d361a2c30c8b3d070a2dc4080812916ae2d9c4294b57907e23d40658b56967b0e3c1c289b316ce21fa20bc59b145e0e3c1c8838d070a105c46b88db07ce2cf220bca2f0b360e3c1c2841715af0e341c28ad2882f105c56b4b9d8c7a19ca5cdc6970d6219ca20bcb71025a105a5ccc2770675180e3038603052e0cea5cbc199045518de32d8636882f0f9c23085cb082e1ab421f4b958a12141c2a54b5982422d625c9c311028d2cf65b885cb082e2cf421f467d84c209ea314c6290cf91e4e10887928c770f9c5b8863b08852e46077841896b311a45ac4b8f8ba2110a5c6c5cb0a712e2e181858d8b1a0aba06dc0db00752e2614a833a96af0de45ab4b87815209ea238c47107452e1610886f89707029c13d4b81802a01425bfc595055d2df623283a28d5704a45b6464f8b960f9c07c846108322dec21f46358d3e18d231ec6b10d05086632786ab0c7a0862327c64f04d92dee1df83d896f3000c5b54b7788d2172c221844507de013c00e83d896eb11141f783d896e71a64591840896e30f9c2e5846108852dbe06a840896db01642e04b6b85a2095c108818696d300540274b6781a200da5b2c05916c70fcc05d4b6188261c825afc3a116bb09045adcb510cf118be34f862e96b3172c2214b578d2a1abc31580b296ab168c0fb80d7162b144c58a8036866f0c9c19b827a96a72ba422c89b896a31a2c32146878cf61a1c1cd8379080d2d3e08d811f04f52d3622c83a096971a2c34d4b49870211021ebc08d07ad1846182861085ab0b5413582ad02f22d1e02c80068c37186c32d867a8c271a943094b458d621a5a5a1c64d04b50a7614e853c968302c415246b984e609bc09846b78d721ada14dc29b0af52cfe1f281130165198e35886628b0313e42c04b3d81221ab61d383d88c4319a435286208ca71ae432946a9892e152a325c3090a6d183e307864a8cbf197c35586a88d4315842dd463b8b0e16e22bac575026f18ec35086ac826704cc13b813696771ac431949c38aca16ea4b4c969112203144e14b398abe0a442bd46298d6618a2313c6270135192632486288cbb120426b464d8cba192635986488c23164c2eb422f8c22193413641f5939a28540fa884c845b08b413a822e8b830fb405d45bd8b8214fc2de4b378b1a0ac23e4c3a707ad13562ad8b26896f158c2df44b38342121c26a43458966150425b4341868a09bc1a047ad8f5a1f1c2ef87c8966b03bc1e2841881e703cc01d4b338bf61a4e17f85d685330a640ef433581d600ea192c335064a09ea332c66509ce183630686929663082401e4b2f84ea0cf2596c0f90075160614d8580965714fc2a383c8965307ec01e41e181162c320cec19d09b1076e0ed827103c12c9e14d857e964b156c2bc46178c2e2c8e34f868496431404590816b09ae12b429a834d0a3e16442b183a90a952c860d0819f0a6d2c7e2808382963b0fbc2a54b1b8a021482351c217008d19fe1f983828a7b15642be43cd879a14f433f86b30d45199e35786668c8f09b432386b90c992c6617d82308c3b1abc30e40a3814609ea58bc6af0c552c5634d868b0c312c4e248851096230e941e64b0f80c2001a586c19d04f52c2e0bb80068f87069426d47858f8613843c241d381120f5a0e0c1d3038209ea18cc27d056e0c62584c173000d) (q (ReplayFast.packedGroup 6 0xf5e1d783d689ab13d426a46bd89a206a2355c26100e90f0e1e1869f895e0d3220dc3eb0835091e05285ef03a206fc5a7824702b51a6e10d827a8d33088c29b4247969e0c8c123827b003a0132341c0a50d050cce1998695802e1a5234bc3230442094a34ac01904f51a0e03b8001006511ae23583a28cfb168c2044651839a09ea322c01f044a0142316c12304f5106e1f4854a871b1f0c27d41d783ae09ea136c26d0cc2194213fc6b10c59050e59d868281b709fc5178391119a09fc0208a2f071e0e340a180c301b62a9c01d8869083618ac54f80cd126e045c02c8053017602e4113869488370e340618233133603140698937153e01641f685c1017e049c20d846b15520d0430c40db8286030c13f8041082600ec061864301b618ea321c3f3025219f231dc615107a20bc06488668c2b185406280d3126918564cc80cd11e508460f7884e828709fc517814304210b46358861484230e3454b41438082104c02082d104fe084431d8a9b06f211241198b7d068216f40a1864308da2a72321caa50c330c5c38e437983c600f20a1c37b06f2050a236c3170b3a1c82168c27f109e09fc2368a9a82872664168814288db07bc3224463862e2a72168c9a10b3a266213fca2f04fe18641c6839111c109fe13f8041145e0e3c1c6823308c6030c20984710c8600ec16881170c561962168c0c300a6013c113800105a211b432c80b901761a561fb82ae8c87190c19a88948cfb0b3405d46598cb2223c06788368cb3032c06b89668c87030c06580d712e62bfc08b8b6c88c7010413f8a2f0c32190c1c6862b08c5195e2c885d68c9f168c289464584662e12315c46d07451866020841304fd119e0f686f88827119c1d1427f882609fc517838d0c32030c31580d101aa00ec447462b8186270406b803b1085186613f8a2f071a2bd40208a2f071a09fc209846383da0e8c224846315d117be00a80328b3f17341138538882728bc1c6827f0826030c01d859f01a2221220dc58d0835167e517827f0c55104e13f8041145e18ec1c6823308d60d042cf803b08262bd41c685ef13920c4c3ac459f871a2bd41c6846b06f607b457b859f0a261a6c3458619006e2212321c38d15e918ee1d180408c570e344dc45778aee034406380d5106915de2bb80d7019e20aa2bbc841019623e2231c37b06f2168c0a1427f842201045be8233068209fc231831116fa16f452d87210b422942231c2330082084413f8b7d0b7a0d041888b7d0eb20c4452a84178b461c8213fc04104222df42de8417137a0c4c1198b7d068209fc390441796fa263a167c7230e36178438f42a188b6102213fc59f0b46271a12bc3110479084602080db88be0e8a020ca2f070a2a4c5178391070a23540208a2f071a0e1412b8a2f071a0e145b48a370fde28bc1c2838f147a036c51783850c7608440208053042603cc1bd823d0c821ac434b8a3b0a26167c2d18b7715bd036e1088041009e036c0298227145e0e1431d801d003e0c4c16782ad04260dec13f82a10a250b3e027801d15ce11a42e58b7516b10a86189830f0d2e1ac4320823b036628fc51c827b08d2172c2bb860884ff0aec3894211808228bc1c683850422095e0908a36842328bc020827f071a0e145b4825701860a8410887cf01962db43eb42a185422b6c06b887a8543030c1508879019e2d9441942a18186032c06b867c84230a84061821110f6032c5b689548423105c23183e716e22e3c10882ce882f030c43e80cb16da255a108c63b06f6167c28980090d3a084419bc65b0c890b460af815d052a0cf2108c63b046608f41208213035606b402a88470006007c00e827b042209840c342cf8186220406587ae85432da418982a10f9e203440980d716e2202a150c3130c560b3c00488791102033c5ac83f31065095e0208b69145e0e1413f863b071a0dec12b87cf101a203c1508b5510150a865b4837b16e2204c2cf8b1484af28bc1c2838d0c5628bc020825705420e1413f863b04660b4456e887d006e186434586430cb208f41208213035606b402a89fb0006007c00e8b6b0b422b9c19b864e85a328bc020825705420e1431d823306f6105c16842a1870a0e34315838504fe2dc4150800910f90a861c2863b04660dec15082d18012144c34b86990d621a7c3208657047a090410981ab035a01545bc884685430e142cf82a084af01045b48a2f070a09fc1bd82d104ae1f3c4058b55101d095e517804104fe0e145b482d1071a0dec12b8a2f008209fc5b482d106260c3c0208a2f070a002444084690b962d641f886858c0e16fc2ac86088c9f0e142cd86850b46193c5734685870a2b7c327c4690b96181a168c313071a0e14168880d16e2204a31dc1ed14750b461c6838505a218ae004887a85a30c4c1c282cf96e20a86004888084ff0e141c7887f071a2b8c0908b690012204204bc1cb015200ca020ca2f0082025a0a1cb730a25025e1c28a92808328bc1c68385146e28bc31d8041145e0a843ef864f070a04a404b80c701aa254a04bc64f025204040f6838506f61a1428986950d2e1a6435786b10d3e18ac31986410cae0c4416882cf071e0e441c2823d0482050c1098b81012e1e4c3eb409784fe0bc40c9809704311a162d18a348c9f0e1432780c3018e035433ecb6512a5193e0f6838f070a0dec1bc8a3d082e) (ReplayFast.packedGroup 6 0x190a2aec55d0af12c8e203838716462ef2407c38b101e2b82609c38b15c1304600a86b2981f054c19f465585ea161415186550b89303602c80b8981700943eb4c098a620e0a2abc55704b518ee2bb863a980f0a1c2b84c058aa6096a601c28b180315941354bff8bfa0a5c29e4bfd838e06225fdc3010a71171e2c285c697f3043c4af42918abe0a442bf4bf78522157c13540478722011a5facbf511ee03344db4bf5818a034c4ae4bf3926603144cb4bf181a223da160c2c1143523865f888a9021223825f8c113020a26e25f7c1ef148d16de2db85228d1b189434642e185c20d025f6c0d3006d2fae0f2825697d303f45ef4be783d6035c01b42eb8b660baa5f2c0df00752f8e0f28bc6967f187459f4be1840a00f25efc20500712e765ce84088fbf088c2b94045821601122e0c0590fbe0fd42e084d38ad60f2403b44818902134a5eec0f100712f6e06a8b9297b3098c0c34bd781c2190a175c0ed06620baa5eac1bb02ca061a5e9c057014201e230bc617006d2f46255849d0a952f3e0a8865a979b112c1c3839e97970e241cf44418722110243ec4a504122c6a023c61d0cce21f402342658312063c0b382650a952f26105803e978f0c441204bc587c603240594bc381aa113c1ef867c8883199c30e8351008a0f2c2204b11894a149a090c1210cb5236e0418b108047008c46d4bc1800a01e25dfc2af017d2ef633b839a867f0a5419f4bbb81120f625dcc27704de02b25dbc00503152ed6229839a97670e441a8479587160e6a3c8c0fd007100660b28019000d1e3e3e1834c8f1b1c2438e82b70e251e2e0fe8b788f131e243ca878d056e1e423c4c7890f1e0afc3c5478985760b1c3c44bb181ea2ebe2d9841e967f19c41ce4b17962e2cfa5d6c2d10ce60e725d5c49708352ea6266835895af022c00340498716012235ac38b0739183e30786b4847b138c3b34041847a01045a88ad68cdb13fc1c4866c888304042204ba787be0e1c1bf4ba5871601125d1c30704552e8608b804e973f045c5b44b8f84be01d2219c4331666151c0e94b83800e067c13d45898b12162c1c14b7f8006063232fc6090c0e156459342a58b0a0a922b9c02100a1026e03f809a86370bbc2f482850ae6197c18d4b7b87160e74571804696f314042914b778b0e175a5bac3e707052dce1c4839c96e318b45b5c66906312d9e280851e86070c0c3ac4b61870214825acc21309e92d5e1c0841896ab03e401c4b3d878e1aea59dc3f3162b037c3ac4aff894e07241a681fb031e01cc01c4af5839207f412a44a389462c6a1dec3bd0a952b9e22c81050716203c1cd4ae38c4a19ea407c80f0ce12b8622c839a873319c41cc48f5895a23d256fc58d018119a6334867495bb2e742064adb96962b5e33c839c95530f8c1bf4aa787e604e2552c18500f92a7e2808538938f15a44e34a5b839606ec584805704f528fe1578595070528f6096804e947722042904a398902152a51ac3f107de268a4fdc485033e05aa4e4c3910089271e0c2826a93832da41838b80936b04bc5b449b3817e2e2c05d49b181ce00ea4d7c59d08b610324d6c27904550c0e18180be93570fdc1fa89a3893612a42a549a1820a01124cdc1a1090e05aa4b3c0150d3606fc4b34999878a1afc03b807b0ad202a4135498f87ba19b24b9c27b12cf02a42f741d789fe14420e1c1c303ad1a6e027869b00a1256e112822704f5256600a879292af04bc13d469b860e1a6a1d7c3af07b12556071895380b202fa4a8c38316fe02fa49bc05b079e0eca47cc17d000d1ebe08483e5016518b61c787ae824f049c31648f583fa063a479c881070518be1f181050c5e02ca46ec00303151a062e5847c84db0264136868091b7009413d48d98726043c022467f8a0219fa46bc4ad0299235625686be91730a3c056462186a6188402248a7841200e2429c55f10a522560ba80068ad701d42b58076911f19145a78b6891031414281854a90ff01d403b856b04d521f61a98213097214da43cc4ad03fa071c0c480030e3d21a61fb87588d6314043584853852215f2423c05b076521061a9862109e91a4624d84a90696106c20e85178a2e0e0a345c3f50a951256348868b092920f628f85b58b6a106c1c1414d8a0207f4290411b802a053408f811b037e00ca41bc5ad0a9520d62d7851e866707f41994833840600f2417c59b0a3d1aa6256834c8d471284354440b8b36102a34bc3950d450cce0e3824f0d2e095410e8333014702ac051482b8ac616ea413c1fb0071204e0e78032887f172c21f48118116023c003480f8c3a0112317c62f0c460112406c6950065202e1c085348933059c24c47ef8672056a3efc0d90eb11f5e0b280068d770f042a546558caa1aea3e7c51306fa1022352c0d90d491f0e24f84af0a951ebe25d83528f27071c019475980b202ea38fc0a500651afe1e2834c8d67088c02846b1898e14da199c3330065027e04f8b828993132427d44998932131424546af80420152352c05900ed1a3e1f483eb093e152a2c9c593060a0aba330c21709e906fe0df81d104f5196e010804e86330e141ce421183da0842176c2ed0631195633086548c4b196c312437f8d620dfa31cc6b10c711a2e359868e8d131a2c35f46698d4a19a2336c6af0cd919be357868886ff19bc1bf466d8cda0dfa27ac391008d))) (q (q (ReplayFast.packedGroup 6 0x4d4397827509b132ee12983671465087e00a8c27043e30ae615804c98730da4522469b802a30e42f780a9184e1a6a397c4bb1466114c3974c3983a2005461c4cb9869e0db2567ca2b06be2b3a65bc36714490f6e1af8a2e811302241ed4c6b976a2ac20f8ca1703e22742129ccb31449090e0ff8c6a843f094c09a421b970200f410d821f048625ca4b3ca3d12cd32be0e38959043632ba659ccb31652194265acc111491259e4b38b809967004442a4cb190d6031c4224253802a087c02682fd04a521fe042887e995f0054026815304a525ce6138972995b071c4ac821f0436309c5c34967843e259a655c0850269267e06080bb01ba0aba455c0ed04c60b9a452c8a51156034446743bf877e016c03b44b38966062249dc99f1276034447e4aa7954e02fa654c1c5037209ea270c6c309c21b42653c105178932961c2839a99472e0c0d1827a9943033458b438d8a4e148458d8255049e140c5ff838c993f00243f848a581a6035c4524c9d8702107264dc05901b201d216bc2d700f532662d3854a992f043c4e44c95849e095417d8325067d324e1b18a2e98d30bfc29c421d843a31a2648c0e10eb1323e08089c898d3088413d4b8b8382093a5b6cb6d12aa2e2c6344c8d865e0932645c5c3059e178c2f2873299130fe41c14c5780520dda4eec3df18ad0f4e01183d306b1124e249848f13b9315e62b8b72990f001403d4c8583ee286a202c37d0809320e0778682990307e461244cb899613ea63fc68b018131f61b587f08b3b068c5c142a18b3a0a82629c26318a531a60718c54874f26f41ea8543074e31a45e980ed04d530562278c149407079c0f78a02911f00544d6888e80c30044030499f819603144cf4baf81f62eba63dc167000d1ebe06287ae98f30a2c13d4c7788ba0e8263ac573034a2e8a639c05b079114ce29984fa80c300340304c71868e0dba06dcbe1121d018603087f1068e004c06d89d698df004c4ed4bdd840a2f72633c1ed0b4614525cdc59b076a107a5a7c45707412c3e5c181a507af0f5c1ac49ad815630d21e6cb9b0a290ee617d833c81b7005462080a50376072c06d8b4f0cb50e3e17d822a86ff13fc1c7837e876f0ee41db83cc80c301842b849538b2a0ac2409c4d106b11f3e0f68bc68d57059c2454571801a1fc2289c0c7029513b627f851289cf07b42d184c381aa1f3a24ac0df12a511fe23f8495098501860308a32836f02a435540978356139a030c06110aa025c4c4419584ee26b206dc81306d9025e5068097165a036a09bc19f161d036e23a8c66812f0d1c1b68097070a036c5f0801313ed025e00989d7005200544da8a3d18de00c41ce86730cc6004c5b48101012a19ec31b8c73026e2e0404b8c70826f137424684ed09e60d24375873d0e7e0654143854f0ae204dc0db4c73862e11740a44c7198e2062c0b2822a98e301b401d4097802a26d451e8c6f00622da4322809698df070c0194c6d88b229f25adc39d16b608ea635c0f7007131a6050805700ed31860e581bb04f5050607080be812f318404b814084af07b412b49bd8142015c049498d8212317a030c0610ca119960098a028ca3004c4eb406190aa0184523443588ea319c4de4141984e04d2030cb8116d2270400a866518c209c40dd8165034a302c406865106b2018419d8989086a1b4c0a0871c8ccb2da4596847518ce199402c8c0b012d19964e08b6906c6005409a80910116309c1ac8007035605d425c8bd3076a263424786650691319e398845316a510d621a873098cb0c041154c61802a04b46304097802a025c0934c63800a061a630c09704f5317e0638b9298bb089c357464f83da193a166c129059a030262dc3e30192101a62cc3e315c2315e33686708ca308145ec41bd837a1942073c0e718ab0fb420e4c5380b2038403a4c2f87e630ba5d1c65b174615ca628c2fd0675313e06f8c0c989b03542278bc302862e4a4aac3ed12a9312e22d8315028d185610f805305fa09422bbc0350aee185251ec01d147931261c08522988f007c34d4c45843e014a4b6cc450196035c4b64c45927a03345514c43874e0f2208fc21f023e0132620c0a50bdd2b5e56b85731857087c613896695af07440ea8573043e086c32d8c11002a30ac1ac84b315ad30fe2808b8c987b11642298a4c9877022c04280749873013c091869a986f04a40274c35839600ca159c2b306020142619c05901c2098c03d468b87ee1a2a618c673179930be02c80c08a4b22042924c2d8ad209aa586c53f0a8a12d234cc2230a021a643598539049e0944029808f06160a4c5864c2b812209ea614c5b116ed2b5e00a8ad7037d309e05085ee984b098c0c744d3811a134a2e0c0d90b8118be064862e85030e14570409b8502026a18dc54d063516be0fe85ae981f0bf46074c0387220d4a2e3c2f50b8d2ec62378bb0854b0bd4152450785be300a24cc5070931308e3a28723184317a43a345af83aa12940c7814d031205940b385270b5e0d8c26d885309f5307e2cd841c89a702241e884d28d4b0294352464b8c9614d204fc2631816027c03a4b6d81c62db260ec38506a503a61f680e908390a9e06e82a7023202e260dc20b00791e4e052879297db2da45d18b808c372b8430d8bec9833083401e4c1780c6001a5dac387176930561ef8408977b0824292464381be) (ReplayFast.packedGroup 6 0xa440dc48a385fa04c23b1c0a506ed1cf606b8a40876700bc3e042c1876616642a541dd85fe31e20dcc2c103ba1d8c12781b9030a1ce2160c2c10ec61e8437584e30e791e8617d81a518f10b0617c87150f420b0437d4131817204c240dc2fd0646303431d42c180da0b0436a47c182b202b23d0c1b903ba06143e0476383ba060c39c81b983ba1d8c0dc881b06461e821b9c34d06e5206e3b181dd038e22e23b1c48d03ba1d8c0bc824509be305c0d3802f06ae31e401382fd00a51d8e0ee848d031205943b18c948f0b106c20c47658312059463c47638646123426f8761834e31e23a8c159014a15061d1837683bb1d440ee44d78bb62a720eec28f09ba135c01881dc89af0a3c135854117ee30b426e84df09ae0d5c4cd8c168ea30a3c0318bf7185a1cec0d384de81732a9c05c41a78342069a26fc4df0f0a1f020d3c1a7182d0be603682f88e9b100c20087248e97068c60b42f985f22542394c7290e961d8421487648e97109c21287628e531d343a584230ea11b3600f804e87fb1b5c36683fd0d951b5e36b872907fe1cd2401c35507b1066e47c8c2c832f0a3c13d819b032e305a39dc19b0e751fee18c8669176514c61c08447169214c418484650ba91efe28483828d6b1ad4316443f87222ecc42083cb070210fa3c1c64b16ed1e0633883188e77065c003458f8b1e174a385c45915ba2b82250c8e111ee2fe44514497892e22042d684a10a4d125e29085230942125c64c41ad835a279c40187e8835b1c2c53f81ad10351c2e0d781b10ff50bb634882ed0e16168c5968a408e1720cc52346918486286a326c3c706991586242816a8aaf15242a283f888ab116c22a8ae8891305ac2a48545091232222a8c10f020a25ba26fc5510f02137c3c1455189ca138c3df42ed97ca2cb4121883304661d042de8b370bb230e42a886910ac215642ab87150e7609f417645578ab2159438542ed85da0adc32685568aa330e4596824310662f9459b82330b7a176438985510e121594348c5890b7d154614285510d2130e638e8b2d048620cc2de85ff0745254615682af00b20fdc4a84a3f946a23ca095c3f3162a12540958b43147d30c64e48ae3194930ae29c8535034a135a34dcbb9195519b6336869a8d6b19a435a4055844e01521d5c3ab075202fa146c28d18011e86146827a85930ae416482c50f41309e46c8ae317691f963f289bd835a200e0d98a008fcb200c0d787e485af178c16b4615893a1852181c059060524de1f78936802f005c4de43af83fa2c42046c08d075d01062858040813f03b404f4c238b1e0e0a5d5c05906061f5a123c385048e1982491c05901be0fcc08080ba9083172c29c8535042612e4420489f9246013444f4b8b96621c3a359cbab0ce518560b384cd1349088e359801d044618545c54c218c9608a260ec5350c96195a569c1e9109128260f381ef141126664b3822a8f5b0bec18381608f53308c3d68ad30bc6308216bc5db0bc21ea20a0c3f70281038e02c80e3078a2664074c2d701d13046246834c977f082c3c84bab84fe329a5d3c0f700750b3661b8129059a007c632805296eb13fc3274a3987de0fc41c085cb16f2148429a85ad14712dae22c8ae10ce618f45a284e68b6316c45bc4b4381ca2f7a57bc01500a92bce0d0848709ad2b6608289c885af03ec02c82d712a92b5e1e28c828faf01640db869515ae02843eb827a95af0164595856b18a60f241d48bbe88a31144514418d84c60632043c085010e013a51bca3715e2112c56c4ad38bb61c8251dcc8b0e6d28de226845115a128a657b8ad308ae2ba24d2c5030915259e0288307009d25665b58c1c927707f40e484a5031d03c60788bc88fcf14045ba47c983b200ca387c04d00c11c161f3841c81fb03f401d42bf8e0a1c3c15f87208e5f0b1c15d879e848f1874123469b8ce22f2a166c3f305991a4615b8b4305d917c63888707056e1c6a2bbc0ad00e907fe00481fe828301641548140812f035404b44ed804230da25dc7c9083912ce1e083c7147506d602681b50fe112062d083150be110362508baa833b067424084b2836b0e9c4198243165a00f40f18a33148e2dcc3398b45036a13b21d3c00910a90e6634886be854307242538c8084a72e9c618424b809a1fca123c4590731087e1a7837483ff01343f841d787e604a405d41d1809a1f9a0daca1b0b46290208fc3e301920a8201fc1ff01ca00fa051c2870369025e2d1840c809b32d4026809712b2005408f8caf0145013602680971652215208dcb311565013604b80151976071c4ac81d116e619cc168896701421a6c08d804d026a0bf412581e303fa07e449d803683a3025c0e880151976071c4ac8b730ce60b445a2896701421a6c08d804d026a0bf412581e303f200dc0eb85770437123435f41d183a232cc4b38a2883a332ec65989a5012e256404a81c7196600542298bb50cf618dc08d804d020205140a480d1061e092c0fc8a86823732b404bccb50436046c04b8ad710ee046c04b8ad7037f003c4fb411b92ce2b5c00a811f1882091c0df81d102360e9a04bc96704a60da404b8af316e2094c1b3809712ce28da04bc98904a61a6c61c84bb08420d9c1b48cbb08a62f2c39786790d7e087c306848d012d1cbe2108ad7182211d4613819d0e5d309e56b80151822309c615842108ea)) (q (ReplayFast.packedGroup 6 0x2b41a1826300620bec01c86f902a6069c0dc83390d8d06e62018726834f1bb411a870282a728240a9413d936e1bd4362813d0db102e6013828f066202b4018802f017105d650686f900720be40ab8153912607a442540b9804e0b6c16e828f066200e41318063064200b416987d50ec2137c5c18a0100a202e40a9402d804e0b7416982df051e05bc0388c9d038200b40ba83e907d60f9c0e98b3300c6099c47d8031076613ec0038487037105d601382df00e20b7420e4089804e099c03182d305be0a3c161836301120b02016c06302de009c16e82df005a05d422f81d3075a12ea0bac28f004e01c4016826304ca0a4416d834d014605d43c881a709be0d541b641a794021be40fa82f903d222620bac28f004e0b7c16e816f02b201c401682d304ce10cc0e0834d193a0cbc18e847b058610b42cc854b126e0db2016c16f00e2009c16e82df005a0bfc2fd817508be195c20e4175805a0bfc0e081dd00e20d34147869506da069c1ac402d804e099c01382df05ba01c40e0834d193a0b6c169828f037200b45aa88fb04ca00bc0ba42f9940607d20bac007090e137c0ba42c398f21a540b4800684cb1cec63c831d03b100b62a28549005a09920e0c16f02b222e20dcc41b058106a60dd818882df009c16e82df00e2107a016c02d112905ae131816b182d054e0a9896912c2032406688448163007c058415783520ff20a9c6c30d9e05bc36240b184ea2e0c02840a3804e0b7c16d8526804f0a3c051802705f20dbc0588c0100c609d419d815302ae059419e85f702b2001c01181b9038211141ec83ad08850706606803b03822a5a0dcc421011206e2058c36f051e028c01382750676055c0a9815905f201c420f8c0d0e8206a438982c3126a02c437142f385e62d021b7c28f0146009c13a833b02ae1b4a19fc4dd00620a6219cc2350d850c8e2798290804f009c03686d283ab113c2258990804f31e417e82f901863034013815903a9009e0618c7905fa0be40138c0d03ab07541918339018e032c41d433997e220b2191cbf3109d09161228a9b01aa033c47e428d987a26da122ca9b138a031c4b541d5818600ea0d4c0c30e9a1b5a013c2f903ba06a463c82fd064e009c42980c3181a01c40ea828d048a0c8c19c858913850ce606187170dae02c44ae432388020c8c1618715064b179c578432388022a7449a85e701621c52146c8530e221ccc39b844307e2270c39a82c309ad07560618c0d051a0cd40ea428d8372074c2a185470b760a3438887250dc21cd40588403058624d2146c245084e1c643a380b1058624ca122c6dd0dca1b9c1ff85e115e106e621481b90dce108c36f41d58cb22a5a013c0c300e20a3c20f85651802009c0b38784804f01c402980a5004e2e420e0c8850196257a0dcc425084e1cb2013c28f018601c420f8c010aca2d5c2c583e90836305c2dc8bd109160d5c01341a985f631e20d0c15305fa04d20c9ca37145102fe0a988a281470a3c0518071185a0d345fb806d007606e405f8339064a02b4018802f02ea13ec0d08c1682eb28ac008885a804b009440940bf981e0a3c051826b0a8601c4616834d0a0e01b401d80bf037205d40d4819303aa0c8c5dc824506d60d8c5dd81c1049311ec382847c848b2b1c008889a83ab02fc03680a317ee141c0ba81a90326303c147826b0a8601c4616834d00c600ec19f8c7902b202940e088030a821cec27d41c18e52111444b8011158506a614780a304d614fc0388c2d069a2fdc17f81dd0baa0cfc3a881c10991064e3b585db0ed905d60518bf70325028e031828f014605f44e38007005e0a3405640a3835215b40b6806d017e06e41198071051e075412281750eca0bec051417582ea305a122c02f0a5e02b41918ca883ab15b4031828f049205e4003802f015a07541918c7883ab018c60581a709f60dca0d4c269051e064c14884f309f215f42788339064a02b40b28189005e09140d4419380da1b5405fc0bf05f225540c940bf817e030c01c81d5017e06e4470828d8646018c0cbc28f18f2065c2ce824e831305940c441d5851e07541b78c2d02fa02fc12782fb0e9631e20eac0bf01860be4038828f03920a340ea87c1083e00e440d81c086df02fc1b784fb17ee0624429816506490dbe4a880bf818601c41478249017e056419189c700761064315841f0d7e1d8c0528bff06de132c63c4419851e271c17c81b9017e0c8c0a983390832092442985750fb61cac06787d511211cae14788390e5609ea3edc1b910d61f5663c872b834e13ea2bac0bf05f2054c20c80a50aea035c06680090fa915d605f82f902a610640528575019600243ed45758012200220cc0c3181902fe0618071017e106401d863b083a02fc20c8249018606e4038828f083e0f9c3e083b30076305c03188e102f20dac0cd8bf708f615d427d4419818601c462a819381860be414780630076206c3958c78817f030c17c828f0aca30040fe80630326255405f83f70b7d064e061828f1802209c0bc819303fa06142b280710c7610645ab858b083616e42458575834e0c920c9c28f0766305a051c6c30d961b1c36a819301460a1c2a785748e5730340a98c47114510a639b872b08521b824a8c7a1049d23ee2be8bff0c02107a470c8e1196220e2470c8e11272034447d48e1819603144ce41b989ba) (ReplayFast.packedGroup 6 0x2ef2271c397171631c226bc39700520dd20e8c1d1115d132e00988ae899306d403044618e1e11840304315887229ec18a8a5c898b09c465144c38bbe1d0a242cc2710b110ce2198446835729142428369035512ee460804d142512c62d1845915c219cc31e8b450985128e59d89e88357275c0098a24828b00545c08b690426040411d81ab0289070e0e18972892b11646188c2715ce04045838b3b12f1121e4818b3b13e5121623e87f08907168c5b7447d8016275a23dc34d0c9a1aea231c3110a2511860da882284db09b446d445f84061a6222bc00b0fe1114600988488883116450d8bdb17d604041098af688730c44231440f8702103c5a44201840216ac5bc44338b9611f4220442d8b120fe2214c61d16b1109e0e3804d03fa129457a824f03522c6220dc38b08350f3618c84910799109627e8536884714041b7441f8b42115c5ce8794883b123c1e6839c88372cfc330423d9362270400a8b690c8a2cc43f3813504e6021c11e87c888332da458f80b700750ac62cb82b0882b0f7c2258408881b0ec45e8423d8a022c7c3f3823d081a131428f88350f060922207c681088d03e65aa83c501f22a9435f439981f20e62201c0d70cf908f6280823d107910065a7831316b90ffe5a188f687fb08242518374871b07f4256837503920e321f6c0a1004d0b5602688d2838329c417688828273140c1c1408f81f22d541f68059092a02ec181813903820214047856b05aa01d21f3c3910c5d0f4e0e0887f02710a0e32b8c230bad08be141822f0c4d0f3e39c84e50e7d06c64de8a81036606c44f4417583e605d20fbc0d103ee00da1a9c385194a19a41a943bb939623b45818c2715c90ece61389a112110e961398b9886fb113c441409d8aa6027430785a481cb03945e4437397c2297219cc5d9067104462fd811080830e5c020436f8722210219fc27307a50ce61cb8450865f03546254113822623da196c2fb18d109f61388b2e813b09f404e41f183e22142192c55b0a3d0c8e0668930835706ac04a803286430fc43df431d81be00e217ec179000d0be61f68b1e85eb01f4639807485e7129444342f1850e197429a42ef87e22f4216fc2e505bb105441542db85fa053c19d42d38696159c20783a907910b1e17e82fb00a508be03f82ef045d02061d280810c520eea161cbad006d0b060118358854b191c6024111885e0442151c28b05b60cf2147c6b918a10a1e29a81a50a71099e256852084cb2bcc003425b8d1a10aa12cc38b0d660e7a124c5010a69079e0f3885081470be4051423d881a2c7a0fac0d11435077635f8b3507861a3a0eac7bb0f7a17a43d541d3899a1aaa0e0c27304de04e2074c3c501d106e651a8b1e83430df4287419788960f7c591417583d229720b7c3ad08720fe20b5c43b0cb505664e48ae30631055e1e7835882a7259c09a413f878a1afc246849f0a2a106c60f402d869a24dc016413d8be62dda04dc2850a9e04fc04d864904b5044617f8656813b154c16382588103020404e40bf876a304205cc5cb0d0902b6115805281131c3415b8716805b12a451f4027805a0a3c056802705b60b7401c802706620cb405f808901720b6c16e82df00e2098c08881b8817f02240b7402d814a009c131802c816326540ea8992805b009c0588321051e1a540168063000e12140388089004e02c45d78159065e0b6c16e82d305be05ac0cf8051017e055c0a9813c82b3009c16d82dd007102c60138263016104460ab81528163009c147802d00c60b6c01880b1005e093c4fd800681630d0c13a802f0ac2001a044c08902b201c40168569004e0b6c16e82df051e098c3e080b104920dac1b3834481633124291841d08fa0dac1b384830969022608880890bf6176403880b9004e0b4c16f82b502ea02c435386530d6e068420187cb032e1e920d0c7b70f46161415285c705e602bc21081a10edd05d63e384030f6502c60888089004e01c416f828f02ea070420180b10ef10706058878682eb009c16f8071034e044404483210bb2301c271817508061d843d84175804e0c842ec807105be05d43da41a78a9e15343da41118bf6009c19085d905ba0b4c15a87570eda04443aa86550a5a1d843b34111804e0ad416e85d9065e0c8416f82d3017217ec3ab87690eda1dac2c181110d4e15343d081a70ea6066419f856e834f08f4603411185ea194c35b81a7054a171c2e28755015e108429481a104561d3c0c8819902221d4c143822e834f0bc41514197804e0b7c15a858505e60a942e380af084206843b94175804e0b7c2a78c0709c61d843e240b180621f02044c0b1004e0cbc16d82dd04c6022401c81528163009c16d82dd007202c4044c0270bf60c840ac807105b60b7416f828f193a118405685b7004e0b7c16e8c9d04c6018c0168569051e0b0c20d8089096102c6013806305b60b74169828f02b2220c0588bf50d89054e42b8a0f03ce2762093c591163902e6191802d80e200b2058cc0d017e02c409340a395a607d2016c02d0146009c16d82dd05be0a3c05c855f0afa0cbc300826302e902e605c802705b61be205cc0b90146009c16d803d00c6098c0fa831d032d02e605c802d0146009c16d82dd05be069c0ac82630072054c0dcc6fd0df6055c19286f482a7055c0a941a7846602e401680a3004e0b6c16e82df051e)))) (q (q (q (ReplayFast.packedGroup 6 0x51601d803d0186078c0a24247870a2b8433886670c3a19e4344845918362b9c61384f50c5a300c10984b90502229c06f84631232243c28084230a76091c49042a1894623fa140c38515c219c43338c030972187427a8213184e2b9c33c868908b2306c4f0850113b6108c33f853b12162404123c5c3090109161ee841e8393018445d41ab8b461014327411b87e20e0a022c035069e137401fc335035600fc02288548207081c6124045965229044c4804502362b9c08181c90c3a19c414041c9992e27240808a1116762432081cae708b20e145b5839f0ce2187433384f51392084c0808c030972040c06d411b965226245208045023607241c28a1316d62f8450f41c9870a2b84339863d08b2129c1a683b506a1046e5208989008a046c0e44223872e2e2c459411b870a2b841118a0b0ce618f422c850b070a2dac08d80c907c62aa4204850d116e051633d86370cf22d440a2411b872e25045a1811a84470e5c5c588b3072e2e2c12241c99482262402281c9070a2dac3f5800d14150726285839717c2046e50b80611169041e6138385073a19c430e8a4d15b227244918916812f013446f4045820e2624022809708b2010c1cb8b31077630c45738101167625d2083c989008a025c43e838515c2203c57386710202187433384f51806084c25c891d02072c545f08c4f0702164c29d409782061172022c045118221f447140459312011404b810715f214041048266820f129c1c28ae10ce618f424c887d020e2f8454d4107869a0ed422c80d5080e0f741c1850908f5025e1cb8097020e2e2c08d4107820e117c562800d103d041e5988106812f21f404b8107872e01845594045808a23a443e88e6808b0114083836908b9041e022839702060ff4580410390fa2bb2022c39716622c04022809783f6088a022c061157500fe0d589890206041c01f80451052220c4458247109a216c22c8bcb0ce218744e4810109ea2b9c242882d12b214b41508c2f0b261d0a022c82510ae222c22c8bcb0ce218744e481010ce60dfc1ee8ae7105a324422c8bcb0ce218741c280450ce60dfc1f086670c7a309c4288353176612fc42783b7012d00fe4c4803f0391093e0d080bf012d07264608a4f08b22b9c0e48bcb0ce619c41bf861d07ba27240808b151235072622c848312ee30c4613810116ca2c1201fc3851312093c253834d076a0bcc1d7845915ce2b8433986710c7a187404b84f50426106c123837303f607244138a1b018600fc64689af1241106e5f08be512790ebe5778b7316f619cc338821706fe18741ee8ad91392040457f8b1512510bce253834d076a0e144c488df08b21084570424f85e60ebc20d8a2508b22f2c338861d1392040427a82130ce60dfc1ee824715ce003421481cf162a093c4864429962a1f4a20dc2f3075e0a04338861d09ea084c22c8c310202309c573841b039e10a41278461925e2cec5414429870a2dac5f08a208837106c4a5880f184e040459d8ac0883711646188c27020200343ee8b3b10390ebe1798aef075e073c20d8b7b0426283c127c1fb049d0ebe513838d801a1fca179c38511be231462c82f303f60c7444e42f3916609161c28b6b04632f8445a4107820606ac083823110b622244c4839706d20e344418829048a217a118c1ab0206041c42e885b0356040c083838513120bcc44188290462073c42f824503fa0ebc49d8bfd0352059c26d84fb10a617f4570824d085219c2122c247109908c61798245048e11840fe81c915ea093c17d8189046111863e6800d10c10916439800d0fa1041e083846113122cc41228385050219c430e866711862b9c4078c2709ea300c4b881010a56263c58a4461820e26245988afd184e23a2083c461020d120e4778ae701be25da230c9891662091423081fb11c62b9c18e891c88c31164461824718622b9c491892c848b1254478410796622bb2081c1ab020621544c48a41020e0e1414086730c7a292462c82451786286c5a18914848b2ca45398b6b036b2f8454b41079482041c12281b506d22064253834d076a0da445380c3032e205a122c107072e00a41ba8245148d041e5208483020e0e5c59884611565041e1cb8497020e00345154497899228b2083c38513120a04339863d08b2082445384a50186139424b81071829125e00680df1289120e1cb8483166211845644483801a2cc4564446381be259222ecb311601091610484a709660d32081c1ab10aa040c4c4824509ae2bac1228b2900860e1422e8b6b09761ff222ecbe10c8611720d0c5a30342120a22ec3851556316449c4245848a129c1a683b51482116414084218ce618f41a8c09704db2f8450d4245965209b41cb850b048a0e145f0864306a231644988b6b12490d465348b6b151909b61cb850b144e091659480608207138c08181b596622be208dcb311589040e4c4810308ba116455784a7069a2bb457882090782125a081c10302360da43f84103870a262408184a7069a0ed40da8aed15c219cc31e8c5b0256258a0dac3850412229c0618a410e16041e2cd8b10820710841c28989072e13c45648abb036a2b8453386730ce219ec4ac863d0cce18dc260835117c2190c1228a9b12922e4c2318c5b0206041c13644f1894a0e141d08673144e1394095894089cb18f445380c315520f8c27e84090b36) (ReplayFast.packedGroup 6 0x247a0b8c1411231025e04b810281f70f1407d41038206283209fc26301da01d2081c045020e040c06181ef021a0c643398b45054204fc0b88a40827f0f0c09f419d80b231ec0a04171820e01140f783850c3626240528103019a035c50d810d18a62452081c107008a0e140f782c2808b291c0818045021a23540d44045821a040c0228529084e043408181c7008a0bcc47a84ad0d5209a41da83c110f22624083838516e2293c0b88881105d040e086810311aa0a820b3c0111449040e0818167020e0434123873d1435059e081810d06d20114083838516e229d41b482c303d6091c50f410382ce04340838103047e0672081c10d094a073c0818107070a08fc50582850585067651380d3019a035c4c48911048a285a0b3c04516e208fc51540fb83f203ea022c167008a291a093c61d1392040427a821303e6049c0f44045821a07f40e3804511ae0d3c1b4819d11ea12b414884df15f506a62d782f2808b01140838011156901160868397069e01142d7836c808b041c0d48011021a0ccc4c48501184e086455b8423008e011455e421998260d4433841a9809a041c00888b682cf0a840b38a468283050459e8c3282cf059c52481a90a020434256851f0b52043410f84b912b106a6154810d0d5212b41e083c704ce1e04083810d0c3a199c4e48c03020212e410c8a410186035c066890f10d2152a0b3c10d11aa06a40b38a78848f1aa41e383c111020a920b3c10d020e0e14154824f0a021aa41da84ad0a3e166c0b88167119106a60838385048e06a4140837113120b0c4b68b9f11d6035c46843718586034c0688aa28353091c08684ad040e06a45f688e4860b26640284247821a041c1c282a9048e223c13382f7020d099e0868385020e140413381e305850bde46f80d71199091e28086a9076a12b44c482f70a3e166c0b88247119d0bde2568b6702cf1aa41e380150a0212b42c485bb167a167c0b38c7b04ce296c035818a85ab158c28f42a98a020434152c20704cd0a8611f8a24850b07ac50b428183d62882127c989111e231a125c1eb1439091e0f580d1058509160528c52847f004408340fb97b203ec1318c86843f0f0c1a686ab077902f606e82a90179046e282811a8433140c35541f3888e0e0429d41e98cce2ecc1e5861d1392040421941758496237a0b8c0d30e15052e458804d0fd105162d38604821b041c00789d6820f006442a40b987be112c5ce8bcc813303cc4c44097809a22ea022c67118ed00fe19080b880332cb400c403596a2114c33c83a0803301141408019006a00fc04b8246807f0e1401f8833009a090c16a833513122b8433988b5168a18f408688e2808307cc37b403f86e20cd44c4883304862ca450d838515c219cc5a2863d021a277c00587f6806b00fc083833501322cc45f0803514e22a5401e81e3069e26241888aed0082084c5c04035807e283c01f809917c2287401f803501322cc419a898914a21fcc18c81ed036619e45a88bc681332e9c19a8989007e00d4538803d03c627f40d78099178e2872083c03f0032237a04ccb510cf20c6201fc281070a00fc0838be11662026452e833513122b84339863d168a2854086c459049d026601f8281003200d40838319021a0cd44c48459028a0cd44c48b3117c2026418c8673168a18f422c837e81330cd44c48be115360c6433d863708b20354188814b17b601fc33c8b510fee06cc5b8809912b1043618c8673168a18f45988be1066a262422c88e30217093c45a410794160e14598833517c226245598b6b142d026604c8106807f00fc5d38c18820f12f4083403f941a011400c8035007e275c1c2833513122b8433d86370cf22d4460d81af17c61104466410788b20c445ed823f05ee086200cc019020e03de19a8988810706bc5f140198502087c01a824701062dc407b831902b21fec5bd89590ce604041e584b90c7a2d1400b8019066a2f844c48459184e2b9c1278a970216037c487410b97c22d94487401984260cd44c48c2715ce244462780df00b22d8c3ac81b700322b041c0827b060a14ea07bc3351312309c4078ae703d1020e01a821f05020e14041824301ee0cd401e8be51312078c57384b1121d03de121803516e2087c1c2839715360cd401d8be51312030c5708c27101e2b9c3388971020225e430e866709ea2ecc10983cb081e2e341c1824512f5020e1c28083066a262422c8ae1184e203c57386730c7a2d140f4824f0216078c01c80df01ee05d4480410b96e20cd44c48c27101e2b9c1c28ae10ce218743338c03097207a4339863d168a116412784f504260404085846105421094589410b870a2b843388667180612f433c860d16a219cc31c880f021a042c4eb849102e20f320f4c10103d2037c48e41e9923a2d9452c408396e228b418c81590ff62dec4ac86730cf2040404182f7042612e425e863d168a18e45a8860d066a262422c8c2715ce121c24881a1050a07a450542858922145428884fd02e214dc5344171835e09040b884eb050a0a921bfc24f14350dc61cb834f06e10d4e31e8b45049d091e022803e843f00d45b8838510660cd44c48ae1048e309c4078ae70cf219c40808b51043e11841a8c501008d087e5b88c1b035e2f8c54b8a210cfe243a01fc397043d00d601a834f007d0bce1cb8cb8850301141cb83471971)) (q (ReplayFast.packedGroup 6 0x26f44e784011409056652e88ad03aa23fa093c025006a1f8c0128077021a0484093850106422c7c0d6825902b22762093cb1f07de0c8428085cb024e14d44d184cd08f505660f189cd137a05644be84011309056622c831516bd01de03b8025006a1f8a03bc10d163e070c2638159049201dc1018b1b047e2de203bc16f00ee068a0b7cb1f0042093c0b741c3821a070c01e416b862205aa0e1c10d040600d40ed802503862792012c10d183600920acc501098e3072012c025001605620d6c50107060c84101821e82d7114c5af402582d600940058245006a19fc0d181db0359075653d80cf083d05ae012832103aa06e423d8b1f004205aa0eac035004a2c7c33f802102de0dda012c035048a009413381a303b6002c0d6c7f90fea06bc37541a3963e14040d14077963e0fd41fb8501098e307435180770a3d05a62c98bfb055d01de2d681690d15009608680210016091458f803504ce05bc0ed80250a7e16442c4833508ea097c0f48281035a01dc1a08579051a07542d082d70f710a3641081af14f507a623a825f05020d040f48775062a1f82140c5010b3e180a133cbe50219093e58f824f0075087e10f825884cb140458f83ef064230fc2e58535050e1334114854b05f616b4192860483d307a43ba41a38d62131c0b781a3012d05ae0b58ba884bf2d4c225828c82df131c12483590b2205ba12cc5210d4231220b4c4cd091605a404b424f816e196a122c833021908fe27b85f704a908963458b1e83e71bbc37882b70de507a63be85df0efd073e0e7851e838726f43754159828200d44034127806a0dda08ac453131104361d380350fe103ae0ed86ea810f033c58b4035946600d400a804d021a045420c81e900762da45c089c103862c7c0758225010e25cc0a9895b052610c421e865f13fa27944c08159140904560868115047e00444244115828227dc086c0350282049c009804d038607a419a803d03c626240868115159d070e5c08225009a07a44e08419002a25cc0e18a3d03e504565c08213035e08ec5a88679169a0914518410d809a043408a836306be299208aca5f06d229b2086c04d09ba0454026841903d200ec0868a5e82a7054c0274127801e215208ac35f141500d601a8a3281cb0324082844f0166263201ac03501ca132a059c63304fe02ca072c12701ca0be43f3838b006a004c1ce86710c3a0eca072c127006a039400989fd00262b9c48340e5824e0e2c01a8501070619fc009839d0ce2187433780e5140e114c13240e5806a049c1c58115106608f4072867f03b20e7433d86370ce2006c22c824f152e2f6c06f8b47020230344cd85930491093e09384590cde187428082650705076600989e4824f00d4041c1190026260201ac23d049e08f408a883306c6046409382f9177e1f9c1af8987006a29944a38a8b157e15440638453162e18c462f403586be1f9c5df82f90716076401a8c6b0ce218744d04035928a00d404141d986be20cc5304127822a08f41b1811906be097c0938ab908b2076412c894683b311641b1883314ca039433f81d91516043c06a8b930c6a19dc6094127823208f408a825f06be049c0728266824f046411e825f06be049c133c94115ce2aba041c903010624c2093c1150cfe046411e825f06be20cc140867b0c6e099c4f889f313d6049c4f14267822a20cc08c823d06be097c280826707050a066098bb5156d099e33f8c3d074219e43388b510c3a19bc1328a970106298a132c38b07ba043c024842b0426170c54f425f86be261a127c35f11a5091e4cd8358848b0d7c557423f86be27ba0ecc35f157d066e08c8988824f11640cd4119866a08fa012c12707f20eb4012411583b22894008845081bb037405285c119361a9402c856b0232045412f8c43004a09ea11fc85500220764512423d828228ba0ecc14107b5043658f8015009e1914086834d00d2001c1328489087a0922043c01512ce09cc04381d9101906962348501171a172c12481a50f5a08a210fc50114720e0a10cc73b03b107e62938b6115bd07d605286a501b2170408c87d683e714041c181270b16164428f84ef0a6907a6079823c8227043c08941cf869a162459e41a9862e116c0a3419b821e2f6a0b8c44f17b5056618b845b0f4d043600a8b1f09360564590810c82b3140458f82f10b2228d44d583f8828300645194107961a041a093c3f9091204361d88006820f155c1fc85430969040e02d805907f103ee2c385f50b7503465a380fe818b17d45bb4097984214da03bc7e514b9011613a865d0c9500660838009003100be1038b1a80331fc400c8369054100660868103038e041c00c82f3008a025c062802f13122b5c54c80d715d500be061813b01a603444708aa100b21afc1e281b700ee01ec017819a818b011406182f3021a040c0e383190ce2199c06281591806040425c80fb1312029434187ef0696157426f40fb820e025c0fa8044818b025c02282f30206013408681c7020e03144c48ad705ed0316119804d0276034406288a5113e0f145b64045812e01140838385190a0b0a04bc09705e6040c08681c7069e07e46408bd901f6127c0018af30f262624093810d149e0f9c0a0891a824f043408181c703f22f6400187931312320424f84af01f60e5c18c81590d6a1fec6138671020a0f2c0b881270282) (ReplayFast.packedGroup 6 0x11cc04d409d963e165c00b409b80160014103806d0a02148c2d5809b02ee005a04dc0050016081c2d8806d032612ac04e857b0666026c51d86111155026e04d8a7a813b2c940e5825d065602ac14f409b840e1e9c3cd82370ef501b6002806d0a02002c1038520812f0fbc1774093840e2de203dc2cf191628ec2f6874480e330a405040558dd61be411a8700806b02c42298c6c800b002c5988004802f006c003840d163d0016038801b0016001402a801707da060c019401780e201540058005006a006c25584ad0a020cb403d80a5135a0bd416d801680f70cec5c48c3480ab01c400d800b000a01540c1817d182e00ca02ac005013a01ec00580710036024c2808615000a12ac04b8bd5013603fc01a871f013a2cdc26a80a5018604342d3805502062c7a02ac05500f10276038801b0126002c002809716f1026e00d8b4700b205dc0ae816e812f06040bd871f01a1024e0058071000a12ac256861505ea029411281a280cf019c63140898e3a130c3a04071800a01b600584ad06ed016e38e873f0bc61d0a02ac3b500e101263af875d0bb61d6a018c14d18b9008e1858282800b002c2808023003600c438f80930046006c018871f000a036401a806d04de06b40528501029a015402d81a50092148428f858105620fc416f878d0e3a1c2439f86e30d82026c393405b80621404036814d0046029401a826f035a058400d871f00160014061861502da142c23985d90b9a14e4180805b164e156403187130e121d0438e87430b0a027202dc08900b601e41da8b0900e102260a288370c0900c6280806d00160014011814d006a185407f805902ba022429f826900f205a40188c2f08ea147c2ac85ad01f60d040c985f1153101b6011801b00160014280809700da024c01940978016008c01a8501024a02ec00bc88f00361c7c0dd809706aa005c63040bb801614040118125111e001406c82ad014a006c0618035029e1c7c4d681bb012e078403c83b518c2047452d807182b201c45498a5d152e065c05d415983e605e2092c00b0046006c00280ff00b22d1c60581d5024a03fc02c835f0a021854595816902b50496002802301fe002c02c8c0b00362d1c0ea806f06be00cc6308a5b024a11d40c5815904be288c008887b06fa20fa0c5c475152605fe12f873082f32a4c54b8387032e0b0c433415d829a31fc1558168811303fc280814d011214e4180815b85aa31fa044c5010b9a173c04440fb879e1baa05dc24b10cd028614382290a71022616e851e80e31c7416282b90f3d018e15f872f0111009630585c9106d008e00580a106ed00160118501029a002c002826104d200d4012807101f6018c05d851e80e31404354851f00e202ea07dc0050a02008c0a68035004a192c1ab800b05fa002c13082690a02149c3b180bb82ba056c2ff80fb031500960118501029a002c00282690c2a009402c81a2804b02ec0d14023800a002c280826101420ddc049802500461c7a049c17f0a410096005800504c218540b6850b0a52009402b805900d609ec31d86cb0322134436786d10aaa138423f402584c2008c0038179004a068a002c501001600d4050809304de05340028377014a056c0d6c32707720bfc54f418b877214e2002c00b006a0284049827704ea09bc002818b0062140403e82d505e901260a685d10091062e280814d0016062c6438b2b02d230340d1c63b0da5053618583070a7100160ef818b000a15da049c00b012602862808615039d024e049800b0ec601d40028057031631841bb40938a02002c30a81cf001605340d1801b18c2015c26980a11876024a0d1c00b006a1b4c31d805900ea302c14c414d8016062c0028165034605340ba41a3987609ec0a6c1b706ed00d601a8a3281771a2c05d4131852a00ca03dc5890d4100d601a807b001504362e584690c11012629a8355088d00d6024800b0fbe00d415680ff03fa235c0a681a3021a002c0fe803503461ae4098802311f230ea0d1c001000a015c654818704c209ec10e86bc821b068c086826104aa0a5403a414d829a002a0d1cc0b02e900d600581fd006905d613d84d3002e0dda024c67f009105be0ea806f006504360e2802316150126005804900f70ccc0d140499436140400581fd11ae185402c8c0b02de06b400d81c704be043403d826904c2009447c868b04f6030c039852703f2166c0808091108e152c2c385390426070c1c3839b0ce619c431e861d082a01240ba41c3910a0044558407b801607f40e3810d00362d1c02c8c0b00f60752086c221021901ee00588d7038e185428081fd031e12ac345807b0186145c2468059038507565e08bd3170d070e12f83b5165605a463f810103d2070c1c38197073619cc33d86630c6e0d240a389a68387070c0ea814683d30c3c164878883ab18cc31b86630d0e0d2455b41c3908600444d4407b80b22eac03d41ad8016068e46b837682df002c46b8c5682b31c1c37a82cb057a1cd42c68710821b2a7c17f824c806b088454f82ff04a1009602c826904c21a2c18189b3004623e4293400b806a0094404802500162752012c025165a043203bc1e5142d00960868c1b0282009403b89d2824f165c1574077821a01dc33f81ad024e05bc0d14127804a00d43f1802513b20094093810d00ee06b401e8b1f0cfe0f740f1826502b2))) (q (q (ReplayFast.packedGroup 6 0x8405c802d167a10ec1ac84b91336133c274800704f615b4035829e80730e5c002812101de19cc31e81e30072030c05c802d01520f1c1ee8a35076a102c29240ef969a26fa075c0e5014a0e9c2b9835d137a084c01e838903c62d6a074c571156903962b88a2481c708cc4de80ea81bb0cd442a40d7832a054a06ac4930a290246010865b02a60244123881081a3304c4c040cd87160e2447540a181520282065c0210cb615cc5d18967024602d426240a18f1e1f0c1e380a11679031e06a80cf11ed02fe0ca8021045609c458740a5814a283205dc27f1789029605287f0809b0abc2ca804c8173046c0168139167902ae1c488a908b22b84339863d168a042a054c3c1126d02961d3803d03f611f204fc459169a0d4c339409b96ea085c34e833704ad025e00a89b5170200ec1158b97026e17ba043c625191d01b610b885e80cb0014036405d8032324a00dc01b1512032c4a1401b81ae0c8a005c00b1419003e2d180b88017006c52381c91486003c030800b01e626c405f400b80c20174519800b14860044613883a80bb0044414400b80ba28cc04b800b0032003c237808701ea2ec42d9833102c6057c30380650616003404f8806812f002c519800f1486021c02e846f0022098c04b81e305d5025e1c380ef01760d8c1ce86730cc6216c247841d17360d22043c2111709002e005809681030f9406380b318bd003e040800f1566003c57680870136003c21a4087801e021c0068818810f290c04d8061001e020405280ab11c62f7454d8387073a19c404380a88157003c33240a59486026c030800f010202944718387073a19c44448ca1015307d44b140a5801e0344444409b95aa003e007801b81022892007ca33013602943288a33001e0e3400c801b06c628c200dc01917ba28c400d8a1d08ce293c247873903021c7a052c5711466290c007865100c20294062836308960e1c054847504a602ac102879b0a1a02e40618bde8157265c61388cc815307b42d184b1083a26ea052c38717ba03141b18a1b03da168c20e8a44801f02040558a33001e0374052801900122012007ca330156020452180dd001e029600c886c801f0e1c0f78019155a112c1ef8bcd0c36003c0548673131227b454282d1014a098c64d8037019a24fa06eca330156004405d40ab90aa00440408851015628cc521808101c6289c0f7838708960f7c5e6861b001e19cc4bf82d10cda2f9c01b89f513d6033406e890281c7289c0f78bcd0ce60b4401b80cd013607d448840ab9466020452180e30022215c04d8bcd0ce219bc12984fd08960e1c09d837701561cc41ef84c7070614d460e85c30bf617d42fc842b0e3a1d0439f85a30635038e0408851010200243f640d980422e8c63a83d71815034600789de8103291c11e835f14660204062c019145d02fe08981330dc502061ae808103b61bac04ec9bd0fea06bc3f14081810228cc06280bf013a026a05fc08101e602045198a4301a20e1c1cf8673168a18f45ee8a1b1482319c05f81aa81a3112c52040c5810203140688a43146604544c48387073e19ec31b867916a22fa450d831104ae084c35781010292025407c40d19466026c062c335010328cc04080c50175020604080b11466290c1c381ef003203440628989176a186c007867313f209fc3d780e3120903465198019010202c452180c513122ed433982d104fe309c3d781f701a2026c45080e9119503464c48bb50ce60b440fb81ef04fe0e1c3d7861b0032005406c8bb50ce60b440fb827f0f5e006406840d9929e067454840d1929a03a454740c586be02c2040ca431466020405840bb803221da040c85506be020400c81be81030da41c380bb073e19cc0f782d1006e030c5a28029068e031405286bf078a0efc246807d07aa145414881850b361e5c3ce87490f32069c1448080818b02ec00c8a3103de0e1c1cf867305a200dc052801917ce03344898c53143102ee00c84490896077456540b1993e2152055c88313ba222a054c0d70c2e100a051c10f189902865ca81d2813b26c409984a10dc5026e23a817e812f083c37c40938b7e12dc34f40718b1e174c2c8838280db08b4380405d80222232026c127070500c610b8700805f1cc439f85e10e8500961f180e4802f1294017400b8a16028a002c141145e002c0028017098e09242c385010c96129430a8025067e172c0de84fb10a6156446e81570a95009628084c70c96092425286b10c2a2ddc062813d0bee14cc01281cd037a0f441604017800a140400584a50a3d001600580050c2a14042da838307d60fa45e8851e800b002c00b802f0009005e005809700e2002c0368005040e16c428080170062071c0e5832d068500c600b8501065a002c002820700da16c400b8071003600c409883428063002c00282070b6201b4255801700e21854112835f0a02013419482010f1604cc34982e3050e05d200bc00500da00c40058177002e002c10381770306027417440318016001410385b100e211e40368501164a064c02e814d00621854255822509421dc202ec00b0136006c28080930b5630a45e8828704f6017458f88f907522f4a049c0930015026e12e80a9053d01c603880970015005e2d58016812f140404b838280e30014036809b00160ccc447831f040e140403885228137002c00282070b62) (ReplayFast.packedGroup 6 0x14a4021802c80cb020404d809f01060194523409f81022f9448a409b9836286a015c02b010102561f88c2280572cc40408be11652291c0158083148e292450d809b1419020e0418988811f0d6c5174083866a0206035885480cb13fc1ca806480d7327c008806a80bf017c34588f280d732dc00540618056291a01fc27d071d00c61c9810f013e2362015c02b0016004c1b38c9e805700ac00589d700260d9c22b402b81ba01ac00588551312004c018802b1652010c1ad8a2f00da292c18b812b17c2023c38e40318056262452180a304d9004e0098a24804b205c3ec87ff004a2052009c57100160d84512801101ba059c4c4806110aa2cb401f80310026002c5178a470a020e0c1ee8a41122a041406480b3035201b4525401380160bb453b8a6b0026249c60d83e30192029450d403f8062018433f8be5111100c64c4806110aa00c40058be5165a0bb42858043174e023c01f8a4b1482020c48a40318062002a030c855018602f44c48b2d00c22acc5588aaf17ca306c087844f128202045434061965a03145f28061151e2b345658025129901865218043094227243118635001603145238061012a05c45204095801a1ffa030c36b1662025403040c59836291a05ec0bd1419030e05e8855141a290c4c48b2d021e2e9c52080bf989a286a05ec00b01730bb442a40ab882e2a72054c3910c410296082806d01660cbc53d409198360c74104809081432c6c3508b78813f113c12d409992a60ac41c1409781da2e3a036c5cb08ca01b204ac5010706155c0838477185617d428f4093885a0e0a022c2f1008a2dda048c50107060fdc33f805901be05a4627814d07a500fe232803e811f0d041d2828f0b9611942228443075a200c405408781fe18ec3644083820a032408f8143035101fe2c4809280db0dbc21f83810cd6021c22140659552187c4d040138382004a002c367000901861d1800480bb0fdc05e40418952193201ac31103ca08e2018c2ed141900b611682b50276041436d828f0dfd00ae5948a0c803321d4430831310c9002e0058a328027002c568400f94de002e005805d00ca004403283970016003c01a8030801f00ac1cb800b0466046400780050032004c016809700760db40658090806b2e2c42a401380ca004c265402b808200ac008803480570184020802b0026088c0054061808200ac0ec4041803200ac53040319176004e1cb800f000a2924009806d001e2cc40158043072e003c002822d006200d6431802b802601fa007ca47001e004e0088064801f002c02e809500c2019442a800f00560e5c005870f00262914613803504622ed4339863d184e2f0c45e4035984e2fa401a88b5091e2ed4339866306920ed433d8637184e114c1c381ed131a10742cd80e7113900d661388c68057295c00583970e1e003c009802b117e0e2c1ce86710c3a268402081b507160e743398b450c7a123c01a8b6b149900d61cb800b023229f401a81a08083123c1ce86730cc60d241da8397001604645f48a97008207b420e859b01ce2462020c08f1255004e637800b072e1c3c0418c270995003e594869100820cd45968be500260264063800e8133002c0148983184e052a020c04104862a5a020c019068a0cd459680410026281a030c06100ba002a030c07f00ca01b404a806b10aa0e5c030809908b22d34339863d168a139c45d8ae7101e040459d80da813329d422c848f169a19cc31e8b4503420dca04ac3970336002a041c3970106002a03fc855165201b632880648083124c036831d0082002c0148981120e2b9c0e8406d8b46078c009800b005203545a5867901a20742035c0391481019600c8a24805b11440164039965a2152016c01910dd00ae1cb800b0232262a00cc019145e0d7c005c7f1001221540628039014a02540d9802d00160e2c1ce867916a202e433a8613005619c430e8ba500fe2dec10a80650072286a032c22f03da0902005c00b117500e601c80a517c2038a005c0e500ca02640054065812a029400581b3005a019405c8a1b0c822d440f68b450cf20e741bd821b0a21019607e800b80162624035847d012a02940d98065005a286c0f6809f02d62ba419080a080d72f8423e400b8242029401682330a160e5c0358339001501961cb803906ea2cb403680a901d215c40528b7300ca19c2054c06d014a02a4066839d0ce21874529869711bd02a623e802d014a29241c480a917ba286c56d8b7481532924036847d005a02941198be1045a1c0410b80aa80db0294119806d01b201b409080a9017e2bbc5b9867916a226dc01680a50f9e09b205fc03900da02a405281b3149d02a609080a5005a02a405f80c316e619cc5a28b75132e0ffc1c4802d09fe2aa2061c389005a02945b5826c817f03bc33c8b5117c226fc05cc0a5005a1f3c50d40a9814a06cc04ac039148901b604a803980720312032c61d0d2e234a016c0c50fe2291c0168b3108f900b6052802d072e0014032806d117501960528233005a0e5c032409581c60292036c00900d901ae01d8bcf0e6100b6523802d014a08cc1cb8005004215cc4b380be80730d74072402d874e2cc41d380e5005a0e64520402d81ca0e9c1ae80a50466076c4de8121072e001407580ef0cf219d45a8860d0c2600ac04a8039048208ec18782130d5e2bec096812f0236)) (q (ReplayFast.packedGroup 6 0x8c00580310042005c008802110a900b60538047011e026402a402186f2008a001c023001600c401c83790006005e05c89d080071764005802306f200b402581e300060294046805d0042000400f8053010a010c1538099002e011458d4003804a1764005802306f200b402581e3010a16ac001804f016601b4017851707460fe40aa83b111f20b9a017c02303c60214001805101462c6c03840038bb2002c0118379005a02140f18015000600045ec818d00de1294014402d804a00e40f180310b7a07c42c489c30d4202840c78b7f010d00ae03b89ee8047002c018802300722892011c0250df2002c2ec802d004600bc0158035008216242dd855900b50106005802b0bb200d4044402b804a002c2ec804c8047009401685d9004600ac23b805700e6010438d4057804a1154032802508aa26da020c5d9015a0c4c4cb402b808200942ec807300b2018a011c02d0df2008c031802d0c3201ca011c023004a176423b800b006201ec02b8559053a214c29e82e505b209cc03e802b015e0eac1e440238bb2008a02bc0570e461c842ee871a80af015c3a385eb0e6d015e2ef85e50e6900b637c85d9013e029c04980a9052a00b402b8074805f082c009402d804a176437c809f0016023c04b8093052e0a5404d80a70152011c0188ba7005601f417a80750ace00b4017804f0862018403f409b806a008a00dc025003621c441880cf10c900d601a809b074502560cf8b468077022c00540338746002a002c051009e00ec01e800500662c7c05b80ae8127029c049408f814e025201cc01101b900a603c80288027002c523833500e603dc01c8b2d174e004c04b861914a9022e0188a24807303dc5be8a47011e00e4521807300762f84045810901be2452047c46b1481022e05f8a42810b0de442a808503de01ca042c09d17de2152019c27301160214408803302e602c2043c0790169020600a805080e302ac04040298052023a019c0330fe1005600a87f080b304ec043405780b2015a01ac03500e100e601c800a817b0a14007407780ee003a05cc1e7001d00ce00a803280bb023402e40958526024a01ac0950069026e21784371812014a007c00f013501a6018800a801f00c40074061963e02d202bc00100ae02ba002c06900c2001201ac035000902d60348305000902ce15980048087010c002403f80d200fa00cc069003102c60348218815f054c00240ad80d20c52055c069172d02a603482a2814f0b1c00240a597420012051c9670009027e03482e0803f007c002409d80d229da04dc06914c10266034822a812f01a41a0409380d20d0a048c0690679003e034800e811f01a40ef4015802a0012029c0530009013e027800480a30144002408d822e0012010c0210009021e03483410872021a040c00500d206242978304803b0014034801c80f3001400f819900a1011e034827104ea0d0a011c0050046011c029403180d20d9c0408031007a2e9c03c820c81030d9c058407f80d2083a03cc7f116622cb45238a1b148200342d18a2500fe1d02039c069141901be053809680db05441d14069801602e40ff800480cb11344dc404d88ee0e8a020c041009a0b34002404d80ca0014026822707e604a4034808d01822f5c1578547147a0f62034c005009a0fcc0948c09088d0136002812900a50106002812900d20fcc000804103ae0304070804c80d330dc002406589da0012031c9890097104c005404387022e8408b800100a60304180899e803b09e400e8304808304bc6224039974e0bb460c40358baa04bc01c403180162f9401a834d0076026c15a8b2d078200c4280851f0b120b745be80928063001401d8035069a01cc1e08041066a026c15a809906ca0d6c419804b0086000c00f84d900622694163854b0b12018a025c035069a001401d806900de01cc020833506ca0d6c01e8367166220cc04d82b5074628f4356811b03b611941a0857905be0a7c28f804b00a2014c00f8956809714c4097804b170500d601e836510660d9c59881db01360ad428e833517ca0264506803516fa0d04036403580f200145f28335007a14641c183a305a600ec20884a906ce2cc4419809b056a11dc02180650002007c02980310d3609bc01a407981360ad45f28099007a14641c183a30a3a0d941ad883306ce2cc40ed82f102222834036c09d0eee1ba415d86ec80cb00145be846b08e20d9c01e803b06ca2cc441980610d9a013c115838f000209bc5dc830917ca0104135857f00f218141e0851b012501860ca804b02a60c1405a819f000d011e18482828087035c02840398612014a01ac26b00f100c6182801d026a02b2002c005117500b61348bb68057000403a4005800a00960358038800b001452040138a1608cc09d83fb0b7a0d0418a846d015500160168a490102002c1fd801300c2140460d8005064200940dc834d0a3e01b441540258016023c00940058102002c030850107060f7400983650086020c09d809107f6155c1ad8c2b0b860014018802b1599001604080611836004c0028043010604ec048800b05da0fec01287f8805701840058501010604ec04082ed0026010c04884a1015212e429b8213008e18fc1c183fb0aae0d941ad8c2b0b860f7460d802b00622a5c4ff8a73036200d2016c08100160bb4506808300ca0c4404f8217015e) (ReplayFast.packedGroup 4 0x1ac42a8013002a0004006800b003600740028855000600440074003802200240108001003e003404180330892034c003863305a202ec01b81e303d6005c2d88003003100860808015009d007e0068080802b0054006c00d0075002e63e800a803b11c4005401b96fa002a003c007028d00660348940802f01a450b400980d20092003c00b0012001c0394009974e2154008808a800f020c1888a1a800300045254003802a025405a40018bb2002c01180850006078c5bc8001000e01cc01680730016008c00080070c322622003c0310072021400b80f100550006000802303c6000c29380848003008c04284ab094a00042ec800b0046021404d800303c62de403c829b016a005401482930f510006001802303c602145bc801d094a176400380b500020c3459c8009014e0a2c0138091027e024a004c5d90016026c02d40078046078c04285d9093a1294255801f04e2059402880070af6061c02f8009007217640058023010a026c00181e316f200f4018826300ce006c01f80bd00320122004c4ab0bb21294138857b0016026c00180470f51000e011800303c600f442a40038012008c00580210006166c0188015009e0404008800f1312009422d80d3035218cc31e840907ba0054051808103c6021428b8b1f00e100960128a268043)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17646 : (runProg 6 (evenMask 217) (s17646,get4 s17646 0) p17646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h44 h56 h72 h74 h85 h102 h103 h108 h120
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s17646 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z6833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1136,(R (R Z7548 u44 44) u108 108),Z1136,Z1136⟩,Z2345,Z3309⟩,⟨⟨(R u27 Z522 27),Z7015,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1397 27),Z7678,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u121 Z2516 121),Z3724⟩,⟨⟨Z724,Z7309,Z724,Z724⟩,⟨(R u91 Z1590 91),Z7837,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2729 101),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z922,(R (R Z7404 u44 44) u108 108),Z922,Z922⟩,(R u101 Z1901 101),(R (R Z3103 u108 108) u123 123),(R (R Z5404 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1183,(R (R Z7586 u21 21) u85 85),Z1183,Z1183⟩,Z2382,Z3385⟩,⟨⟨(R u74 Z593 74),Z7059,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1447,Z7719,Z1447,Z1447⟩,Z2578,Z3830⟩,⟨⟨Z759,(R (R Z7331 u21 21) u85 85),Z759,Z759⟩,Z1636,(R (R Z2802 u102 102) u120 120),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z7443,(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3174,Z5596⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z6940,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R Z2430 u103 103),Z3546⟩,⟨⟨(R Z670 u69 69),(R (R Z7103 u21 21) u85 85),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1508,Z7761,Z1508,Z1508⟩,Z2613,(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z793,(R (R Z7355 u44 44) u108 108),Z793,Z793⟩,Z1656,(R u121 Z2932 121),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1022,Z7474,Z1022,Z1022⟩,(R u74 Z2152 74),Z3210,(R (R Z5857 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 Z486 74),Z6972,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u74 Z1347 74),(R (R Z7645 u44 44) u108 108),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2464,Z3620⟩,⟨⟨(R u74 Z703 74),(R (R Z7153 u44 44) u108 108),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1540,Z7809,Z1540,Z1540⟩,Z2651,(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R (R Z7379 u44 44) u108 108),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u100 Z1851 100),(R u121 Z2977 121),Z5165⟩,⟨⟨Z1041,(R (R Z7499 u21 21) u85 85),Z1041,Z1041⟩,(R u37 Z2284 37),Z3270,Z6792⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R (R Z6856 u44 44) u108 108),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1140,Z7554,Z1140,Z1140⟩,(R Z2353 u38 38),(R Z3315 u120 120)⟩,⟨⟨(R u91 Z548 91),(R (R Z7019 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),Z7691,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2532 121),Z3750⟩,⟨⟨Z728,Z7315,Z728,Z728⟩,(R u91 Z1597 91),(R u101 Z2740 101),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z932 u66 66),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u37 Z1961 37),(R u121 Z3136 121),Z5431⟩⟩,⟨⟨⟨Z141,(R (R Z6894 u44 44) u108 108),Z141,Z141⟩,⟨(R Z1195 u85 85),(R (R Z7592 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2401,Z3433⟩,⟨⟨(R u74 Z605 74),(R (R Z7075 u44 44) u108 108),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1483,Z7726,Z1483,Z1483⟩,Z2584,Z3860⟩,⟨⟨Z765,Z7337,Z765,Z765⟩,Z1643,Z2806,(R (R Z4874 u8 8) u72 72)⟩,⟨⟨Z985,Z7448,Z985,Z985⟩,(R u121 Z2096 121),Z3192,Z5736⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z6952 u44 44) u108 108),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1238,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z1238,Z1238⟩,Z2435,Z3564⟩,⟨⟨Z675,Z7112,Z675,Z675⟩,⟨Z1515,Z7766,Z1515,Z1515⟩,Z2627,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),Z7359,(R Z802 u8 8),(R Z802 u8 8)⟩,(R (R (R Z1733 u33 33) u36 36) u38 38),(R u121 Z2942 121),(R (R Z4962 u56 56) u120 120)⟩,⟨⟨Z1028,Z7482,Z1028,Z1028⟩,(R Z2164 u108 108),Z3239,(R (R Z5870 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 Z492 74),Z6987,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u74 Z1353 74),Z7650,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2471,Z3645⟩,⟨⟨Z707,Z7160,Z707,Z707⟩,⟨Z1548,(R (R Z7818 u44 44) u108 108),Z1548,Z1548⟩,(R (R Z2672 u36 36) u56 56),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u65 Z872 65),Z7384,(R u65 Z872 65),(R u65 Z872 65)⟩,(R u100 Z1860 100),(R u121 Z2981 121),(R (R Z5187 u56 56) u120 120)⟩,⟨⟨Z1108,Z7507,Z1108,Z1108⟩,(R u101 Z2307 101),Z3277,Z6800⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z6861,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1145 u85 85),(R (R Z7573 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2359,Z3341⟩,⟨⟨(R u91 Z557 91),Z7023,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),Z7699,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2554,Z3786⟩,⟨⟨Z737,(R (R Z7322 u21 21) u85 85),Z737,Z737⟩,Z1620,(R (R Z2776 u38 38) u56 56),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z936,Z7426,Z936,Z936⟩,(R u37 Z1971 37),(R u121 Z3143 121),Z5452⟩⟩,⟨⟨⟨(R u100 Z187 100),Z6922,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1200 u85 85),(R (R Z7599 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2412,Z3469⟩,⟨⟨Z621,Z7089,Z621,Z621⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7749 u44 44) u108 108),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2589,Z3868⟩,⟨⟨Z771,Z7343,Z771,Z771⟩,Z1648,Z2847,(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1005,Z7465,Z1005,Z1005⟩,(R u121 Z2109 121),Z3199,(R (R Z5807 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z6961 u21 21) u85 85),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7620 u21 21) u85 85),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2443,Z3579⟩,⟨⟨Z685,Z7126,Z685,Z685⟩,⟨Z1526,(R (R Z7797 u44 44) u108 108),Z1526,Z1526⟩,Z2639,(R (R Z4763 u8 8) u72 72)⟩,⟨⟨Z807,(R (R Z7370 u44 44) u108 108),Z807,Z807⟩,(R (R (R Z1787 u3 3) u33 33) u36 36),(R u57 Z2950 57),Z5072⟩,⟨⟨Z1032,(R (R Z7491 u21 21) u85 85),Z1032,Z1032⟩,Z2211,Z3257,Z6729⟩⟩,⟨⟨⟨(R u74 Z501 74),Z6995,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1380 91),(R (R Z7667 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2481,Z3689⟩,⟨⟨Z711,Z7170,Z711,Z711⟩,⟨(R u27 Z1564 27),(R (R Z7822 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u100 Z2681 100),(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R Z905 u17 17),Z7389,(R Z905 u17 17),(R Z905 u17 17)⟩,(R u100 Z1867 100),(R Z3074 u59 59),(R (R Z5294 u56 56) u120 120)⟩,⟨⟨Z1112,Z7525,Z1112,Z1112⟩,(R u101 Z2316 101),(R Z3288 u56 56),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z6866 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1174 u21 21),(R (R Z7579 u21 21) u85 85),(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R Z2377 u102 102),Z3378⟩,⟨⟨Z582,Z7031,Z582,Z582⟩,⟨(R u91 Z1428 91),(R (R Z7714 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2571,Z3814⟩,⟨⟨Z753,(R (R Z7327 u21 21) u85 85),Z753,Z753⟩,Z1628,Z2786,(R (R Z4848 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z7438,(R u91 Z967 91),(R u91 Z967 91)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3155,(R (R Z5484 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z6928,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R Z1222 u8 8),(R (R Z7608 u21 21) u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2420,Z3489⟩,⟨⟨(R Z665 u69 69),(R (R Z7099 u21 21) u85 85),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1502,Z7755,Z1502,Z1502⟩,Z2594,Z3881⟩,⟨⟨Z775,Z7349,Z775,Z775⟩,Z1652,(R (R Z2856 u103 103) u120 120),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1016,(R (R Z7469 u44 44) u108 108),Z1016,Z1016⟩,Z2134,Z3206,Z5850⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z6966 u21 21) u85 85),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1329 u25 25),(R (R Z7624 u21 21) u85 85),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2450,Z3603⟩,⟨⟨(R u74 Z698 74),Z7149,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1535,(R (R Z7802 u44 44) u108 108),Z1535,Z1535⟩,(R Z2645 u123 123),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z822,Z7375,Z822,Z822⟩,(R (R Z1817 u97 97) u103 103),(R u121 Z2973 121),(R (R Z5144 u56 56) u120 120)⟩,⟨⟨Z1037,(R (R Z7495 u21 21) u85 85),Z1037,Z1037⟩,(R (R Z2220 u108 108) u123 123),Z3264,(R (R Z6772 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u74 (R Z509 u66 66) 74),Z7010,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1390 91),(R (R Z7671 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2485,Z3694⟩,⟨⟨(R u74 Z715 74),Z7301,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1580 91),(R (R Z7827 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u100 Z2693 100),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z914,Z7395,Z914,Z914⟩,(R u37 Z1879 37),(R (R Z3099 u108 108) u123 123),(R (R Z5386 u56 56) u120 120)⟩,⟨⟨Z1132,Z7533,Z1132,Z1132⟩,Z2325,Z3296,(R (R Z6822 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z6835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R (R Z7549 u44 44) u108 108),Z1137,Z1137⟩,Z2348,(R Z3311 u120 120)⟩,⟨⟨(R u27 Z531 27),(R (R Z7016 u44 44) u108 108),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1400 27),Z7680,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2519 121),Z3743⟩,⟨⟨Z725,Z7310,Z725,Z725⟩,⟨(R u91 Z1591 91),Z7843,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2732 101),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨Z924,Z7405,Z924,Z924⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R u57 Z3112 57),(R (R Z5408 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1184,(R (R Z7589 u21 21) u85 85),Z1184,Z1184⟩,Z2388,Z3386⟩,⟨⟨Z596,(R (R Z7061 u44 44) u108 108),Z596,Z596⟩,⟨(R (R Z1469 u21 21) u25 25),Z7721,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2579,Z3835⟩,⟨⟨Z761,Z7332,Z761,Z761⟩,Z1640,(R (R Z2803 u102 102) u120 120),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),Z7445,(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z3178,(R (R Z5676 u56 56) u120 120)⟩⟩,⟨⟨⟨Z300,Z6941,Z300,Z300⟩,⟨Z1228,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z1228,Z1228⟩,(R Z2432 u103 103),Z3550⟩,⟨⟨Z671,(R (R Z7104 u21 21) u85 85),Z671,Z671⟩,⟨Z1510,Z7762,Z1510,Z1510⟩,(R Z2616 u59 59),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R Z798 u8 8),Z7356,(R Z798 u8 8),(R Z798 u8 8)⟩,Z1657,(R u121 Z2933 121),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1025,Z7475,Z1025,Z1025⟩,Z2160,Z3211,(R (R Z5863 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 Z488 74),(R (R Z6975 u44 44) u108 108),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1350 74),Z7647,(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2465,Z3633⟩,⟨⟨(R u74 Z704 74),(R (R Z7155 u44 44) u108 108),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1542,Z7810,Z1542,Z1542⟩,Z2656,(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z829 u72 72),(R (R Z7380 u44 44) u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u100 Z1854 100),(R u121 Z2978 121),Z5171⟩,⟨⟨Z1095,Z7502,Z1095,Z1095⟩,(R u37 Z2285 37),Z3271,(R (R Z6793 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z6857,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1141,(R (R Z7568 u21 21) u85 85),Z1141,Z1141⟩,(R Z2354 u38 38),(R Z3316 u120 120)⟩,⟨⟨(R u91 Z550 91),(R (R Z7020 u44 44) u108 108),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),Z7693,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2537 u97 97),Z3756⟩,⟨⟨Z729,Z7319,Z729,Z729⟩,(R u91 Z1598 91),Z2753,(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R Z933 u66 66),(R (R Z7418 u21 21) u85 85),(R Z933 u66 66),(R Z933 u66 66)⟩,(R u37 Z1962 37),(R u121 Z3137 121),Z5432⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u36 36),Z6917,(R (R (R Z166 u3 3) u8 8) u36 36),(R (R (R Z166 u3 3) u8 8) u36 36)⟩,⟨(R Z1196 u85 85),(R (R Z7593 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2406,Z3441⟩,⟨⟨Z608,Z7076,Z608,Z608⟩,⟨Z1489,Z7728,Z1489,Z1489⟩,Z2585,Z3861⟩,⟨⟨Z766,Z7338,Z766,Z766⟩,Z1644,Z2819,(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z989,(R (R Z7461 u44 44) u108 108),Z989,Z989⟩,(R u121 Z2100 121),Z3193,Z5737⟩⟩,⟨⟨⟨Z343,Z6953,Z343,Z343⟩,⟨(R Z1248 u72 72),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2437,Z3570⟩,⟨⟨Z679,Z7119,Z679,Z679⟩,⟨Z1518,(R (R Z7776 u44 44) u108 108),Z1518,Z1518⟩,Z2630,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),Z7360,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u100 Z1752 100),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z5065⟩,⟨⟨Z1029,Z7483,Z1029,Z1029⟩,Z2170,Z3245,(R (R Z5871 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 Z495 74),Z6988,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R Z1355 u89 89),(R (R Z7653 u44 44) u108 108),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2475,Z3651⟩,⟨⟨(R u74 Z708 74),Z7161,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1552,(R (R Z7819 u44 44) u108 108),Z1552,Z1552⟩,(R (R Z2673 u36 36) u56 56),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z7385,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u100 Z1863 100),(R u121 Z2982 121),(R (R Z5188 u56 56) u120 120)⟩,⟨⟨Z1109,Z7512,Z1109,Z1109⟩,(R u101 Z2310 101),Z3280,(R (R Z6806 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z6862,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1148,(R (R Z7574 u21 21) u85 85),Z1148,Z1148⟩,Z2371,Z3353⟩,⟨⟨Z560,Z7024,Z560,Z560⟩,⟨(R u91 Z1425 91),(R (R Z7705 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2560,Z3799⟩,⟨⟨Z739,(R (R Z7323 u21 21) u85 85),Z739,Z739⟩,Z1621,(R (R Z2777 u38 38) u56 56),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u27 Z941 27),Z7428,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1973 37),(R u121 Z3144 121),(R (R Z5460 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z6924,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1201,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z1201,Z1201⟩,Z2414,Z3470⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z7095 u21 21) u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7751 u44 44) u108 108),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2590,Z3875⟩,⟨⟨Z772,(R (R Z7346 u44 44) u108 108),Z772,Z772⟩,Z1649,Z2850,(R (R Z4886 u8 8) u72 72)⟩,⟨⟨Z1008,Z7466,Z1008,Z1008⟩,(R Z2112 u97 97),Z3200,(R (R Z5811 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z6963 u21 21) u85 85),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7621 u21 21) u85 85),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,Z2444,Z3589⟩,⟨⟨Z686,(R (R Z7130 u44 44) u108 108),Z686,Z686⟩,⟨Z1527,(R (R Z7798 u44 44) u108 108),Z1527,Z1527⟩,(R Z2641 u123 123),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z809,Z7371,Z809,Z809⟩,(R (R (R Z1788 u3 3) u33 33) u36 36),(R u57 Z2953 57),(R (R Z5084 u56 56) u120 120)⟩,⟨⟨Z1033,(R (R Z7492 u21 21) u85 85),Z1033,Z1033⟩,Z2214,(R Z3258 u123 123),(R (R Z6766 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u74 Z504 74),Z6999,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1381 91),(R (R Z7668 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2482 u108 108),Z3690⟩,⟨⟨Z712,Z7296,Z712,Z712⟩,⟨(R u27 Z1565 27),(R (R Z7823 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u100 Z2687 100),(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z910,Z7390,Z910,Z910⟩,(R (R u100 Z1868 100) u108 108),(R (R Z3075 u44 44) u59 59),(R (R Z5308 u56 56) u120 120)⟩,⟨⟨Z1113,Z7526,Z1113,Z1113⟩,(R u101 Z2317 101),Z3291,(R (R Z6812 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z6870,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1180,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z1180,Z1180⟩,(R Z2379 u102 102),Z3380⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z7033,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1429 91),(R (R Z7715 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2573,Z3816⟩,⟨⟨Z755,(R (R Z7328 u21 21) u85 85),Z755,Z755⟩,Z1629,Z2788,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),Z7439,(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3158,(R (R Z5490 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),(R (R Z6933 u21 21) u85 85),(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7609 u21 21) u85 85),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2421,Z3512⟩,⟨⟨(R Z666 u69 69),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1504,Z7756,Z1504,Z1504⟩,Z2600,Z3886⟩,⟨⟨Z777,Z7350,Z777,Z777⟩,Z1653,(R Z2858 u103 103),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z1018,(R (R Z7470 u44 44) u108 108),Z1018,Z1018⟩,(R (R Z2141 u10 10) u44 44),Z3207,Z5851⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6967 u21 21) u85 85),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z7631 u21 21) u85 85),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2451,Z3613⟩,⟨⟨Z699,Z7150,Z699,Z699⟩,⟨Z1537,Z7803,Z1537,Z1537⟩,(R Z2646 u123 123),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z7376,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u100 Z1845 100),(R u121 Z2974 121),Z5145⟩,⟨⟨Z1038,(R (R Z7496 u21 21) u85 85),Z1038,Z1038⟩,(R (R Z2221 u108 108) u123 123),Z3265,Z6773⟩⟩,⟨⟨⟨(R u74 (R Z510 u66 66) 74),Z7011,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7672 u44 44) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2486 u108 108),Z3696⟩,⟨⟨(R u74 Z716 74),Z7303,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1584 91),(R (R Z7828 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2695 u120 120),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z916,Z7396,Z916,Z916⟩,(R u37 Z1880 37),(R Z3100 u123 123),(R (R Z5399 u56 56) u120 120)⟩,⟨⟨Z1133,Z7543,Z1133,Z1133⟩,Z2329,Z3300,Z6823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z6839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1138,(R (R Z7551 u44 44) u108 108),Z1138,Z1138⟩,(R Z2350 u38 38),(R Z3312 u120 120)⟩,⟨⟨(R u91 Z544 91),(R (R Z7017 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1401 27),Z7688,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2523 121),Z3746⟩,⟨⟨Z726,Z7311,Z726,Z726⟩,⟨(R u91 Z1592 91),Z7844,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u101 Z2734 101),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨Z927,Z7410,Z927,Z927⟩,(R u37 Z1959 37),(R u57 Z3118 57),(R (R Z5412 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6888 u21 21) u85 85),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z1193,Z1193⟩,Z2389,Z3390⟩,⟨⟨(R u74 Z602 74),Z7071,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1470 u25 25),Z7722,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2580,Z3854⟩,⟨⟨Z763,Z7333,Z763,Z763⟩,Z1641,(R Z2804 u102 102),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),(R (R Z7446 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u57 Z2067 57),Z3180,(R (R Z5703 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z6942,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1229,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z1229,Z1229⟩,(R Z2433 u103 103),Z3551⟩,⟨⟨Z673,(R (R Z7105 u21 21) u85 85),Z673,Z673⟩,⟨Z1511,Z7763,Z1511,Z1511⟩,Z2621,(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),Z7357,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1658,(R u121 Z2939 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z1026,Z7476,Z1026,Z1026⟩,(R u74 Z2161 74),(R Z3233 u59 59),(R (R Z5864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 Z489 74),Z6982,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1351,Z7648,Z1351,Z1351⟩,Z2469,Z3639⟩,⟨⟨Z705,(R (R Z7156 u44 44) u108 108),Z705,Z705⟩,⟨Z1546,Z7812,Z1546,Z1546⟩,Z2662,(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),(R (R Z7381 u44 44) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u100 Z1856 100),(R u121 Z2979 121),Z5177⟩,⟨⟨Z1106,(R (R Z7505 u44 44) u108 108),Z1106,Z1106⟩,(R u37 Z2291 37),Z3274,Z6795⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z6858,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1143 u85 85),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2355 u38 38),Z3326⟩,⟨⟨(R u91 Z554 91),(R (R Z7021 u44 44) u108 108),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),Z7695,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2541,Z3757⟩,⟨⟨Z732,(R (R Z7320 u21 21) u85 85),Z732,Z732⟩,Z1603,Z2762,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R Z934 u66 66),(R (R Z7419 u21 21) u85 85),(R Z934 u66 66),(R Z934 u66 66)⟩,(R u37 Z1969 37),(R u121 Z3138 121),Z5441⟩⟩,⟨⟨⟨Z175,(R (R Z6919 u21 21) u85 85),Z175,Z175⟩,⟨(R Z1197 u85 85),(R (R Z7594 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2409,Z3443⟩,⟨⟨(R Z616 u108 108),Z7083,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7735,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2586,Z3862⟩,⟨⟨Z768,Z7340,Z768,Z768⟩,Z1646,Z2824,(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z1001,Z7463,Z1001,Z1001⟩,(R u121 Z2102 121),Z3195,(R (R Z5747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z6959 u21 21) u85 85),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1249 u120 120),(R (R Z7618 u21 21) u85 85),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2438,Z3572⟩,⟨⟨Z680,(R (R Z7121 u44 44) u108 108),Z680,Z680⟩,⟨Z1522,(R (R Z7777 u44 44) u108 108),Z1522,Z1522⟩,Z2632,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z804,(R (R Z7363 u44 44) u108 108),Z804,Z804⟩,(R (R (R Z1763 u66 66) u97 97) u102 102),(R u57 Z2947 57),Z5066⟩,⟨⟨Z1030,(R (R Z7489 u21 21) u85 85),Z1030,Z1030⟩,(R (R Z2193 u44 44) u59 59),Z3246,Z6719⟩⟩,⟨⟨⟨(R u74 Z497 74),Z6992,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7656,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2476,Z3661⟩,⟨⟨(R u74 Z709 74),Z7167,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1554 27),(R (R Z7820 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u100 Z2676 100),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z883,Z7386,Z883,Z883⟩,(R (R u100 Z1865 100) u108 108),Z3052,(R (R Z5189 u56 56) u120 120)⟩,⟨⟨Z1110,Z7522,Z1110,Z1110⟩,(R u101 Z2311 101),Z3283,(R (R Z6808 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z6863 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R (R Z7575 u21 21) u85 85),Z1154,Z1154⟩,Z2374,Z3373⟩,⟨⟨Z565,Z7029,Z565,Z565⟩,⟨(R u91 Z1426 91),(R (R Z7712 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2563,Z3810⟩,⟨⟨Z751,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z751,Z751⟩,Z1622,(R (R Z2779 u38 38) u56 56),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z7429,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1974 37),(R u121 Z3149 121),Z5462⟩⟩,⟨⟨⟨Z247,Z6926,Z247,Z247⟩,⟨Z1202,(R (R Z7606 u21 21) u85 85),Z1202,Z1202⟩,Z2415,Z3472⟩,⟨⟨Z645,(R (R Z7096 u21 21) u85 85),Z645,Z645⟩,⟨Z1500,(R (R Z7752 u44 44) u108 108),Z1500,Z1500⟩,Z2591,Z3879⟩,⟨⟨Z773,Z7347,Z773,Z773⟩,Z1650,(R (R Z2853 u103 103) u120 120),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z1011,Z7467,Z1011,Z1011⟩,Z2117,Z3201,(R (R Z5812 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7622 u21 21) u85 85),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,Z2445,Z3596⟩,⟨⟨Z687,(R (R Z7145 u44 44) u108 108),Z687,Z687⟩,⟨Z1531,(R (R Z7800 u44 44) u108 108),Z1531,Z1531⟩,(R Z2642 u123 123),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z813,Z7372,Z813,Z813⟩,(R u100 Z1799 100),(R u57 Z2954 57),(R (R Z5111 u56 56) u120 120)⟩,⟨⟨Z1034,(R (R Z7493 u21 21) u85 85),Z1034,Z1034⟩,(R (R Z2217 u108 108) u123 123),(R Z3259 u123 123),Z6768⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),Z7000,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1387 91),(R (R Z7669 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2483 u108 108),Z3691⟩,⟨⟨Z713,Z7299,Z713,Z713⟩,⟨(R u27 Z1566 27),(R (R Z7824 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2688,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z911,Z7392,Z911,Z911⟩,(R (R u100 Z1869 100) u108 108),(R (R Z3076 u44 44) u59 59),Z5366⟩,⟨⟨Z1114,Z7529,Z1114,Z1114⟩,(R u101 Z2320 101),Z3293,(R (R Z6814 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z6876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1181,(R (R Z7582 u21 21) u85 85),Z1181,Z1181⟩,(R Z2380 u102 102),Z3382⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z7055 u21 21) u85 85),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1430 91),(R (R Z7717 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2574,Z3817⟩,⟨⟨Z757,(R (R Z7329 u21 21) u85 85),Z757,Z757⟩,Z1634,Z2797,(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u91 Z971 91),Z7440,(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3172,(R (R Z5503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),Z6935,(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7610 u21 21) u85 85),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2424,Z3539⟩,⟨⟨(R Z668 u69 69),(R (R Z7101 u21 21) u85 85),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1505,Z7758,Z1505,Z1505⟩,Z2604,Z3888⟩,⟨⟨Z781,Z7351,Z781,Z781⟩,Z1654,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1019,(R (R Z7471 u44 44) u108 108),Z1019,Z1019⟩,Z2148,Z3208,Z5852⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z6968 u21 21) u85 85),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R (R Z7636 u44 44) u108 108),Z1344,Z1344⟩,Z2455,Z3615⟩,⟨⟨Z700,Z7151,Z700,Z700⟩,⟨Z1538,Z7805,Z1538,Z1538⟩,Z2647,(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),(R (R Z7377 u44 44) u108 108),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u100 Z1847 100),(R u121 Z2975 121),Z5146⟩,⟨⟨Z1039,(R (R Z7497 u21 21) u85 85),Z1039,Z1039⟩,Z2276,Z3267,Z6777⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z7013,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1395 27),Z7673,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2487 u108 108),Z3708⟩,⟨⟨Z717,Z7304,Z717,Z717⟩,⟨(R u91 Z1585 91),Z7834,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2700,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z918,Z7400,Z918,Z918⟩,(R u37 Z1885 37),(R (R Z3101 u108 108) u123 123),Z5401⟩,⟨⟨Z1134,(R (R Z7546 u44 44) u108 108),Z1134,Z1134⟩,Z2341,Z3303,Z6825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R Z6849 u44 44) u108 108),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1139,Z7552,Z1139,Z1139⟩,(R Z2351 u38 38),(R Z3314 u120 120)⟩,⟨⟨(R u91 Z546 91),(R (R Z7018 u44 44) u108 108),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1403 27),(R (R Z7690 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2529 121),Z3749⟩,⟨⟨Z727,(R (R Z7313 u44 44) u108 108),Z727,Z727⟩,⟨(R u91 Z1596 91),Z7846,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2738 101),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R Z930 u66 66),(R (R Z7413 u21 21) u85 85),(R Z930 u66 66),(R Z930 u66 66)⟩,(R u37 Z1960 37),(R u121 Z3132 121),(R (R Z5413 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,Z6893,Z139,Z139⟩,⟨Z1194,(R (R Z7591 u21 21) u85 85),Z1194,Z1194⟩,Z2392,Z3432⟩,⟨⟨(R u74 Z603 74),Z7074,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1476,Z7725,Z1476,Z1476⟩,Z2583,Z3858⟩,⟨⟨Z764,(R (R Z7336 u44 44) u108 108),Z764,Z764⟩,Z1642,(R (R Z2805 u102 102) u120 120),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u91 Z982 91),Z7447,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u121 Z2093 121),Z3186,(R (R Z5734 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z6951,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1232,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z1232,Z1232⟩,(R Z2434 u103 103),Z3563⟩,⟨⟨Z674,(R (R Z7111 u44 44) u108 108),Z674,Z674⟩,⟨Z1513,Z7765,Z1513,Z1513⟩,Z2626,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R Z801 u8 8),Z7358,(R Z801 u8 8),(R Z801 u8 8)⟩,Z1712,(R u121 Z2940 121),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z1027,Z7478,Z1027,Z1027⟩,(R u74 Z2163 74),(R Z3234 u59 59),(R (R Z5869 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 Z491 74),Z6986,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1352 74),Z7649,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2470,Z3642⟩,⟨⟨Z706,Z7159,Z706,Z706⟩,⟨Z1547,Z7816,Z1547,Z1547⟩,(R (R Z2670 u36 36) u56 56),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z7383,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u100 Z1857 100),(R u121 Z2980 121),(R (R Z5183 u56 56) u120 120)⟩,⟨⟨Z1107,Z7506,Z1107,Z1107⟩,(R u101 Z2304 101),Z3276,(R (R Z6799 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z6860,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1144 u85 85),(R (R Z7572 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2356,Z3339⟩,⟨⟨(R u91 Z555 91),Z7022,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),(R (R Z7698 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2553,Z3776⟩,⟨⟨Z733,(R (R Z7321 u21 21) u85 85),Z733,Z733⟩,Z1606,(R (R Z2774 u38 38) u56 56),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R Z935 u66 66),(R (R Z7422 u21 21) u85 85),(R Z935 u66 66),(R Z935 u66 66)⟩,(R u37 Z1970 37),(R u121 Z3142 121),Z5443⟩⟩,⟨⟨⟨(R u100 Z176 100),Z6921,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1198 u85 85),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2411,Z3446⟩,⟨⟨Z618,(R (R Z7088 u44 44) u108 108),Z618,Z618⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7748 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2587,Z3866⟩,⟨⟨Z770,Z7341,Z770,Z770⟩,Z1647,Z2843,(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z1002,Z7464,Z1002,Z1002⟩,(R u121 Z2106 121),Z3198,(R (R Z5748 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z6960 u21 21) u85 85),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7619 u21 21) u85 85),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,Z2439,Z3575⟩,⟨⟨Z681,Z7122,Z681,Z681⟩,⟨Z1524,(R (R Z7778 u44 44) u108 108),Z1524,Z1524⟩,Z2636,(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z806,Z7364,Z806,Z806⟩,Z1765,(R u57 Z2949 57),(R (R Z5069 u56 56) u120 120)⟩,⟨⟨Z1031,(R (R Z7490 u21 21) u85 85),Z1031,Z1031⟩,Z2207,Z3252,Z6723⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R Z6994 u44 44) u108 108),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1379 91),(R (R Z7660 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2477,Z3663⟩,⟨⟨(R u74 Z710 74),Z7168,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1559 27),(R (R Z7821 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2677,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨Z896,Z7388,Z896,Z896⟩,(R (R u100 Z1866 100) u108 108),(R (R Z3073 u44 44) u59 59),(R (R Z5281 u56 56) u120 120)⟩,⟨⟨Z1111,(R (R Z7524 u44 44) u108 108),Z1111,Z1111⟩,(R u101 Z2313 101),(R Z3286 u56 56),(R (R Z6810 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z6864 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R (R Z7578 u21 21) u85 85),Z1158,Z1158⟩,(R Z2376 u102 102),Z3376⟩,⟨⟨Z570,Z7030,Z570,Z570⟩,⟨(R u91 Z1427 91),(R (R Z7713 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2568,Z3811⟩,⟨⟨Z752,(R (R Z7326 u21 21) u85 85),Z752,Z752⟩,Z1626,Z2784,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R (R Z7437 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2011,(R u121 Z3150 121),(R (R Z5477 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z6927,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1212,(R (R Z7607 u21 21) u85 85),Z1212,Z1212⟩,Z2418,Z3475⟩,⟨⟨Z648,(R (R Z7097 u21 21) u85 85),Z648,Z648⟩,⟨Z1501,Z7754,Z1501,Z1501⟩,Z2593,Z3880⟩,⟨⟨Z774,Z7348,Z774,Z774⟩,Z1651,(R (R Z2855 u103 103) u120 120),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z1013,(R (R Z7468 u44 44) u108 108),Z1013,Z1013⟩,Z2122,Z3204,(R (R Z5813 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6965 u21 21) u85 85),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1307,(R (R Z7623 u21 21) u85 85),Z1307,Z1307⟩,Z2449,Z3602⟩,⟨⟨Z691,Z7147,Z691,Z691⟩,⟨Z1533,(R (R Z7801 u44 44) u108 108),Z1533,Z1533⟩,(R Z2644 u123 123),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z815,Z7374,Z815,Z815⟩,(R u100 Z1801 100),(R u57 Z2955 57),(R (R Z5134 u56 56) u120 120)⟩,⟨⟨Z1035,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z1035,Z1035⟩,(R (R Z2219 u108 108) u123 123),(R Z3260 u123 123),Z6771⟩⟩,⟨⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z7002 u44 44) u108 108),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1388 91),(R (R Z7670 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2484 u108 108),Z3692⟩,⟨⟨(R u74 Z714 74),(R (R Z7300 u44 44) u108 108),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1570 27),(R (R Z7826 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u100 Z2689 100),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z913,Z7393,Z913,Z913⟩,(R (R u100 Z1870 100) u108 108),Z3096,(R (R Z5369 u56 56) u120 120)⟩,⟨⟨Z1115,(R (R Z7532 u44 44) u108 108),Z1115,Z1115⟩,(R u101 Z2322 101),Z3294,(R (R Z6815 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z6878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1182,(R (R Z7584 u21 21) u85 85),Z1182,Z1182⟩,(R Z2381 u102 102),Z3384⟩,⟨⟨(R u74 Z592 74),Z7057,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1446,Z7718,Z1446,Z1446⟩,Z2577,Z3823⟩,⟨⟨Z758,(R (R Z7330 u21 21) u85 85),Z758,Z758⟩,Z1635,(R (R Z2800 u102 102) u120 120),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z7441,(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3173,(R (R Z5594 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6938,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z7611 u21 21) u85 85),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R Z2429 u103 103),Z3545⟩,⟨⟨(R Z669 u69 69),(R (R Z7102 u21 21) u85 85),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1507,Z7759,Z1507,Z1507⟩,Z2606,Z3891⟩,⟨⟨Z783,Z7353,Z783,Z783⟩,Z1655,(R u121 Z2931 121),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1021,(R (R Z7472 u44 44) u108 108),Z1021,Z1021⟩,(R u74 Z2150 74),Z3209,(R (R Z5853 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z6969 u21 21) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u74 Z1345 74),Z7643,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2463,Z3616⟩,⟨⟨(R u74 Z702 74),(R (R Z7152 u44 44) u108 108),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1539,Z7807,Z1539,Z1539⟩,Z2649,(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z7378 u44 44) u108 108),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u100 Z1848 100),(R u121 Z2976 121),Z5147⟩,⟨⟨Z1040,(R (R Z7498 u21 21) u85 85),Z1040,Z1040⟩,(R u37 Z2278 37),Z3268,Z6785⟩⟩,⟨⟨⟨(R u27 Z518 27),Z7014,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),Z7674,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u57 Z2490 57),Z3718⟩,⟨⟨Z721,Z7308,Z721,Z721⟩,⟨(R u91 Z1586 91),Z7835,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2703 37),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z920,Z7401,Z920,Z920⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z3102 u108 108) u123 123),Z5402⟩,⟨⟨Z1135,(R (R Z7547 u44 44) u108 108),Z1135,Z1135⟩,Z2342,Z3306,(R (R Z6832 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17646 ok17646)
