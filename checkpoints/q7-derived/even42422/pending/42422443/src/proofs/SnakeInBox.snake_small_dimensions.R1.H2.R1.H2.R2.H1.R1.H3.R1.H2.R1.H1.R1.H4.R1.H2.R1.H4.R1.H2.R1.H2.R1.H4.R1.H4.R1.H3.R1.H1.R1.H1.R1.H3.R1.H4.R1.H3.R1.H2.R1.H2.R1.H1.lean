import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s38496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 1153030367264899108) (lf 57349)) (node (lf 29140078370853) (lf 711654513232298008) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 122057803939852) (lf 12819325103) (lf 12819325103)) (node (lf 16712081637) (lf 120960238452748) (lf 16712081637) (lf 16712081637))) (node (node (lf 95667176464518) (lf 3506497) (lf 120960239321180) (lf 95667176464518)) (node (lf 59927477723149) (lf 9298194924635115274264) (lf 59927477723149) (lf 59927477723149)) (node (lf 16107962577) (lf 738678307805233184) (lf 16107962577) (lf 16107962577)) (node (lf 1144046262788374758) (lf 8781496933888400261134) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2214797335) (lf 3408255) (lf 2214797335) (lf 2214797335)) (node (lf 8855234388183685070992) (lf 9150359772062875484200) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16846135515) (lf 135802975125564) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 990900779605524500) (lf 974951) (lf 974951))) (node (node (lf 105014166282395) (lf 92369446895656) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622825) (lf 9150422829054728552500) (lf 16711622825) (lf 16711622825)) (node (lf 6510338081) (lf 999877188910170124) (lf 6510338081) (lf 6510338081)) (node (lf 141304358756543) (lf 6493992592248802672672) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335431) (lf 3326229) (lf 891816092124020784) (lf 1335431)) (node (lf 8412526040113556504708) (lf 7822131139562495524888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 108863664799758) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726115) (lf 6051198666989325418510) (lf 15906726115) (lf 15906726115))) (node (node (lf 5570207763) (lf 3211615) (lf 1062970472298020956) (lf 5570207763)) (node (lf 61027123601455) (lf 1008898685977493544) (lf 61027123601455) (lf 61027123601455)) (node (lf 6241820693) (lf 999887084515123232) (lf 6241820693) (lf 6241820693)) (node (lf 16175194289) (lf 9445723835731228196878) (lf 16175194289) (lf 16175194289))) (node (node (lf 10404224882845061103626) (lf 1008889885857701912) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 33538661720085) (lf 8265006128515753967656) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890978005) (lf 1153024867290767420) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 8781713109969049321492) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104918) (lf 864777999537930270) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 141302345375905) (lf 792718200033984524) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023743073) (lf 9445525687243228184608) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 319495) (lf 3457321) (lf 1071971072335527984) (lf 319495)) (node (lf 3825541157) (lf 9371702677753190219800) (lf 3825541157) (lf 3825541157)) (node (lf 9445602264933595545776) (lf 1112519959374577678) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13429788191944845590572) (lf 8781343811501069385742) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10182981059645284720644) (lf 3244397) (lf 9445804944504986124382) (lf 10182981059645284720644)) (node (lf 12819226767) (lf 864793393506025530) (lf 12819226767) (lf 12819226767)) (node (lf 1108003719927611542) (lf 135803646017572) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056437) (lf 6493974571253223391252) (lf 2056437) (lf 2056437))) (node (node (lf 121506840682651) (lf 1134999473395925003) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515699) (lf 9372026945722454507560) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 120960238674012) (lf 53332690001951) (lf 53332690001951)) (node (lf 68726792364093) (lf 6936768489915630878746) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357598865) (lf 864785696119324716) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557187741) (lf 9150666042126304673878) (lf 106115557187741) (lf 106115557187741)) (node (lf 64328745918501) (lf 1071944679626637324) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304359002353) (lf 1062963872007028768) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1206988890263601156) (lf 3408183) (lf 1071965575582695484) (lf 1206988890263601156)) (node (lf 15772115119) (lf 8855301930079440338968) (lf 15772115119) (lf 15772115119)) (node (lf 15436669062) (lf 1112519959777230868) (lf 15436669062) (lf 15436669062)) (node (lf 69826572574799) (lf 8707601871202370748430) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 1144046257217454192) (lf 62126769446953) (lf 62126769446953)) (node (lf 991317) (lf 114361223217200) (lf 991317) (lf 991317)) (node (lf 8389566549) (lf 8781388850795878055956) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121435) (lf 756688309945958424) (lf 34636831121435) (lf 34636831121435)) (node (lf 4362543157) (lf 9150539918246993887276) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 1153042462899437660) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664395965) (lf 1071965573300994074) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8264866511433774596240) (lf 1117009265485086804) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9298023808194401697948) (lf 135800021008396) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 1062946276330831884) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700960) (lf 8191147092427720228900) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 1071971071530221604) (lf 155655)) (node (lf 88253503491431971867082756) (lf 810733705034629144) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 135805658841100) (lf 17114325167) (lf 17114325167)) (node (lf 136355549855972) (lf 140751448047628) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 114909770817679) (lf 3195211) (lf 140751448621184) (lf 114909770817679)) (node (lf 12684992677) (lf 9372026936926361485336) (lf 12684992677) (lf 12684992677)) (node (lf 131956429430928) (lf 792721503333777440) (lf 131956429430928) (lf 131956429430928)) (node (lf 1144045712696983726) (lf 999907978457628686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 204821) (lf 3342721) (lf 204821) (lf 204821)) (node (lf 434227) (lf 6862999535715749363752) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 135803646214204) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 1153030366191157268) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282383) (lf 102265051545658) (lf 105014166282383) (lf 105014166282383)) (node (lf 11584834534455804051482) (lf 9298023803242437673012) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 70925010313249) (lf 720657306387382284) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099734106302) (lf 8117306070738196004896) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 106501) (lf 3277083) (lf 8707709976285125509168) (lf 106501)) (node (lf 6912548903) (lf 9150296712871999160344) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 114358739722254) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846282987) (lf 8117234003248553295886) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3514795) (lf 1071978771064406110) (lf 10403111059)) (node (lf 11142328850567662002214) (lf 1144006674798854184) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 1112518861070893088) (lf 16443482325) (lf 16443482325)) (node (lf 17248952557) (lf 8781713106670514438158) (lf 17248952557) (lf 17248952557))) (node (node (lf 85232590957989897410068490) (lf 105563585798208) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916265447573) (lf 7896161319033439420456) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709890928797) (lf 13960265847) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 6936696432321592819738) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342749209) (lf 1080950781652107294) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504365) (lf 9298239982621621616704) (lf 33539064504365) (lf 33539064504365)) (node (lf 9445746397716005126304) (lf 999883785980035084) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70926889590881) (lf 8191201133424225517600) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 8781641067768174051376) (lf 11208351879)) (node (lf 11342766245) (lf 8855211858086892765208) (lf 11342766245) (lf 11342766245)) (node (lf 9445602263833815416992) (lf 806232304161914900) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104396091621) (lf 936836692953006094) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670547) (lf 3162479) (lf 117108525670547) (lf 117108525670547)) (node (lf 131404458745999) (lf 1135012669683630144) (lf 131404458745999) (lf 131404458745999)) (node (lf 712789) (lf 1112510065246175268) (lf 712789) (lf 712789)) (node (lf 2023635) (lf 8117288049742616723476) (lf 2023635) (lf 2023635))) (node (node (lf 103914654638229) (lf 1116987273641484332) (lf 103914654638229) (lf 103914654638229)) (node (lf 2023609) (lf 8264925065921484406828) (lf 2023609) (lf 2023609)) (node (lf 69825364451415) (lf 122059750301790) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304224768221) (lf 8191147086930162090010) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123708011454623) (lf 1144008873016803372) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399599773) (lf 9372026976508780085344) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676963) (lf 108862657298444) (lf 15906676963) (lf 15906676963)) (node (lf 141304358904001) (lf 8707854082677108604960) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 43432789794823) (lf 3522871) (lf 1062963873886076988) (lf 43432789794823)) (node (lf 128655344107682) (lf 8265096191712208519192) (lf 128655344107682) (lf 128655344107682)) (node (lf 745551) (lf 806234503587856410) (lf 745551) (lf 745551)) (node (lf 69826438094895) (lf 891809492772454414) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671562903) (lf 3375481) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333661736) (lf 8264898036627138740254) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 794649) (lf 999897535378866224) (lf 794649) (lf 794649)) (node (lf 16980582645) (lf 8117360107336654782484) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121423) (lf 837753103238774808) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362543145) (lf 9298167914032467279916) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612319) (lf 1112519965682810988) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345000124) (lf 1062963871604375578) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8265006124671490523280) (lf 1080987065535823968) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362592315) (lf 135800692178956) (lf 4362592315) (lf 4362592315)) (node (lf 15504007367) (lf 114361826246668) (lf 15504007367) (lf 15504007367)) (node (lf 9482770504547611443392) (lf 891816091318714404) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 8781641061171104284708) (lf 286739)) (node (lf 88255274414894044227608580) (lf 1008892088639291416) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862583841) (lf 806225706689396750) (lf 70922862583841) (lf 70922862583841)) (node (lf 136355549855912) (lf 1153042459476590604) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 114359947894926) (lf 3227993) (lf 1153042464174506076) (lf 114359947894926)) (node (lf 130304007577765) (lf 963857192145567774) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 114359947124768) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202545) (lf 990906276761010190) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 101715631349909) (lf 92368640958504) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482931) (lf 9297969753449839362088) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 999902483382517820) (lf 1810525) (lf 1810525)) (node (lf 16712114361) (lf 1071971070456479764) (lf 16712114361) (lf 16712114361))) (node (node (lf 122606218076311) (lf 131951865495664) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819341499) (lf 9371954894725486215220) (lf 12819341499) (lf 12819341499)) (node (lf 141302345490653) (lf 114359141564428) (lf 141302345490653) (lf 141302345490653)) (node (lf 2105473) (lf 9445471644047699640352) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3244321) (lf 990900781484572720) (lf 2483134469)) (node (lf 11745419427) (lf 6862945483724127797272) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 990869991333789710) (lf 106115557105825) (lf 106115557105825)) (node (lf 1941613) (lf 9445399576558056931342) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3391845) (lf 1153052360450244718) (lf 1220629)) (node (lf 11879702671) (lf 864785696924631084) (lf 11879702671) (lf 11879702671)) (node (lf 1098999269653364884) (lf 1153057305031344160) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057660081) (lf 6051225691885624573972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073901723) (lf 139648446742595) (lf 120409073901723) (lf 120409073901723)) (node (lf 6936804533563976614036) (lf 9371900844932887904296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008927827197329564) (lf 129755661099116) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2072701) (lf 8191075029336124031002) (lf 2072701) (lf 2072701))) (node (node (lf 1297071879269629976) (lf 774711504548495400) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 68723839311925) (lf 9372081002112122585152) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778806307) (lf 738678302235164684) (lf 6778806307) (lf 6778806307)) (node (lf 70926889394241) (lf 114362498154528) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2751668231) (lf 3309873) (lf 9445732861622180626480) (lf 2751668231)) (node (lf 12416524453) (lf 8855220865286147522584) (lf 12416524453) (lf 12416524453)) (node (lf 1867988) (lf 806241100255068180) (lf 1867988) (lf 1867988)) (node (lf 1080994218402152620) (lf 8781370833098833657870) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117110136316053) (lf 3309935) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622125) (lf 1080981568782991446) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120967255) (lf 1062947929356861476) (lf 8120967255) (lf 8120967255)) (node (lf 1859795) (lf 9445453623052120358932) (lf 1859795) (lf 1859795))) (node (node (lf 846764701413228692) (lf 1080969471201927232) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564839) (lf 7084387488397454164012) (lf 1564839) (lf 1564839)) (node (lf 69825364353055) (lf 129756331696236) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304224719085) (lf 891816090647625754) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677893777) (lf 1080966174814896186) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557073053) (lf 9298276037806919712880) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 1062939679260966924) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751809) (lf 8781650066171335786528) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9961593105863866925062) (lf 3522875) (lf 8707854098070271393852) (lf 9961593105863866925062)) (node (lf 26941055082509) (lf 8855401009271242670104) (lf 26941055082509) (lf 26941055082509)) (node (lf 876635) (lf 114359545028634) (lf 876635) (lf 876635)) (node (lf 110621361578709332567638062) (lf 8707655914397899292686) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783057) (lf 9371720695450234617886) (lf 106114751783057) (lf 106114751783057)) (node (lf 1794139) (lf 1112518862144634928) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 9445525680646158417940) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636696870927) (lf 1008889889079164952) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953526453) (lf 9372062976718496792620) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621479582) (lf 693632409685573644) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 2089087) (lf 8781641055673546145818) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 1080989264559079524) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 13289021452) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 1071960072789655564) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 8707709969688055742500) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 9445732855025110859812) (lf 1106053)) (node (lf 6641602578041397330052) (lf 1134992878205894680) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35737953509409) (lf 720654013691068430) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315742819) (lf 1071986461069115404) (lf 7315742819) (lf 7315742819))) (node (node (lf 114361021759633) (lf 3277149) (lf 1071986466974711916) (lf 114361021759633)) (node (lf 1433647) (lf 774711505353801768) (lf 1433647) (lf 1433647)) (node (lf 6241820755) (lf 990879885126164512) (lf 6241820755) (lf 6241820755)) (node (lf 132507192107217) (lf 1153035863346642958) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101165338640532) (lf 131951059927107) (lf 101165338640532) (lf 101165338640532)) (node (lf 1482805) (lf 9150422822457658785832) (lf 1482805) (lf 1482805)) (node (lf 1567305453124927572) (lf 1112518862949941308) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 8389615675) (lf 9445723839029763080212) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 774706006990356510) (lf 122606218043535) (lf 122606218043535)) (node (lf 138001394393243) (lf 9371909865326282195008) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345490593) (lf 1071938082556772364) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841345) (lf 8117360113933724549152) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1351813) (lf 3227941) (lf 1153030368070205488) (lf 1351813)) (node (lf 1384489) (lf 8264898033328603856920) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 999877190588547086) (lf 141300197695665) (lf 141300197695665)) (node (lf 68726792429613) (lf 891797398144368654) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182981044251920580612) (lf 3457383) (lf 8781713149551467921500) (lf 10182981044251920580612)) (node (lf 131404458762415) (lf 1080959578550435886) (lf 131404458762415) (lf 131404458762415)) (node (lf 118211661586583) (lf 135802974928932) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419117745) (lf 8191048004439824875540) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 981886983818403986) (lf 864783491928686632) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9002857884217955877012) (lf 9150593959243499175976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 140750777376896) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 6493992588950267789338) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1297089473536073752) (lf 1116985076229275688) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 11658900736126696767532) (lf 9150593983432754987092) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15772475619) (lf 114359946969100) (lf 15772475619) (lf 15772475619)) (node (lf 70926084087873) (lf 1071965573703647264) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 106507) (lf 3424565) (lf 114362498383932) (lf 106507)) (node (lf 12550791341) (lf 7084387477402337886232) (lf 12550791341) (lf 12550791341)) (node (lf 15302557828) (lf 135803645886484) (lf 15302557828) (lf 15302557828)) (node (lf 1957999) (lf 891802895702589454) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 3482023) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446959) (lf 1135030261869674592) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120885273) (lf 846775148047990832) (lf 8120885273) (lf 8120885273)) (node (lf 2007157) (lf 936838892378947604) (lf 2007157) (lf 2007157))) (node (node (lf 990895282853224596) (lf 1144046255204073539) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 2023591) (lf 9298023798844391161900) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424395685918) (lf 140751448465536) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224653501) (lf 114362498105370) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123705863905425) (lf 1116998270368809024) (lf 123705863905425) (lf 123705863905425)) (node (lf 139100905971869) (lf 98415820259340) (lf 139100905971869) (lf 139100905971869)) (node (lf 1876133) (lf 108863462703116) (lf 1876133) (lf 1876133)) (node (lf 141303956250849) (lf 6936768495413189017636) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 96216999387271) (lf 3350935) (lf 8781650081564498575420) (lf 96216999387271)) (node (lf 59926672416781) (lf 8855446045267516456984) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 1062947928685772826) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 936852086116024334) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766673) (lf 6862963506918730334248) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869851) (lf 1153057306105086000) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 8707709960891962720276) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550798358) (lf 1116976280136253464) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526441) (lf 9298167915131978907694) (lf 12953526441) (lf 12953526441)) (node (lf 6510338141) (lf 846754799297871884) (lf 6510338141) (lf 6510338141)) (node (lf 141304358985967) (lf 9445732849527552720922) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1859747) (lf 1144046256412147824) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 13959618572) (lf 12953575611) (lf 12953575611)) (node (lf 15504023721) (lf 122059079008268) (lf 15504023721) (lf 15504023721)) (node (lf 3227913) (lf 990900780679266340) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 990906278237405220) (lf 155653)) (node (lf 55528357437477) (lf 756690509506084888) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 129754385448972) (lf 12819325087) (lf 12819325087)) (node (lf 16175112361) (lf 122059750096908) (lf 16175112361) (lf 16175112361))) (node (node (lf 95668115996815) (lf 3522881) (lf 122059750948958) (lf 95668115996815)) (node (lf 11879686309) (lf 9371981900930087698456) (lf 11879686309) (lf 11879686309)) (node (lf 15034097808) (lf 1112479278651703328) (lf 15034097808) (lf 15034097808)) (node (lf 1080995317913796782) (lf 9445579720543152078862) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 204823) (lf 3441023) (lf 204823) (lf 204823)) (node (lf 8855301943827497320592) (lf 9297933724652820332584) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853147) (lf 114361826246707) (lf 14832853147) (lf 14832853147)) (node (lf 2040055) (lf 999907978860281876) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326811) (lf 94568470151212) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622809) (lf 9297996781644673400884) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329633) (lf 1062927584632881164) (lf 70925010329633) (lf 70925010329633)) (node (lf 140204578824415) (lf 6936714450018637217824) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1335443) (lf 3162395) (lf 936852088397725744) (lf 1335443)) (node (lf 8412526040113757855876) (lf 7895918115857467949080) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288176160) (lf 135802974748686) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16846266603) (lf 6493920524759159963662) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3277151) (lf 1071977671552778332) (lf 10134659219)) (node (lf 61026184060943) (lf 1080956280015552552) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804051) (lf 999897534305124384) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363537) (lf 8707863079980758712334) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10404368998033136959498) (lf 1080947480969371672) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93091568025198314593337380) (lf 9150449844055423057960) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218715) (lf 1153057306910392380) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 9445804903823055896596) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140627843104910) (lf 954849992085504030) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026805) (lf 9298185939426093072448) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942032) (lf 108861986127884) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023743041) (lf 891816091050278944) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1153035865628344368) (lf 1543626759)) (node (lf 3825606697) (lf 7822194189957278826520) (lf 3825606697) (lf 3825606697)) (node (lf 9445602264933595545760) (lf 1152999578522771470) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314358828) (lf 9445426598155821203470) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 99516071190675) (lf 3260781) (lf 9445804952201567518828) (lf 99516071190675)) (node (lf 16040583343) (lf 1008911880117026880) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553853078) (lf 990882084149420068) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007267) (lf 6936696429023057936404) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186389) (lf 810742495423397932) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564857) (lf 9298275998224501112872) (lf 1564857) (lf 1564857)) (node (lf 69825498701903) (lf 135804451684444) (lf 69825498701903) (lf 69825498701903)) (node (lf 114852675792889672658419772) (lf 891809493577760794) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863954585) (lf 1008900884195442732) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472891) (lf 9298194964217533874272) (lf 139101174472891) (lf 139101174472891)) (node (lf 1603345246266892386) (lf 1153009474127265804) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 141304359002305) (lf 1071971071261786144) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 147337511018506) (lf 3424567) (lf 1153030368875511868) (lf 147337511018506)) (node (lf 102266259734690) (lf 9298023787849274884120) (lf 102266259734690) (lf 102266259734690)) (node (lf 126458200121478) (lf 1153019920830693396) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826572574767) (lf 8781388847497343172622) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080579607) (lf 3473779) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 1135043456009207928) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 696345) (lf 135803646115888) (lf 696345) (lf 696345)) (node (lf 8389566517) (lf 6936768486617095995412) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165851) (lf 774702708455473176) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825639465) (lf 8855401020266358947884) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 1062971569863491678) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104127525053) (lf 1153030366593810458) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8265006124671624773784) (lf 1008923973939626070) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401632412) (lf 98417028366348) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13208400242012121219110) (lf 1071953475719790604) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 9482770506747171700928) (lf 8707655926492527198244) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 286727) (lf 3162383) (lf 1153035864823037988) (lf 286727)) (node (lf 88255274414894044227608610) (lf 864776900563173400) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325151) (lf 140749501890572) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664420122792) (lf 999920069864292364) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 114910844559503) (lf 3260747) (lf 999920076843630684) (lf 114910844559503)) (node (lf 15906218149) (lf 9298275989428408090648) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 846775146974248992) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 1062958373240930318) (lf 1974385) (lf 1974385))) (node (node (lf 270361) (lf 83572547936280) (lf 270361) (lf 270361)) (node (lf 483379) (lf 7084360464600666636328) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 990895284127760444) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 990906277163663380) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326799) (lf 105563586428992) (lf 122606352326799) (lf 122606352326799)) (node (lf 11585104751533025091634) (lf 8855446060660679245876) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8657838113) (lf 738671705165299724) (lf 8657838113) (lf 8657838113)) (node (lf 9445881521099733975230) (lf 8191093047033168429088) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 172037) (lf 3490079) (lf 8781496952580097933360) (lf 172037)) (node (lf 6912598055) (lf 9297870665461944008728) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 135803645837326) (lf 141300197744801) (lf 141300197744801)) (node (lf 1958123) (lf 8191020979543525720078) (lf 1958123) (lf 1958123))) (node (node (lf 14161207443) (lf 3539297) (lf 1153043564357222494) (lf 14161207443)) (node (lf 91277957943850287122137102) (lf 783720903631814700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832803989) (lf 1071955128343183392) (lf 14832803989) (lf 14832803989)) (node (lf 16175177937) (lf 9445795893325266255886) (lf 16175177937) (lf 16175177937))) (node (node (lf 102815008792731) (lf 125354795368515) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973625493) (lf 8265096200508301541416) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103322218653) (lf 16577593542) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 891800697484607514) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528793625) (lf 1116979578671136798) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860085) (lf 9372026958916594040896) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564843680) (lf 1062934181702746124) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70926889590849) (lf 8707709967489032486944) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 9445723854422925869104) (lf 13355835527)) (node (lf 11879653543) (lf 9150359763266782461976) (lf 11879653543) (lf 11879653543)) (node (lf 680003) (lf 738671706172063764) (lf 680003) (lf 680003)) (node (lf 139104396091565) (lf 8117288046444081840142) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283283) (lf 3211631) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715618958) (lf 1144019868938387520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120885333) (lf 999889283538378788) (lf 8120885333) (lf 8120885333)) (node (lf 2056419) (lf 8191075026037589147668) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682645) (lf 1135006070465912884) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564851) (lf 6862999537914772619308) (lf 1564851) (lf 1564851)) (node (lf 52232909938719) (lf 135804585902174) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224768189) (lf 8707655920994969059354) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88521223381137) (lf 837768496401563700) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100906021037) (lf 9298276029010826690656) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876195) (lf 114360215437324) (lf 1876195) (lf 1876195)) (node (lf 141304358772929) (lf 8781641058972081029152) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 43433863667727) (lf 3359035) (lf 1071971073140834364) (lf 43433863667727)) (node (lf 128655344124066) (lf 8855392002071987912728) (lf 128655344124066) (lf 128655344124066)) (node (lf 876623) (lf 806241100657721370) (lf 876623) (lf 876623)) (node (lf 110621361578709332567834702) (lf 936845489046159374) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893319) (lf 3408249) (lf 10268893319) (lf 10268893319)) (node (lf 97318524526737) (lf 9297915704756752678942) (lf 97318524526737) (lf 97318524526737)) (node (lf 8120967193) (lf 999895882286219312) (lf 8120967193) (lf 8120967193)) (node (lf 16712114405) (lf 8191147083631627206676) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165839) (lf 864774701003046936) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543129) (lf 9371954890327439704108) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 1153051258992459884) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513899808129212) (lf 1071971070859132954) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 1117015862554853472) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 98418102239244) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 990895278289027084) (lf 16040911047) (lf 16040911047)) (node (lf 9482761497348356702400) (lf 936852087592419364) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 9445723847825856102436) (lf 548883)) (node (lf 95119098552483) (lf 1035913686403563544) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221944865) (lf 666610818162524174) (lf 35738221944865) (lf 35738221944865)) (node (lf 136355549839528) (lf 1062971565098647564) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 114361021636750) (lf 3178845) (lf 1062971571138560094) (lf 114361021636750)) (node (lf 130304812916909) (lf 1008893188419354654) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 114361223086112) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 999913476015767566) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 828750302635278484) (lf 94567664214060) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1532083) (lf 9371756729744811786280) (lf 1532083) (lf 1532083)) (node (lf 68725987057755) (lf 999902479355985980) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018041) (lf 1153035863749296148) (lf 17249018041) (lf 17249018041))) (node (node (lf 105014032031887) (lf 136349912006776) (lf 105014032031887) (lf 105014032031887)) (node (lf 105016045559963) (lf 8265006138411358617658) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212065) (lf 990873288056143884) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841401) (lf 6936768493214165762080) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483200005) (lf 3277089) (lf 999907980739330096) (lf 2483200005)) (node (lf 11745419399) (lf 7084306412609045069848) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 1112510063769780238) (lf 141300197728433) (lf 141300197728433)) (node (lf 68726792478821) (lf 5903651735997144842254) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 46732801122323) (lf 3424613) (lf 8707863122861712195676) (lf 46732801122323)) (node (lf 16040468655) (lf 1026915283510263852) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 806241101328810020) (lf 1761367) (lf 1761367)) (node (lf 17248952529) (lf 6493947549655459119124) (lf 17248952529) (lf 17248952529))) (node (node (lf 837756402579759250) (lf 1080950779504255006) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857885867424759972) (lf 8265105207707556298792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232520860) (lf 135805525344364) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732019293) (lf 8707583863400931000346) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1297089471455674392) (lf 837761899331797032) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 68723839311917) (lf 8265105231896812109908) (lf 68723839311917) (lf 68723839311917)) (node (lf 106993846205060452603936802) (lf 792721498568917004) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70926621089889) (lf 990900780410830880) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 335879) (lf 3326257) (lf 8781713125362212110384) (lf 335879)) (node (lf 12416589993) (lf 6862999526919656341528) (lf 12416589993) (lf 12416589993)) (node (lf 1736836) (lf 114359141818388) (lf 1736836) (lf 1736836)) (node (lf 1135039063399415980) (lf 9445453619753585475598) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 117108525670533) (lf 3342703) (lf 117108525670533) (lf 117108525670533)) (node (lf 62125695688749) (lf 1144031963566293078) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510272537) (lf 1112518861339328548) (lf 6510272537) (lf 6510272537)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 990879889489084564) (lf 1135012667535679552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564823) (lf 9297996777246626889772) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186958) (lf 135805525426284) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719069) (lf 936852086921330714) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863938193) (lf 1008911879311720512) (lf 123705863938193) (lf 123705863938193)) (node (lf 139101174472877) (lf 9372063014101892137072) (lf 139101174472877) (lf 139101174472877)) (node (lf 1941733) (lf 1071946878649925644) (lf 1941733) (lf 1941733)) (node (lf 141304224686305) (lf 9445732852826087604256) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9961593105864873598986) (lf 3277117) (lf 8781641074365243818044) (lf 9961593105864873598986)) (node (lf 59926672416805) (lf 9150548914451132366872) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328519692063621130) (lf 135803645935642) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 110621361578709332299202606) (lf 8781442890692871716878) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671546503) (lf 3219847) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849681) (lf 9298023791147809767454) (lf 132503030849681) (lf 132503030849681)) (node (lf 6376104027) (lf 1071955129416925232) (lf 6376104027) (lf 6376104027)) (node (lf 16980549845) (lf 891816090244972564) (lf 16980549845) (lf 16980549845))) (node (node (lf 52228882915343) (lf 1026904287588679704) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622761) (lf 9372080991117006307372) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 720654007852449804) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023726687) (lf 9445723842328297963546) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1351843) (lf 1135033559599251558) (lf 1351843) (lf 1351843)) (node (lf 8523341883) (lf 16577511436) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 1153024867290284044) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3383707) (lf 8781496945983028166692) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 8781713118765142343716) (lf 1204357)) (node (lf 8412526040113757855906) (lf 1144000077460652056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862534689) (lf 806234502782550030) (lf 70922862534689) (lf 70922862534689)) (node (lf 8255283307) (lf 1153051255569743884) (lf 8255283307) (lf 8255283307))) (node (node (lf 1204243) (lf 3293533) (lf 1153051260267528300) (lf 1204243)) (node (lf 26941189316623) (lf 810740302372831272) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933397) (lf 990890335050367008) (lf 5704933397) (lf 5704933397)) (node (lf 132507192107185) (lf 8191345238716696985614) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101165808427158) (lf 85772108062744) (lf 101165808427158) (lf 101165808427158)) (node (lf 33538930286629) (lf 9297996775047603634216) (lf 33538930286629) (lf 33538930286629)) (node (lf 1567320846489067610) (lf 1071960077420576828) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8523833403) (lf 8707863083279293595668) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 783713206245113886) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325083) (lf 8855446067257749012544) (lf 12819325083) (lf 12819325083)) (node (lf 141302345474257) (lf 1153002877057400844) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023808625) (lf 8191147090228696973344) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1105927) (lf 3309861) (lf 990906279042711600) (lf 1105927)) (node (lf 2751782949) (lf 8855193843688383250456) (lf 2751782949) (lf 2751782949)) (node (lf 141300197695649) (lf 1062947927880466446) (lf 141300197695649) (lf 141300197695649)) (node (lf 13429788193594314408036) (lf 936833394418073614) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182981059645284720658) (lf 3539303) (lf 9445804943405474496604) (lf 10182981059645284720658)) (node (lf 131403519221903) (lf 837768497206870068) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976533143) (lf 114360215560228) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464107209818288) (lf 8707556838504631844884) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 981886983952621714) (lf 954855485616971816) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466983) (lf 9298167911833444024360) (lf 466983) (lf 466983)) (node (lf 53332690034775) (lf 140754065866880) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889492541) (lf 891802896507895834) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88521357631633) (lf 1144006673993547816) (lf 88521357631633) (lf 88521357631633)) (node (lf 11658900734477227950124) (lf 9150666041026793046100) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1053968771944571042) (lf 990879885126008844) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 116061638510497148659695712) (lf 1153030366996463648) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 122891) (lf 3473717) (lf 990900782289879100) (lf 122891)) (node (lf 15772016813) (lf 8486340027006813945880) (lf 15772016813) (lf 15772016813)) (node (lf 127008023044231) (lf 999897533499818004) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826572574827) (lf 936838891976294414) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822230218758660702340) (lf 3539313) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 1144037461124431968) (lf 35737416605737) (lf 35737416605737)) (node (lf 794709) (lf 1112492473865175088) (lf 794709) (lf 794709)) (node (lf 8389599349) (lf 8117306064141126238228) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 1144052852273938499) (lf 1302559) (lf 1302559)) (node (lf 2023575) (lf 9371810775139363586092) (lf 2023575) (lf 2023575)) (node (lf 123710025195735) (lf 999920075568562268) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224522429) (lf 990900780008177690) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123708011454617) (lf 1135012668878323776) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905906333) (lf 135799215603724) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443613413) (lf 114361020841996) (lf 16443613413) (lf 16443613413)) (node (lf 141303956250817) (lf 891809494248849444) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 96217938927759) (lf 3375425) (lf 9445732868219250393148) (lf 96217938927759)) (node (lf 33538124849165) (lf 9150593950447406153752) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989263) (lf 1153019921233346586) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735783) (lf 8117414147233648443406) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253401) (lf 3539325) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 7084324435803647606824) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087579) (lf 108864268107827) (lf 6376087579) (lf 6376087579)) (node (lf 16443416757) (lf 8781496937186935144468) (lf 16443416757) (lf 16443416757))) (node (node (lf 86441664369572064459407374) (lf 1134990678645768216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953526425) (lf 7084387492795500675124) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 108861180723212) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985951) (lf 8781713113267584204826) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1351717) (lf 1135043455203901560) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 16577593356) (lf 12953575599) (lf 12953575599)) (node (lf 16712081639) (lf 129755660517388) (lf 16712081639) (lf 16712081639)) (node (lf 3260681) (lf 999907979934023716) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 286725) (lf 3260685) (lf 999913477492162596) (lf 286725)) (node (lf 55528894308389) (lf 774704908015599640) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 135805524606988) (lf 17114325179) (lf 17114325179)) (node (lf 16711983273) (lf 129756331606028) (lf 16711983273) (lf 16711983273))) (node (node (lf 95668115988614) (lf 3547567) (lf 129756332343404) (lf 95668115988614)) (node (lf 12685025453) (lf 9150666008041444212760) (lf 12685025453) (lf 12685025453)) (node (lf 16107839632) (lf 792721498770374688) (lf 16107839632) (lf 16107839632)) (node (lf 1144046262788374702) (lf 114362498007054) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 2214797333) (lf 3539327) (lf 2214797333) (lf 2214797333)) (node (lf 8855301943827497287824) (lf 9371720700947792756776) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967070931) (lf 114361827221564) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 1062958373643583508) (lf 2089207) (lf 2089207))) (node (node (lf 88521357582479) (lf 95667981778990) (lf 88521357582479) (lf 88521357582479)) (node (lf 9150449853405299277976) (lf 8265006135112823734324) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838173) (lf 1071934784021839884) (lf 8657838173) (lf 8657838173)) (node (lf 140203773386943) (lf 891802896910549024) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 89070240841860) (lf 3195163) (lf 8117414165925346115632) (lf 89070240841860)) (node (lf 2751782947) (lf 8264852997332330070040) (lf 2751782947) (lf 2751782947)) (node (lf 96718788228421268019740704) (lf 114358739165198) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941739) (lf 891794099609436174) (lf 1941739) (lf 1941739))) (node (node (lf 10403094675) (lf 3318163) (lf 1153042464845594716) (lf 10403094675)) (node (lf 61026049777679) (lf 1116985077034582056) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330785941) (lf 999887086193197088) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419363505) (lf 8781650056275731136526) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10404369013426501148682) (lf 86871888125982) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 93091568025198314593337364) (lf 9298023796645367906344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733455517) (lf 13960265779) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816747) (lf 6051252716781923729434) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 963857191340261406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026797) (lf 9298194946625347829824) (lf 35738222026797) (lf 35738222026797)) (node (lf 1013431976714698912) (lf 114359544266764) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023611969) (lf 936852087323983904) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2617368583) (lf 3440943) (lf 8191345257408394657840) (lf 2617368583)) (node (lf 10920724719606218145828) (lf 8264916047727113371672) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933595480224) (lf 1153019920428040206) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091627) (lf 6051252710184853962766) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108257235091) (lf 3309933) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452239) (lf 1080969474155085888) (lf 16040452239) (lf 16040452239)) (node (lf 9076798001593970114710) (lf 990890335318802468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 891800697081954324) (lf 2007251) (lf 2007251))) (node (node (lf 121506572230805) (lf 864785690951942188) (lf 121506572230805) (lf 121506572230805)) (node (lf 1515687) (lf 9372062974519473537064) (lf 1515687) (lf 1515687)) (node (lf 53332689936415) (lf 122059750096947) (lf 53332689936415) (lf 53332689936415)) (node (lf 114852675792889672658288700) (lf 936845489851465754) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 106113677910161) (lf 1080958478233501740) (lf 106113677910161) (lf 106113677910161)) (node (lf 103916399665325) (lf 9150666047623862812768) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604257418382426148) (lf 792723697592205324) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304358969585) (lf 1153035864554602528) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1206988890263601156) (lf 3473719) (lf 990906279848017980) (lf 1206988890263601156)) (node (lf 128654538801314) (lf 9371810764144247308312) (lf 128654538801314) (lf 128654538801314)) (node (lf 126458200121478) (lf 806232304564568090) (lf 126458200121478) (lf 126458200121478)) (node (lf 69826438291535) (lf 9445471634152094990350) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080563219) (lf 3539315) (lf 2080563219) (lf 2080563219)) (node (lf 11216124826914795126824) (lf 1144050655263965304) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120868889) (lf 990890336124108848) (lf 8120868889) (lf 8120868889)) (node (lf 7852564565) (lf 891809493175107604) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022421519) (lf 783709907710230552) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639449) (lf 8855446056262632734764) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 1071978769118249054) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131228) (lf 990906277566316570) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8265006124671624773776) (lf 1144031962760986710) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9298010295745849426076) (lf 135800423710732) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1612353544697692198) (lf 1153018270220419084) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 9482770506747171569856) (lf 8781442902787499622436) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 548871) (lf 3211535) (lf 8191345250811324891172) (lf 548871)) (node (lf 88255274378863047984037892) (lf 954848893110747160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 140754065293324) (lf 1581121) (lf 1581121)) (node (lf 131956832239784) (lf 1062970465587003404) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 114910844690577) (lf 3293515) (lf 1062970471626932316) (lf 114910844690577)) (node (lf 15906349229) (lf 9372080980121890029592) (lf 15906349229) (lf 15906349229)) (node (lf 14698586323) (lf 108863664947232) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202605) (lf 1071965572495687694) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 466969) (lf 10470162499) (lf 466969) (lf 466969)) (node (lf 417827) (lf 8264952085320225423400) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 1112510066856788028) (lf 16846119067) (lf 16846119067)) (node (lf 13872528070710259515448) (lf 999913476418420756) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122608365609119) (lf 117658214334550) (lf 122608365609119) (lf 122608365609119)) (node (lf 11585104750433446281242) (lf 9150593965840568942644) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12987084341976450695200) (lf 792714901499052044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445881518900173848766) (lf 8707601881097975398432) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 303109) (lf 3178785) (lf 9445579739234849751088) (lf 303109)) (node (lf 11745435815) (lf 6346436649659320827928) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 990869989521514510) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925347) (lf 8707529813608332689422) (lf 1925347) (lf 1925347))) (node (node (lf 14161240211) (lf 3342691) (lf 1071986467645800556) (lf 14161240211)) (node (lf 11879702695) (lf 810742501396086828) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206549) (lf 1112519960582537248) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177905) (lf 9445804900524521013262) (lf 16175177905) (lf 16175177905))) (node (node (lf 120409073885339) (lf 126454307012675) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 8486457129393218813992) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103053717661) (lf 120959568076892) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 936836693758312474) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293663) (lf 1134993977180651550) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860077) (lf 9298276011418640646208) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214430625952) (lf 1071941381091704844) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70926889525345) (lf 8781496943784004911136) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 8707863098672456384560) (lf 13355901063)) (node (lf 101716705222821) (lf 9297933715856727310360) (lf 101716705222821) (lf 101716705222821)) (node (lf 811075) (lf 806234503185203220) (lf 811075) (lf 811075)) (node (lf 139104127590573) (lf 8191075022739054264334) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525703317) (lf 3260783) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 1008922875233304660) (lf 1450033) (lf 1450033)) (node (lf 5839167513) (lf 999897534573559844) (lf 5839167513) (lf 5839167513)) (node (lf 2056403) (lf 8707583860102396117012) (lf 2056403) (lf 2056403))) (node (node (lf 121508719763613) (lf 864793387533336634) (lf 121508719763613) (lf 121508719763613)) (node (lf 1466535) (lf 7084360466799689891884) (lf 1466535) (lf 1466535)) (node (lf 69825364451359) (lf 129756331606067) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180221) (lf 8781442897289941483546) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677893785) (lf 864790094165835828) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021021) (lf 9372063005305799114848) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676963) (lf 990882084149297164) (lf 15906676963) (lf 15906676963)) (node (lf 141304224751857) (lf 9445723845626832846880) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 9961448981879698046982) (lf 3391803) (lf 1153035866433650748) (lf 9961448981879698046982)) (node (lf 1417261) (lf 9150539907251877609496) (lf 1417261) (lf 1417261)) (node (lf 647179) (lf 108863664898074) (lf 647179) (lf 647179)) (node (lf 110621361578709332567834670) (lf 8117360104038119899150) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (node (lf 97318524493969) (lf 6641602572536254922782) (lf 97318524493969) (lf 97318524493969)) (node (lf 991257) (lf 1112511165563125808) (lf 991257) (lf 991257)) (node (lf 16712114389) (lf 8707655917696434176020) (lf 16712114389) (lf 16712114389))) (node (node (lf 52231030448159) (lf 954846693550620696) (lf 52231030448159) (lf 52231030448159)) (node (lf 8120705081) (lf 9298239971626505338924) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621479638) (lf 1153052358504087662) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9335178535360133824700) (lf 1153035864151949338) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2617548835) (lf 1135030261064368224) (lf 2617548835) (lf 2617548835)) (node (lf 4362592287) (lf 135801497583628) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 999902477677985804) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 8117414159328276348964) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 8707863092075386617892) (lf 548899)) (node (lf 99517413531813) (lf 1080949682677350424) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862567473) (lf 806229005224329230) (lf 70922862567473) (lf 70922862567473)) (node (lf 1925227) (lf 1071978764487606284) (lf 1925227) (lf 1925227))) (node (node (lf 936845490254913678) (lf 3195229) (lf 1071978770393317470) (lf 936845490254913678)) (node (lf 130304812884133) (lf 1080950782457413662) (lf 130304812884133) (lf 130304812884133)) (node (lf 981902380739747986) (lf 114359947681824) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1657395039200722992) (lf 1062963870799069198) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 87971199107220) (lf 105562780491840) (lf 87971199107220) (lf 87971199107220)) (node (lf 1466531) (lf 7084387486198430908456) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 1112511166368432188) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 8191345242015231868948) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 138548935262332) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685107355) (lf 9298023806540972556346) (lf 12685107355) (lf 12685107355)) (node (lf 141302345490641) (lf 999880487445102604) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023841393) (lf 891809493980413984) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11074183301) (lf 3326241) (lf 1062958375522631728) (lf 11074183301)) (node (lf 15503581351) (lf 7822176175558769311768) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 999877188910473230) (lf 141300197728417) (lf 141300197728417)) (node (lf 68727060930661) (lf 6051225688587089690638) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46732801155093) (lf 3457381) (lf 8781650099156684619868) (lf 46732801155093)) (node (lf 97318524477583) (lf 1080958479038808108) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631495) (lf 1112485875990003748) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248952497) (lf 891797398547021844) (lf 17248952497) (lf 17248952497))) (node (node (lf 981871590655615122) (lf 810740295393411083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9002857885867424759956) (lf 9150548923247225389096) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135028616763703452) (lf 130855172726894) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727731888189) (lf 8781370839695903424538) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1297089473536073758) (lf 963862688898400296) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 68723570810925) (lf 9150548947436481200212) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 846764694902669324) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089857) (lf 999907979665588256) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 335897) (lf 3375413) (lf 9445795912016963928112) (lf 335897)) (node (lf 828759099802173604) (lf 7084360455804573614104) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1867908) (lf 114361222987796) (lf 1867908) (lf 1867908)) (node (lf 1135037413930598572) (lf 6493992582353198022670) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6641530511650192507012) (lf 3375473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 1080987066341130336) (lf 35737416622121) (lf 35737416622121)) (node (lf 991319) (lf 1071955128611618852) (lf 991319) (lf 991319)) (node (lf 1728691) (lf 6936714443421567451156) (lf 1728691) (lf 1728691))) (node (node (lf 990895282853224602) (lf 1144037459110920259) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2023615) (lf 8265006130714777223212) (lf 2023615) (lf 2023615)) (node (lf 105784551419033653416149022) (lf 130855843815534) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719037) (lf 8191201130125690634266) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123708011454621) (lf 1035933477075992640) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472861) (lf 9372081028500401651824) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 1153011673150554124) (lf 15906676901) (lf 15906676901)) (node (lf 141304224686273) (lf 8781713116566119088160) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 81605370723245044522893318) (lf 3309885) (lf 9445723861019995635772) (lf 81605370723245044522893318)) (node (lf 33538393350157) (lf 9298122867041077215256) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925339) (lf 990890334647713818) (lf 1925339) (lf 1925339)) (node (lf 110621361574202983892762670) (lf 9445525677347623534606) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429708439) (lf 3375485) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 9371954882630858309662) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869907) (lf 1112519961656279088) (lf 6241869907) (lf 6241869907)) (node (lf 16980549813) (lf 936852086518677524) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882882575) (lf 1035911486843437080) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416622745) (lf 8265006131814288850990) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 738668406630367244) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711704186634747966) (lf 8707863086577828479002) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235063971) (lf 1117024658647875696) (lf 15235063971) (lf 15235063971)) (node (lf 4228243487) (lf 13959061516) (lf 4228243487) (lf 4228243487)) (node (lf 16175128805) (lf 13960265740) (lf 16175128805) (lf 16175128805)) (node (lf 3178761) (lf 9445579732637779984420) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 9445795905419894161444) (lf 1335429)) (node (lf 8412490009117514285188) (lf 6198817661073102192664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862469153) (lf 806241099852414990) (lf 70922862469153) (lf 70922862469153)) (node (lf 7449960547) (lf 1153052355081388044) (lf 7449960547) (lf 7449960547))) (node (node (lf 1543675923) (lf 3342685) (lf 1153052359779156078) (lf 1543675923)) (node (lf 61026184060967) (lf 837761900137103400) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132995624981) (lf 990879886938439712) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952559) (lf 8707854072781503954958) (lf 17248952559) (lf 17248952559))) (node (node (lf 101165808427156) (lf 774702703288090648) (lf 101165808427156) (lf 101165808427156)) (node (lf 33538930286613) (lf 9371783751342576058408) (lf 33538930286613) (lf 33538930286613)) (node (lf 1567320846287716436) (lf 1153024867290284083) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 17114833147) (lf 8781650059574266019860) (lf 17114833147) (lf 17114833147))) (node (node (lf 7010483411371519295630) (lf 810734804009386014) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845856923) (lf 9150593972437638709312) (lf 16845856923) (lf 16845856923)) (node (lf 123709890896033) (lf 720660604922314764) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023808609) (lf 8707655924293503942688) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 122887) (lf 3375401) (lf 999913478297468976) (lf 122887)) (node (lf 3288670247) (lf 9150341748868272947224) (lf 3288670247) (lf 3288670247)) (node (lf 141300197630113) (lf 1112518859862933518) (lf 141300197630113) (lf 141300197630113)) (node (lf 13429734148749317144620) (lf 8117261024846317568014) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 83418980840614172431630340) (lf 3178861) (lf 8781713150650979549278) (lf 83418980840614172431630340)) (node (lf 11745419407) (lf 864790094971142196) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553951430) (lf 114361223118884) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 111830139851395718072385586) (lf 8781343814799604269076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521223397525) (lf 1116985074618007563) (lf 88521223397525) (lf 88521223397525)) (node (lf 516135) (lf 9371954888128416448552) (lf 516135) (lf 516135)) (node (lf 69825498701915) (lf 120960238452787) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926889361469) (lf 936838892781600794) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677910173) (lf 810742500590780460) (lf 106113677910173) (lf 106113677910173)) (node (lf 11658900736126696718380) (lf 8855446079352376918102) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1876069) (lf 999887084514967564) (lf 1876069) (lf 1876069)) (node (lf 116061638510497148122693696) (lf 990906277968969760) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 221195) (lf 3522869) (lf 999907981544636476) (lf 221195)) (node (lf 15772115117) (lf 8855274908481676066840) (lf 15772115117) (lf 15772115117)) (node (lf 15436792007) (lf 1062947928283119636) (lf 15436792007) (lf 15436792007)) (node (lf 62129856929839) (lf 8117306060842591354894) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7822230220957683957892) (lf 3359091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 1144040759659315302) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120967253) (lf 108863665078320) (lf 8120967253) (lf 8120967253)) (node (lf 8121131061) (lf 8191093040436098662420) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454295) (lf 85772108693528) (lf 18144022454295) (lf 18144022454295)) (node (lf 9076653869361316282518) (lf 8265096202707324796972) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862875) (lf 1062970470351863900) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527069) (lf 999907979262935066) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123708011454609) (lf 1144019868133081152) (lf 123708011454609) (lf 123708011454609)) (node (lf 7084401006900703232156) (lf 98416222961676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15906676901) (lf 990888681219162124) (lf 15906676901) (lf 15906676901)) (node (lf 141303956119745) (lf 936845490522554404) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 783713206245908614) (lf 3408193) (lf 9445795918614033694780) (lf 783713206245908614)) (node (lf 59927477723173) (lf 9298167903037351002136) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731087) (lf 738678303241830432) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735727) (lf 8191201123528620867598) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677910037) (lf 3359103) (lf 1677910037) (lf 1677910037)) (node (lf 7084346957107568115856) (lf 8264916056523206393896) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967087323) (lf 108864269082684) (lf 14967087323) (lf 14967087323)) (node (lf 991351) (lf 9445579723841686962196) (lf 991351) (lf 991351))) (node (node (lf 88521357615255) (lf 1143997877900525592) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711688377) (lf 8264979113515059462196) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051105) (lf 114358738862092) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887647) (lf 9445795899922336022554) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 29139809902627) (lf 1144050654458658936) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575583) (lf 120958292295692) (lf 12953575583) (lf 12953575583)) (node (lf 16175128745) (lf 130855172161548) (lf 16175128745) (lf 16175128745)) (node (lf 3293449) (lf 1062958374717325348) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 1062963872275464228) (lf 548869)) (node (lf 55528894341157) (lf 783712107270357016) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 130853897093132) (lf 12819226783) (lf 12819226783)) (node (lf 16712081577) (lf 130855843250188) (lf 16712081577) (lf 16712081577))) (node (node (lf 97317584773263) (lf 3162443) (lf 130855843971182) (lf 97317584773263)) (node (lf 15906250925) (lf 9298239960631389061144) (lf 15906250925) (lf 15906250925)) (node (lf 131956429430928) (lf 806241101060374560) (lf 131956429430928) (lf 131956429430928)) (node (lf 1144046262788341934) (lf 990900779202871310) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214797333) (lf 3277185) (lf 2214797333) (lf 2214797333)) (node (lf 8855301943827363070096) (lf 8264925063722461151272) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16846151899) (lf 114361826730044) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 1071965572898340884) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 98966516662324) (lf 122606352326807) (lf 122606352326807)) (node (lf 1531963) (lf 8855301945472603127860) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 1152999578522468364) (lf 6510321697) (lf 6510321697)) (node (lf 9445881521099734106334) (lf 936838893184253984) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3244315) (lf 8191201142220318539824) (lf 1089541)) (node (lf 3154452519) (lf 8855148807692109463576) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 114361222938638) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040943843) (lf 936830095883141134) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161191059) (lf 3342687) (lf 1062971571809648734) (lf 14161191059)) (node (lf 61027123585039) (lf 1134999475544096808) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916693) (lf 1062947929088426016) (lf 14295916693) (lf 14295916693)) (node (lf 132507191877809) (lf 9445732842930482954254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404369013426299748362) (lf 94568469520428) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 103916265447589) (lf 9371810772940340330536) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218709) (lf 13960265907) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 6493974574551758274586) (lf 17114816731) (lf 17114816731))) (node (node (lf 1318945) (lf 1008893187614048286) (lf 1318945) (lf 1318945)) (node (lf 68723839311931) (lf 9150666030031676768320) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 990876586591076364) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590897) (lf 8117414157129253093408) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 10134610055) (lf 3522863) (lf 8707854091473201627184) (lf 10134610055)) (node (lf 97318121824421) (lf 8412490000317058220056) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933327044768) (lf 1152999578523328526) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104127639781) (lf 891800696679301134) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 99516339626131) (lf 3342701) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403384938639) (lf 1116998271174115392) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510272597) (lf 990882085961695268) (lf 6510272597) (lf 6510272597)) (node (lf 2007219) (lf 936836693355659284) (lf 2007219) (lf 2007219))) (node (node (lf 121508719730843) (lf 1080958476085649452) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515671) (lf 9372080988917983051816) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 122059750793310) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852565098911132447113276) (lf 8117360110635189665818) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123705863954577) (lf 1135001673762045996) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100906021045) (lf 9298240000213807661152) (lf 139100906021045) (lf 139100906021045)) (node (lf 1603345245797105700) (lf 846766893925957644) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 141304358904033) (lf 8191345248612301635616) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1171471) (lf 3506487) (lf 999913479102775356) (lf 1171471)) (node (lf 128655344124076) (lf 7896161310237346398232) (lf 128655344124076) (lf 128655344124076)) (node (lf 647235) (lf 1112477079225761818) (lf 647235) (lf 647235)) (node (lf 69826438291503) (lf 6936768483318561112078) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893331) (lf 3252619) (lf 10268893331) (lf 10268893331)) (node (lf 11216124835161333678124) (lf 1144052854287220860) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 991329) (lf 999895880608145456) (lf 991329) (lf 991329)) (node (lf 7852564533) (lf 936845489448812564) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165847) (lf 810731505474502680) (lf 52229017165847) (lf 52229017165847)) (node (lf 8120639541) (lf 9150593961442522431532) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 1071986465699643500) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345131196) (lf 999913476821073946) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8265006124671624741008) (lf 1026943870007279712) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9298023808193998979228) (lf 98417296834572) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16040911075) (lf 108864268107788) (lf 16040911075) (lf 16040911075)) (node (lf 9482770506746634698944) (lf 9445525689442251440164) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 8707854084876131860516) (lf 155659)) (node (lf 88255274414894044026257412) (lf 963856092365504536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356162593) (lf 666610813599121422) (lf 35738356162593) (lf 35738356162593)) (node (lf 136354878750888) (lf 1071977664975962124) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 96767761850510) (lf 3342667) (lf 1071977670881689692) (lf 96767761850510)) (node (lf 103915728511141) (lf 774706007795662878) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 135802974896160) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 1153030365788504078) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954929301) (lf 86871082819614) (lf 88520954929301) (lf 88520954929301)) (node (lf 417811) (lf 9150395800859894513704) (lf 417811) (lf 417811)) (node (lf 9224371956933029675162) (lf 999902477677985843) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018101) (lf 1062963871201722388) (lf 17249018101) (lf 17249018101))) (node (node (lf 87421577519247) (lf 123155772473440) (lf 87421577519247) (lf 87421577519247)) (node (lf 11585104751532957909018) (lf 9298167918430513791028) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025212113) (lf 108861583425548) (lf 123710025212113) (lf 123710025212113)) (node (lf 9408965512754617893054) (lf 8781388857392947822624) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3211553) (lf 114362498285616) (lf 1409392645)) (node (lf 15503532199) (lf 6641584554839210524696) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 990890333842407438) (lf 106115557171361) (lf 106115557171361)) (node (lf 2056427) (lf 8781316789903305113614) (lf 2056427) (lf 2056427))) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 1153051260938616940) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 837764099160358956) (lf 12819243183) (lf 12819243183)) (node (lf 16443416725) (lf 1153019921635999776) (lf 16443416725) (lf 16443416725)) (node (lf 141303419347121) (lf 5903651739295679725588) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 102815008776339) (lf 131951865233475) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702859460757) (lf 9150539916047970631720) (lf 134702859460757) (lf 134702859460757)) (node (lf 1135030266232520916) (lf 135804451602524) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9372081034554964132026) (lf 8117288053041151606810) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293657) (lf 1144001176435408926) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977645) (lf 9372062987713613070400) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913040483) (lf 1153006175592333324) (lf 6913040483) (lf 6913040483)) (node (lf 70926889525313) (lf 9445579730438756728864) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13356032135) (lf 3260721) (lf 8781650074967428808752) (lf 13356032135)) (node (lf 11879653541) (lf 8264925054926368129048) (lf 11879653541) (lf 11879653541)) (node (lf 15369674885) (lf 738671710735466516) (lf 15369674885) (lf 15369674885)) (node (lf 1135039063399416036) (lf 8707583856803861233678) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 99516071190661) (lf 3285391) (lf 99516071190661) (lf 99516071190661)) (node (lf 26941189365801) (lf 1008923974744932438) (lf 26941189365801) (lf 26941189365801)) (node (lf 794711) (lf 999889285216452644) (lf 794711) (lf 794711)) (node (lf 2056371) (lf 8781370836397368541204) (lf 2056371) (lf 2056371))) (node (node (lf 121508719730837) (lf 1026926274868174912) (lf 121508719730837) (lf 121508719730837)) (node (lf 1466519) (lf 9297969755648862617644) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 129756332187756) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 9445525683944693301274) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863938201) (lf 864793392700719162) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138605) (lf 9372081019704308629600) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789605) (lf 999889283538255884) (lf 15369789605) (lf 15369789605)) (node (lf 141304224751841) (lf 8707863089876363362336) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9961593097067773902854) (lf 3440955) (lf 8191345264005464424508) (lf 9961593097067773902854)) (node (lf 33538393350181) (lf 8265105198911463276568) (lf 33538393350181) (lf 33538393350181)) (node (lf 745539) (lf 114361223036954) (lf 745539) (lf 745539)) (node (lf 110620845065368920025317422) (lf 8191147080333092323342) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849705) (lf 9297933719155262193694) (lf 132503030849705) (lf 132503030849705)) (node (lf 12691900407449786155032) (lf 1062947930162167856) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16712114357) (lf 8781442893991406600212) (lf 16712114357) (lf 16712114357))) (node (node (lf 17044242358287) (lf 963853892805378072) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639513) (lf 9298276000423524368428) (lf 8120639513) (lf 8120639513)) (node (lf 1008928926708973726) (lf 666610811518697484) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445872510601273245884) (lf 8707854079378573721626) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6644080675) (lf 1144037460319125600) (lf 6644080675) (lf 6644080675)) (node (lf 8523358271) (lf 103366105989132) (lf 8523358271) (lf 8523358271)) (node (lf 15503777959) (lf 1062952873400696844) (lf 15503777959) (lf 15503777959)) (node (lf 3227907) (lf 8191201135623248773156) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 8781650068370359042084) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 1116978479696379928) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862567457) (lf 806232303759261710) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449976939) (lf 1153043558988234764) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845490254913678) (lf 3244381) (lf 1153043563686133854) (lf 936845490254913678)) (node (lf 1062952877965025444) (lf 1144001177240715294) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1744981) (lf 135803645984800) (lf 1744981) (lf 1744981)) (node (lf 16175194349) (lf 1071971070053826574) (lf 16175194349) (lf 16175194349))) (node (node (lf 828750302635278484) (lf 125353990062147) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466515) (lf 8264979106917989695528) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861204) (lf 1062952878165819452) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523849851) (lf 8781641052375011262484) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592731) (lf 139648446890110) (lf 122608365592731) (lf 122608365592731)) (node (lf 16845873339) (lf 9298167921729048674362) (lf 16845873339) (lf 16845873339)) (node (lf 123710025113761) (lf 1062930883167813644) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023841377) (lf 936845490254118944) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1220741) (lf 3195173) (lf 1071965574777389104) (lf 1220741)) (node (lf 8486285992611741450374) (lf 7895963151853741735960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 999897533097164814) (lf 106115288670369) (lf 106115288670369)) (node (lf 68727060930605) (lf 6493947546356924235790) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182836929063844724740) (lf 3408231) (lf 9445732885811436437596) (lf 10182836929063844724740)) (node (lf 105015240155279) (lf 1135001674567352364) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976631447) (lf 846775147242684452) (lf 122609976631447) (lf 122609976631447)) (node (lf 16174948529) (lf 936833394820726804) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983952629915) (lf 810740296400142376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9002839869819446395028) (lf 8855446054063609479208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232471708) (lf 135805659562094) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889558125) (lf 9445453626350655242266) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10625756967207516225560) (lf 1008898685172187176) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11658630518499585720364) (lf 8855446078252865290324) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15772459235) (lf 108862388830220) (lf 15772459235) (lf 15772459235)) (node (lf 70926620958785) (lf 1062958374448889888) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1188972293469028356) (lf 3391797) (lf 9445804919216218685488) (lf 1188972293469028356)) (node (lf 11745468579) (lf 8264952076524132401176) (lf 11745468579) (lf 11745468579)) (node (lf 15302557828) (lf 114359142375444) (lf 15302557828) (lf 15302557828)) (node (lf 1135039063399366828) (lf 6936714440123032567822) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7822122132367603810436) (lf 3441009) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 1117015863360159840) (lf 62125695688745) (lf 62125695688745)) (node (lf 712729) (lf 1153019921904435236) (lf 712729) (lf 712729)) (node (lf 9224480056518695862450) (lf 891802896105242644) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990895282651873428) (lf 1135039055815114819) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1368215) (lf 9150449846254446313516) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 135805659644014) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653533) (lf 8707709964190497603610) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 106113677861009) (lf 1080969473349779520) (lf 106113677861009) (lf 106113677861009)) (node (lf 103915996946589) (lf 9372081032898448162936) (lf 103915996946589) (lf 103915996946589)) (node (lf 2007269) (lf 846773490995822604) (lf 2007269) (lf 2007269)) (node (lf 141304224555201) (lf 9445804910420125663264) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 87420906365063) (lf 3326269) (lf 8707863105269526151228) (lf 87420906365063)) (node (lf 59927477755949) (lf 8486511163792654336024) (lf 59927477755949) (lf 59927477755949)) (node (lf 1917146) (lf 999897533902471194) (lf 1917146) (lf 1917146)) (node (lf 140203907735787) (lf 891816089842319374) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642887) (lf 3391869) (lf 14429642887) (lf 14429642887)) (node (lf 97318390276241) (lf 6641602578033813061672) (lf 97318390276241) (lf 97318390276241)) (node (lf 8255152219) (lf 1153019922709741616) (lf 8255152219) (lf 8255152219)) (node (lf 16443547861) (lf 8191201126827155750932) (lf 16443547861) (lf 16443547861))) (node (node (lf 52231030431759) (lf 1080947483117223960) (lf 52231030431759) (lf 52231030431759)) (node (lf 16711622837) (lf 9150593962542034059310) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 792711602964119564) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634616894) (lf 8781650062872800903194) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368227) (lf 1135039057157390448) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 13960110092) (lf 8523341855) (lf 8523341855)) (node (lf 16711999717) (lf 120959567364108) (lf 16711999717) (lf 16711999717)) (node (lf 3211529) (lf 114362498187300) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 9445804912619148918820) (lf 1204359)) (node (lf 8412526037914533249156) (lf 6346391613663047041048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 1112485874513608718) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 5903624714399380570126) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812111379) (lf 3162463) (lf 999920077514719324) (lf 1812111379)) (node (lf 34637904994319) (lf 864783497901375528) (lf 34637904994319) (lf 34637904994319)) (node (lf 7852499029) (lf 1112510064977739808) (lf 7852499029) (lf 7852499029)) (node (lf 16175194321) (lf 8781641049076476379150) (lf 16175194321) (lf 16175194321))) (node (node (lf 1269787) (lf 810731500307120152) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 7822284270745919422504) (lf 31339638464533) (lf 31339638464533)) (node (lf 1567320846489067604) (lf 1153024870713393212) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 16980599019) (lf 9445732846229017837588) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191075032088930599054) (lf 837756401773658142) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224227824150620029082) (lf 9298167925027583557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474209) (lf 738675003700232204) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808577) (lf 8781442900588476366880) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 188423) (lf 3424553) (lf 1062963873080770608) (lf 188423)) (node (lf 3288670245) (lf 9297915701458217795608) (lf 3288670245) (lf 3288670245)) (node (lf 7121298999747529801888) (lf 1071955127135223822) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13429788193594314407980) (lf 8707556835206096961550) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10182981059645083369476) (lf 3195245) (lf 9445795937305731367006) (lf 10182981059645083369476)) (node (lf 16040452263) (lf 1008905283047260212) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 114360216117284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 6051252713483388846100) (lf 2023669) (lf 2023669))) (node (node (lf 103914654638235) (lf 1116985074618228776) (lf 103914654638235) (lf 103914654638235)) (node (lf 93696104730989123072213014) (lf 9150666016837537234984) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 120960239165532) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727329366109) (lf 8707601877799440515098) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123705863954589) (lf 837764098355052588) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187757) (lf 9150593984532266614870) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930162520101) (lf 1062937480237678604) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304359002361) (lf 999913477223727136) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 147335430619140) (lf 3359031) (lf 1062958376327938108) (lf 147335430619140)) (node (lf 12550791331) (lf 8265006119719660945432) (lf 12550791331) (lf 12550791331)) (node (lf 14362927238) (lf 1071955127537877012) (lf 14362927238) (lf 14362927238)) (node (lf 62129856897071) (lf 8191093037137563779086) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957885309060) (lf 3391859) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446957) (lf 1135039057962696816) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510256153) (lf 135802975027248) (lf 6510256153) (lf 6510256153)) (node (lf 8389566565) (lf 8707601874500905631764) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022454287) (lf 711652313672171544) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515577) (lf 8855392013067104190508) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 1071977669606621276) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527037) (lf 1062958374046236698) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7084274890716363292816) (lf 1080980468466057300) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9298023808194401697964) (lf 98416625664012) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443547813) (lf 999895880608120844) (lf 16443547813) (lf 16443547813)) (node (lf 141303419248833) (lf 8117360116132747804708) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 86871083442310) (lf 3440961) (lf 9445804925813288452156) (lf 86871083442310)) (node (lf 59926403915789) (lf 9371954879332323426328) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353681) (lf 806234503990509600) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773485231) (lf 8707709957593427836942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677910037) (lf 3383707) (lf 1677910037) (lf 1677910037)) (node (lf 8855301943827497320616) (lf 8855211866882985787432) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832853203) (lf 108864268591164) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 114362498056212) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615247) (lf 86871888756766) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416524441) (lf 8855274923874838855732) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 990869989521211404) (lf 8657838175) (lf 8657838175)) (node (lf 141304358887615) (lf 9445804907121590779930) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528088969251) (lf 1144052853481914492) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114341567) (lf 135804450734092) (lf 17114341567) (lf 17114341567)) (node (lf 16711999657) (lf 140750776958988) (lf 16711999657) (lf 16711999657)) (node (lf 3178765) (lf 1071965573972082724) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p38496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146a8aec46d08d2457291ac5a1090d48ce250851ca2b7456c919521d8b3a1a7c24351d185321034173515ba43e4874166846d08d611a48d18089247a49040ad817f23a211e48ad92430c7e37ec7af80630ffe23c44119234a48711b4462920b114a368c4038062a2b711b42358469213237f47b0915b0c7d490691e921d243e49048d151d188da11a48e88df922b63d72920c089010648fc23c82c523e948fe84991dd1bf148f690e921f234648ee04492398b2e120a91bcf610d463d8a91ac2c5024a02041c391f3004211d41355233a0be379c918c27923b948be11f8dc8a34711b42359085234637d2916c6b3090d48ae2bb8482a453125c28e52278a1204ea911c6b30b2a121a90ec46d08d6487482f8de704f2468a90ec46b243e4684209921d02b6489c6fd863f244622fa913d21f2342104c2368063244b2004911c8f3105e483a90ed21f243948864678872a43f09dc13a8dfaa43b468420991cf11e6212c1738299010a008400c82e9047211ac11f921f1bf6372431f88c3119e21cc90e521fa39e23cc42582e9047e0b9c14c80850042006411c846d23ba018c7fe8807114a21d490ec3bd0632474e2ec821ea34311b48e991a11b6d486e43c8808a433164c27e9124a42f13f423b521588da018a909c2c50c5609ac0108080a4231a743bc8684a41f042c0d8520d919e20ca905c46d08d222f44788823024a0b14904c387240f18ac8dbc26b236e099a902c8f31129480e34e92018c561a128ffc4fd23e547f62de8458a3f7011c26051f9858a020a8fbd09b23ba37fa8fad09923ba37f28f9c62b08ed47c627e8570a3df026404151eb89fa1df48f551ed89fa47ae2c88570a3d30b148f3c62b226547968c38e24a3c71bc430551e18bb211528efc0a50edd477601491caa3b70e1c8ecc62b04d5475e05291d58a1204d28e8c46b2126474482e51d388d63edc7d191d184ee18fa8e7c801117e11ac31f8dfb239b00a487d51cb88d646628e4c7090e0a15d28e3c7090e0a15b28e2c19b081202128e1c1f30049470604391bf857602028dec18b232946ee1ca8136a373461404f91589053233c41451b783e60a5a8dad1b51c96065479751b58316060c71e51b383e609aa8d8c77d0ae146be3a587550dad46b614481f30439456e45e88c511e22294411880722b546668cc90faa35714748d4c5bd234f125c22b51a58e820a048d1c63f23434354031519f8c7e46768bf889a885710ac21d835ca3370c5c18a8024a333435431f5197847e08228cac2c50109464e1628080a3232294428518f82fe04d28c6c18b0add462e2348518a31346248528579215546262bf8585213d461e01b84ab08a5461602c802f00bd460e0c2818906b94606017806521aa18f28bfc8a5118945f601c8456a2f70dfc08d517988ea15ba33bc67708ed45de07884bea27f1c14202913e8f171c143c5517587961c8c3b35173829a05242585171901623c43fa516f8b2614ca447c88f08e545b647387f8a2d723cc45f50f78e0643da8b4c38321ed459e0668116a2cb0d1c1a1819ca2c721ec47ec8ff11f9458627d81730245457e1a98446a2bb027c091515b80be000c09151598246455e86c87fea2ab122c260515386ae0672441c883110a23ea42cc8ef10b121ae47f886aa2a3172436b514f83460c928a6c6930d2242b2874c6cd0ed1217620486828c931bc4324483d848a0cfc874883c8fe31fc442e432586120c928a5c7050e3a1e1a420c8d91081452643f88ed91de23b219cc3110671215e38e87668c9319243b341a390ae23aa0cfc19f06a6068a8a3c1b3228b20048a1c8f3105d23763f888829173236445c47f38fe6237435e51418ece0534298485791f2215a89fc7290f15217e3f9885f067d20fe43f88ef107d44f637c833686670c44199433786220cda89dc32d043d44e638c838b86160e2a89bc71d0f1144d6312913383e60992525c0e70231290e52584dd14852076467881c8edf140c09a433186220cc23b5c76f0d821daa898c70901da122c25f512f8de61db2896c3eb084a112619f90e910f5047636086cd0961045608e8347022911162248343088944ae5938b210f3a2c8a894cba117921ed45e65127974e2f443cc8bd2a24b052c2558530a247060c890c0a50269447e21c842906b92cd6155833f108a23bc4314b2996520d4c3c64b3386fe03b408d4b298e0a12fc366878694db447c5368a73098e29ea268c4d1166a2ce42638b2e89a3134459984cb1655134626884dd1651447e5338a6f099629a2533c4d109ba299a88ec03104e243ec88dc2e522332004479884aa22f0acc34151158a36444e4028899919e2262888c6f10dad443e3128476a21b187c23b483b914a20ea885c5050dad44261c981810265441e34c861f0ca144161518070a207142423b51018472434e01890d321f543fe34f8484a1fb1d0432050fb80b2018287cc6ab0ca143de374871480e3016c03850f585620202879c37b088d43c647c88dea1df1a3c31e50ed864643ae19f885521d323fc42f50e7804243962f58460a1c704140d950e1803a115286fc699090943763ff90db91e2202a86cc8f11045435e41288f31019435646288a5100d434e10690d1900620e64738838a19f14543708744a19b1014394839ea19708d42f950c983960562863c25304960d72862c5af0bc5) (ReplayFast.packedGroup 6 0x32643980c922b6482c935846d243e49849228741213616842ca927523ea49da922d261243e49ac23690910b42165493a91f5211520664798818a41721cc064915b241649ac93e909aa41721cc064926b0e82424493e915a9f770d4c21f40c98192456c4398fbb248a1cec905859b1d1e11ec84b52459d1611ec849520b8e76482c922847b08f23a32922ce8908fa4252905d20b08f649c4747520ba4e2425a7ddd21f0192456c2368fbb1bf6424c905859d23ea3eda905cfbb0192424c23c90991bf634c4699915b10e61cc469d85031ebe482c236846902c646e48c38f049a7734ec29752378952128c313520ba5163eda7ddd21f0192456c439846d0e76482c2ce859b1f7637fc84b91f5882647d4031520b90e61cec90f80c922b60b34236846b08d24a2c94392450cb247cc28192950d4648dc6ff909702c646e490591fd1e114a56240915aa48b1cec93e9244a52712ac84e51fd8c7a12ac01b91fca52300e422a528f820e4a36402920d03714a2e04491e4a50f3ed47dd84791f7249c63518480a13b00dc22c4d3b89522966251927094a7041c05c40c9819221cc8ad84fd243e294c745847d23e64262529c7310b1e13f429784970e76294c25584a9094611dc2408a591d1e34e469d847d0c4e427252cc6a3082611b4235928714b248540179181020e201c40088030b7a229447988e710a220bc40d82e905ce06c4060823900d60c641908e59007222fa942c69f09012e062b6870901ea13025bfc4e9036129666bd847d1bf9294e398858f09fa14bc29984ab250a12a4251928b0b1e1cc427e853302821cec16691c90ade15c42608347069e0d4c0768335219a2dfc78487150882294c52c4b7f8b1e13f42b88b81074e0ec452987c516fd4a2e0dd91e4a513239c40d4b818b1e13f42b791c90e6214bc24584c101da15c429991a3170207449438a59821229541d58a58a50f389423e8f069703121c3e481e694a70e9c1d88b7d14a613ac5c052859c8e3234647847d0952128c9388fb88193456c43987310b1e13f429780c924b713f42c7818b011247ee8e4856f23f601fa064d21f10e61cc48ad858f09fa14bc23680c91f6e37ec2098063100e200445288f310a220bc173829924b6056c0d884e924bd496e69984fd0b1e15bc04291fb891647ea064c8730e62456c2c784fd0a5e14cc06481950956054245fc1f3043d1fe63168476819321cc39d921f22b6163c39884fd0a6614bc236846b239215bc2b8848b250a104c0648dff1a72018c40388a5118a214431e82e705d216f414c8239047e021480080190042087c23b86fb095b18bc93f40c9891613f48e484970ef603240a8925b082611b4235829905ce212c42688f311ce22fc40088190ff218f403185bd1b1e041401580b90182026c0048319064204ec02b8dc9047207cc12c821a8193122c06984ad019213041a780470dae07e401252858b1e13f42b7848b0ae247246468fbb0ef64a0e254928188ee49fe31686d6a4fb1acc240527b836249e641188f1105949de8458741212549d67db87411f6549ce1629200a2df13f48b7483590f220d2938c62708ed49be08281b0a2ab1c248aa46278c52189c36b515b90e6456c933526d8316468a935c73b0e7a4232933d0850e824202930cdfb0e8237da92fc4130369456e90f887322b6498467e90851bea420c23d8e850e7642242cf873108d6497c2818f59242a201c3ff88a511e22314411863d058a16f4935815b22ba499c77f526b810a49a600c8454a4bf1cc423684690a6614bc0a58141092e497a933c14b24cb12ac29b526384d600840425261a43e1cc4236846909fa164c299852f0296050424b8df524bf3bfc7ac8063005e027c3ff880311e2239c411881b024e0eac05f525d88560d7438987eaa4b747ec0425259870e09aa91fd0cd04d5456e90f915b1bea3ec48419215241f104c8fac80111e620bc924515ba43e0b3427e8df51f6248542098807100222944798851105e0b9c14c809922b63a1423e91f3210d456e7d8808302b6483a67ed08708f2420a439d15b10e639dc82f8cfd1bcd3406082802b013e02da42bc4fd23d6215c2b84cfd88f6417423e906119fa340413c91cb004e00c40178fe91de6114c22a84a7095e173c36b85070c5211da439d21f10e547762c28516a39f142409b51b183f209aa8d1c599236121ce439915b08da11ac8d191cf23ba11ec8f284830b2e47d28fbc7850ae147d66fc9093234a422a8f2c59d09054776236846b1d1635ec8e591a5005e479474351cfa2b621cc8d191cf11e6212c8ee847d08f647d491f91f705ce0ba414c806b0c56496c90b876b24b207040e2805514c5496657981d700aa28aa8fbc87322b6468c8ee803d08f648fc2cb847d23ea473c479880d08da103420a91f724b2056c03682990c56496e351877d0d094966351877d23d61f9c2b887e90e42495e374876ca3bb3a2c8ee8d7aa4ab1bcc36b52538a0611da928c23f1ffd493e7af924d8c56440a925c1f304c549262c09247821606e28dbc6a3234316542404873a43e456c166846d08d6468420991cf11e6212c1738299236e18fc46188c5119e229443988070772018c1c38d7b08fa481c6fe51b79d1637ec23e92152132201c31588a510ea0ee41c391b6a48b425c23c909ca4872c6c1d18b10a4830dec21f523d8af6)) (q (ReplayFast.packedGroup 6 0xcfe433833e90c7219419f486190c60cfa3f7c861067d005e3f780168fdb1fb400b51698e0645a28bbc49322ed44de38291368f0f1c143c3478f8e0a1e3a3c4c7050f111e36382878c815f0c5c05747158e061c5219ac3110669432e38390ca8be71c1c2f944bd8e1212f2262c709098912fe38484be89871c242615135851644d2978c08725df0ac40bf8082901737a482c902310164bb604390f5809643d2975c8cd1147233c451406580b201928acc05902963bd40178065813e456403252e9850644ca405d059101639e2973c24f04394b4e01c91e0a19b00e425485df08b1206e28090cc9017208c02c803d0052017c3ff880311e2239c405881b00de056c9698f530ede006c04d80a51dea042405c92e5892e114a969c059007a00a402f87ff11e2202c037880311ce206c0b9906709fa164c96992dfa30e3bd2969c09f021202e424b85309047052c77a802f02823d4c04f80591a12341402f803d0ffe200c47888e71016208c40d806f22c2056c83384fd0b2615bc2b884b5021202e424b852f08a21c7437885cb0dad4b46473881b0171499e13f90f11fd5484e15a835c91a3229446850f184da43c28fcc5cb0bae1b5a8c6c28321e30ac40f98263226618bc1cf808295e31dcc3384aef89fa164c8c64aed83fa02da555c59320cd2a3e30b8670908b0cfc43188ef108a0aa2462c1f30a8520260a0876e90031bc43b345438c560acc132446d8b36121a111c7410a3503260858587037101860309058816b0cfc35e90f110c1018603192d300c64b4467e868b1002018469380b502fe484a05ad2d119fa47e4030d2671002018c9688cfd01921a2c16682231a4e018403d81bb02fe07144288aaa80c311ac8428df508da00a40308807114a231432085bd101221e444e88751a56349c23492e525be420428d851d0a86151405a8f51052e0b141cd8387010a0eec00c8049008e0c6445f8a1f84a20d7205acaef151e2bc40e5813d0ef2287c77f876d016a1bd45764223a5a2420a10dc223003a086a96fc1410ede007c8ca526790024b440318cfd0d161cc4933859f25be0b1c6938d2b25ce06240c2925c858f01241638080a5cf020c03f82c70592011c92e52df859a4b440318cfd1002499c2cf873101921a2c96f807b037605fc0e287e70ef20e7c555cf5115620b6455552df90024b440318cfd24ce167c398868b1a4e34ac96f92e59a4e01a2909c85124254b8e378876c8a1f123428752e1831e0d72866c4ff0dad2146866927290034b444008850a5bf140c69d480199fa032440052158016015a400cfb12106056c6fa9215100223cc417858124bd2146968885119f921a619f888510d14b4603192d125a54b7655b81d116b14b469688062a4af1f9c92b87e8a5a31a2c96888338efa49ca412c8f310491cde39b8832a36318b48d852db86ba012415e8084a28706e444ad14311294b6630986110b6a17ca8d5d1ab0c814b5e00c8458a5ab1c3c3f552d3a10a1a4c84452d1a10a4b3e3479086a59b161428d52bf8a12065495f52cb8fee343647988009a17342c686835ca5931ce44ed52c78b1e120a962c31321994b0e27e8530a583137c28e52bf826a4af600f807ea5771c9c3c552b98e8218fa95bd13f0d094ad65a18b3b0f3a2d1a959d11905cd4ac6160835ca55f165c24452ad86f63eec08d52ab826211da954c77f05921a12953c709008e130a952c37b1f76044a1cfc31308060e7a951c50323e501a6162862b00d14a861308476a53f11fc5d4529d93ba274c3ce89d8a537162428d529986260e7a94bc2c50c560992260c70909814a5639d87411f994a3e41180b911e2205a931c62f0dad496e12e8476a47f10541dc520b83e609a2901c4a11e2147d67a882c523a318ac133485390f2214a064c277019146ce24586d6a1db1b143b3505b8e260d727a8c297058a18ac8d948df91be1af267fc77d240533ee042801f027522a61c38873858a18ac9314851859a0b148f7482b915220aa3fdc6f30c4d0326136826f23d2401a034c0850d0a008491f406390e6032482f91f523a2018c82d80691bcd1cde46787fa80d31ce483185a10e6209e40348e7708fa11ec830905d0d461df43f38487038a468c01490fb08ea201c8c8915a80d31ce483185a1011248b2031d1d123ea032482f88730e62482c83187371bce167467d8cff08da11ac2338279251639dc23d905d09fa45bc297814b0282125c0318ef31ea2201c3ff8803005e460404f88a511e2239c42887ed1046206c8ae80b9017e01ac034817102de0d941728017040a0894876520b8b3a482c73b847d08f6418482e86a30efa47ac8b781bd0fcd482e2ce8089090e1a8c830847920ba13f492d852ea3a347d4064905f10e6482c82d8de708da11ac234827900c6201c40488a510f2231444e863d0b7a4a3c2bb91d10a314a3e39c927d20c54a1e08a896aa41703248fa8fa31bce482c2bb859b20c610748c38ef324ef4a3c8c2520b81923e8c439873120be47d4905905d08f24184166927720c6111420e85830d3e2e6a93bc47924e2418293ac16324d71604930c10b03654916083802b0171482e2c784fd0a5e3e8c2368de704f2018c40088f3105e482c831841d09563bcc2c5921f820e06e2905c58f24f947d60649058a3af06548eb51d1892e128422b80371de5456e3f391d10d09) (q (ReplayFast.packedGroup 6 0x2d4094868b20d234143ff90db22b241ac4698e7902fe484442891f4a4231ffc86d915920d6234c73c91b9810e0aec24d8080a30317ac341516189f601928acc68b1a0a3424346868f20da408c21e8d3b1cf2021c0c48185218e0ac41824d3b8ffe436c469c15b118b00f403740b5816a17b2455c2792399220e136827f118a3faa2f6c02900bd05be087811106b902d6094806920d21ffc86d888d016a167c836868d0d2641ac81188830b26419c2bb8d090bda05cc27d8555096641642f58465007601ba05ac12920d205bc347906b016a0b5e69d8e78816b04a4834816f0d1e41ac349906d23d6419c03487ff016a3d4c3b780a51dea00bc03382cd100645b43ff90db012600f40f0807101f60b5c02b40b5859a436486d80b502e601cc2c6c299240d05be094806920d2408c0b7858d110739e43fdc0870576020a2c6d06900d204a42c68f530a0647cc0b7458d82de1ffc86d868b1a0a342401e806f00e205cc14c906709fa15bc82c85eb096a1a0c8b787fb0a6105be81187ff21b6200c8b6868b0a22069c6818d0720d61a34836843d03ca078c04380fb1cf200a401e806f00e2015c14c82a504720bfc1418feb048205bc7a9850324b604da0b7c3f502e605bc896886911561634561480b807a01c2094c8ef239a220c0948e7911de05fc7a988f71dea062c83384fb02b6202c16680690ffe22344698577038e167c2ab906d0ee64164835804b2325234e8348d051a12456430b906b058a234c9035159900e45fc31f873124c9220e47791cd025239e440588ef20d2220c7a8d06b1a770b1469d4883900e45fc28881a70c2e18fc31e86df1ea223448c882e705ca19c41f783690f321c5c21088830e893d4614c8d3ba0b22aae0258084825323bc8e6812902b6202c16687ff21b643640398299054641ac9038f511ea634ec05a8aaa9ea30b34903862b255534ee6828d0911a70e7c39687231a7504a64778129101a343487d802f25bd04a647791cd11a6419c405806920d21ffc2a290d91ea204a2862c0a501ad04a68338d0902513d468359067059a01a46848299240e02d42f6cf530ede007c8bb845f20b104a60388073007641640b98f530ede45dc22f40b5870e02d427d806f001204a211bc5ed046d2b4687d802f120f449477a48d3a0d223bc40588d323fe41aa469c4fd0b260a8c2b88771044a232c4698d0d102a43ec000807090472b542a08ad08a8b1ffc86d880711a2016430b82a3044a01c4039854d001a2192233c173119e002403742258c2e0a8c33840b582b6047c0b992c520ce164c8f84069a0d2052c0a08ef51ea600bc04f80b500d211a411282cd0d2609e4347906d21f64564835859f0ffe056c86c91eb024e419c1c3847b0a8a39e482c8f51009601fc0e58109148908960a08f5302963bd48118467044a39e2233cf53010e16c493388f6844b119c04f802f00b2340c683803d00be1ffc40190d90fda45b4944915d02e205bc08480b700ae0d8c0fe8225107901a605a868b02963bd40a0802f20d223cc483868f20d601a44118e7880d33d4c68288f700d12ca682c8a6780964392483d02320d2052c77a802f016a23cc0a08f53104639e404388f711f123fe025807e91f30ac404148f38d1609b413f82791fd6408c0f9854320d61a34836843d049e0bfc14c82b11cf2017c478c03d0ffe436c03840b5a0d2052c77a802f11de43ec403917f11e611ac31f88df0dbe1ffc86c81411ea6027c23481270e3245741f8815b11e2408c0318803251246446818d07016a39e4025808505320b9c1728369047e08f41c5886f10b2218419180fd016d23ce478902320d2052c77a88ef02823d4c28888231cf223cc47bc15b0316019427d906691e74164025802f21f61ffc86c880711a246448bf809f11e6021431f88df05320b1436f82e705ca41ac11e866f0ce216bc2f287990e2e22dc458874491e711c430b8127115241aa411c82320b123c6834814b1dea00bc47790fb0ffe4364403917f02823d4c04f82cd101611a4235915d024e18fc46f815b0e321b7c2d880b51cf116c6043807f0937012c82c40b58ffe43640a58ef502823d4c8ae809f08d2049c1f8846710064a248b6802f00b2340c683816f007a1fb42d88109017202dc02b849b06c6089405a48efa0d209b413f82791fd6408c40581f30a8641ac23c847d20b2419c73c818b11cf012c472c2b10109238e189928091c301748dc48df80b24602032c02f00c923663149210919f01748b048b38e0a2ca2442c4eb14cd1c3638090c48bcb1c042f245e38e02178a1c7c30b071d0e2618583888dfb1bf438647778dfe1dda3bac6ff0ee90e36185838c82530174094412180ba0482093c05d024d049602e812482470174091407380b601ca191c309064501b602d806c80eb016c03a406f80b601ba02fc05900bd21c64428870908f2214423488b91de222a430c8ef10c121e647788b290ef21e443b482190f2208240ac8791029221e4798886906f23cc41b48b591b222d2464c8f911bd22c647c88f6914b23e4458486d91f221b2421c8ff108521d64528874915b233c483401791ce005a448c8e71121219647888648fdb23c43f6489f91e22322446c8f1113d1af647286bc9117238435e488991c61af22d9c8ad0b6511ce4458472910f22242394867911a11ca432c88708e5) (ReplayFast.packedGroup 6 0x214409641f183e20092372c4f9024919ee25386d6825b41a405a829b025a4732319c8711209186601790fa853709e44419022825b41a430c902304f2201444c880722fe01a4832812d0aee0a6c31f85df88e2146a096c619204641a413c880511321ffc86d8807232245fc05a806920ca069c6818d07025a0a6c31f84710a36177c3c8867b053218cc90346e1827a4312319c06700d2024c34e89f713221c8c09e9299258a0fe492b45df80d241942c2906c853704b430c902320d209e43ff90db100e464490d80b500ce01a483281a71a06341c39c87330e7e41b433d8639053e0a6c034906500b2340c683888f11a63d4c09e8093121904b630c902320d209e44028899100e45fc03490651dea04b431f8471246504b630c9069016a04b414dc6330535173e2e785df0dad1b7e28491a28cf701cc03882e505ce011402183ed06d21124210429b80d24194834873920da408c13c806701260a6c14b869d13890a6e03380930d3a17644f8412d80d2419405a90690e7241b431c873f0e66186481182790ffe436c403917f2436196402c8d031a0e18f4447844d001a112c03780711192222414c829b053e240445b88b50bc6234c3ba92071ea604b4497892d0cf624c2096c44d1dea340c683812d2346419c0ba87ef06be171c0fd831f052e0cc44a14619816a01a430c90688c3712bc06b461980b2419444186df0566186c30c8471059a201444c81a71a06341c69d86e50aee146428d86e10e7241b421e86a515722a5456283f508461264411c8dd0d791b96372805911061b7c2388805113245647a991210a12419c49286e522b23d4c890850920ce142c02c88830dbe1ffc86d873920da23143528933097a208a372c05911061b7c30d861908e23bd437288e31ea51b96402889912a2220c3ff90d9100e45fc6818d0700ca215c0b981710716419c43791330c861474372849d111534ee02c906511061b7c30a82b325d23fac0188471100a22643ff90d9100e20ec69d813d1ea645642bb81d303aa146c39c863320da1a942cc830520ce08e446791b9802208328acc05911061b7c2388883100a22643ff90db100e45fc462817320ce44cc321851d0b7a125c84e51338e621ce4836843d0d4a43ae3be87e69a7741944718156924b15e428d48e380b2220c36f8471124a238c83349518aee43aa492c615056611c4402889920b224cc28d857b124924ce30a82b30e72249683686a52301238e40288990a12468c836873925991b7e166880722fe486c0d38d031a0e18f431f86df0e721ccc836843d0d4a18e4447844d089624cc4a886bd07da2374211463989e213cc8d19066816b02d42a2cd3b0bd90b5e86c84f911c6048a05ad06920d601a48328d031a0e02d48118279239a0a8c13c8617100e1ffc2a2917f2322234486d863f05ca0b9c112866f00e201cc39c873304520fb41b48777008605de4308902816b41a4835806920ca02d416b85ed059a185c02c81a71a06341c40387ff22fe18e431e863f0dbe1ce4399906d087a166483384f310ca113422586bd11ba05da483c03708a905de492892902ee108a31cc80711a2185c02c827f1fd618e414c82ad055e19c440288990aee185c6828d031a0e34244838ef5006a05bc8998f53014a448406b84f1092e1462899c80511321ffc27c892b0a32146c38c83f30dc2234a483c577120e419c27990eb8942146231cc27f1fd607cc13687ff00b244cc1318475070e18e477a91211ea624ae86c84f9024e238e00988648c7309fc7f581f304da098c1c391330e5611d440288990ffe43642bb80591a12215c7a98135015a238c483906709e6219428d86390bbe24aa483c5770b3241b439c88f78942147a42bc4f9013e049a16bc5ed0aee41a4835861700d2419402c88070ffe20148bf90d911320b5c31f873920da166483384f310ca146400984a1119e3bd409e8f5285af41a413f8feb04da1ffc86d81d303aa00f40388299049e0bf205ac06920ca41a416b85ed20d6185c403880322fe23448b680b50c7a18fc2de87310e7241b421e81e301f600a401e805704721ad430687e70bc21dc433542d78bda41ac834861700d2419440387ff100645fc8b6928905ae18f431f86df0e66436c83280591a06341c4628029007a01c415282a711a63d4c09e885691a7436427c8865089a004c22581270d7a21c41c54857a0ca340c6838ef5094204240608057017208141b1832301ca43aa16bd069016b09fc9698fea80d341a403480b511a61a2c16b90230d261a3c836906b10ae39e4030ca6700c1215e2cf8d051a1211ec82c90670bd613f43be856d0d0212d48b787530c4d0b5e16b80b510ae39e40c5906708f246e4835485785ae056c05a846920d211f423d906b20ce220c48342d791a602d4834885720461a4c347906d20d647ac833847b05ad23be025919490af234c34580b500d2341468485b11cf211f423d906b20b2419c2c984fd23ee15bc25d90c70bd645bc42b86e923c5234e05a846b20d223bc8ac88d31cf205fc7a988f71dea4734403917f23f9241e0c1859309fa3d4c0328906a2b302d483488d31cf216c4811806324621cc405a804b010a01a48b7906708f22b46162906a91a723bc05a846b00d241a423d90670b2613f4568880722fe18fc398916e90a3056c4628129901a34348e640b58bda)))) (q (q (ReplayFast.packedGroup 6 0x4bcc811906b8ba6115400c90e520d611f41518942a5e748c403052df8a1a0e7409c52d788f6202a966c2870ca145c6031917100ad48ce23d9232a5970ddc38a40df8046087206cc0df00360362955c625050e0992934c17f0109499e24b829aa4cb142c36b4437810e1fec15d82c7031206148c190c7086e0c122e2c8b7114a171292dc64f0eba206c23b525982fe126a92ad2cb00bd48ce0b9806ea46318941438924a42309b4904c6250ca147f614586508b9b115422984770b9a176c8fbc48d0a0e1b5a8facd0d21f547ae3ab864ea3c712442b284bea3830dcc19a51a38ba611dc230845f08a2193c2f4848b0e4249528adc5d324d243928acc0390bba11628a8d0dd21f544ce3f587e921e31c743c750c5810206ec0424f51880a1ca43c748b98ba24542431c8b910c534ee03f804706b92ca624584be80c711f40314ad18c3e1a5c3284ac58136049a55cc4f9024d2a56279851893e312ec07c429b89e60a6a4a8d21b00bd253e3ff805e929b1ab42ea8650928723c42f649399a1a017a3b4c6f30ed124ce01c85dd08a924b62c2851e9253125c05c49258d5a174c328406180c237a248bc72d073d03ce1ae80ef01e6009248ad0db00dd244e414881100dd241604f812291e71cc432048e38e721a4c32148798bd6117231cc23f005a00f42c645b18a1614341c6458d8212015a2a2c4f108ed108e2de845481fb03f402b429b8af21462096c7390d2618fa063c1eb24b102d627891f280d302e4274851880c700f48824061a0d201a48328063016a0184063906b025a2ca473c412d818e41ac14d815b08d611a4345847b20b2419c0c18f53239a1ffc09690db21b2408c0918693001241b4036877d0bd60a6434340c788f211f4833818b1cf1018605a806320d2031c835829b239a41a403180b5018e41ac0349065084639e43fd80612045108e063906b08d611a423d905920ce108c096902288471a2c349906d0efa468c2f584750d0104b64028899100e45fc14d812d11c5031e347847d204616c473c40b5a0d2031c3ff80b51cf216348e640b58a8a02d2063c0b502b601a483290db118a39e40c5817f20ce3d4c2798878816b031c594906900c602d48e68e79018e018c3ff90db08461854345880b05321a0c2f590588847201444c880722fe031c834806920ca018c05a90590c72108c471c641245216f4423d2d721c9108e83480630c6a01643ff806920ca031c40288991cf218e443290db016a202c46283f50846024c48989170bb20a5a211cd071a06112c22687330e7e1af446e88470e7241b432c81a7059a10f42118915128a0bdc49c88d3844e0aa231cc4f109f218e47a9906d09361ce477a858511ed126e09e9120818f41a4031906b0d1e408c2d8806320d202d406391cc871b47e422a40c7900e45fc73c806320d241ac346906d0c2e01a483280b50936031c32085bd0032201444c868b20b20e34444d1a70a390e36026804f003e13c427c84f31ea6419c44485990ae215bc3df845b0c11031e347868d0c2e01646818d070e621ccc39f80c71ea6007c3ff90db2436408c836843d0d1601640d38d051a06341c684880b054e4164027804d1112223c226844b0d7a21c446e838d0846253449489150736074c92e48899a0a342427884f30276419c1cd859924b9126e403917f00c641a4835868f20461a34836861700d2419405a849b0c8216f440288990d164164444851d092e115c01b84a11de922266828d0909e213cc83385990ae215bc25d8781218e118430985ef0f7e497224dce7900c641a4835868f0d1a185c03490650c6a1ccc39f87310ffe436c90d902320da10f43458059034e340c683880b054e416424d888f089a112c35e88dd08c2108c4948915129e074c2fb87ea89371cc46828d0909e213cc83385990ae215bc3f5877b096a1c3c36b82438bd211820b8c2991015031e3ff82d702e2234a05ac02911e5018e83480b51cf2163424d846900c6062c833847920d6416402591cd02fe3d4c0ad87ff21b2049416291c12411018e24d80b51cf216c4811806300960214568806920ca41a424d80b51cf216c481192310e7241b423c90670b32018c0258085053216348e6880723220b9411f8feb05ce1034121823908d645fc31e85bd0ffe43644688733034e341468482c1057a031c77a88891ea614242b887710cda22d62f08460818f07cc01a816f117e009406381e29113457442b83f1071621b6210886d10f9126e83480b51cf2163403490650936056c0c5817f20ce3d4c27988790ffe47322c6c2790b1a408a43cc06920ca41a402c90d905ae049430b838720d60b148ec92070042470224dc0b51cf241a42d8902304f24734834806920ca02d473c8f51100e45fc73c85b1204609e40d386170c7e18f439c873f10f20a6424d808490f3201c46891910ce219bc17282e70b5e090c11f83ef084221fc43c85c68937126c73c488389ea222a428c04b053202122c6c08704fe3fac97890f0816b01a48329069016a11a4235847d08f641ac833829b10a2220c0ad81831ea647343ff90db21b20494091838700121634036488388fa41ac14d91cd08d611f4835847b20ce2144811829b100e45fc8c8863f0e621ce4836859923461df423a869d22b5214614d812d0c7e231c90d91cc825b1ce4899859920d902d683480b50536) (ReplayFast.packedGroup 6 0x929f5c4bd14e54fa625f845ca7cf0c540fc881a905320a440290fa866f1bec19b4a6d94da375a9f2c28104fe3f629f1d3e3205209ec7f153e384ea09c47f853e184de37425dfc03d00d9240638b91350e8a22c44804a73a7c22efc53784e714e52efe27684e9177d4f8626784d509ae29ea55ac2d5044e44b2559ca4d156a2acc31a8ab6949b09e413982771b8d291e5268a490c6a291a9b3c6dd26cd235e47688d6977321ac47a4bb588ea2ece38387050d0129b613e8dc4910b013423044d9806a0352269c0a301a9133653684d9110a134c2668bb8910b2ed426f8bbe89b3139444284d917654f7e25093d8922b00f448a87fea7bb1e442d653db84f21a3c31f53d9a30a4f5e8898518a7ab1d049e9c4f90a354f463b98556a79f14240c1856ea79b13e448253cb8c4a09a29e4c4a105354f1e43b889ca78b05fc03f53c3865203529e0c139277f008c1345353820a027c05c881721b643649a953bd814a20fe1ca81388e431e343c383430d821c52118c025233608c41ae4425907e109238fc71f0e4211da9ddc38302354ee6164818901054ba631592e8a76f1b441ab84b90be54ed60258080a26b1c5c3ba47238f82102433e913688031bd439192990686100489a8332a7671e649d8c3ef084119de33b8788a75f187c32953ad8e3a1e2a9d5c45108a617d49d4c01908c14e9e3558480a47b13cc91e537d80b605cc27d937d00dd4b9e01c81f30bb24b9a9d2c03104fe43ea978c77d0d0d4636978918c90b745e42b6840b0f1121061028323048a210442d535fa6be448221bc6a1086d4e8e27e856ea743050428185308cf712bc33d539f8a0604e29cec4f90a314e6e44c8516a24704f489152fd8cae194438f92fca733174c9494ad18ba62b429cbc18b00fd4e5614d84f308e5188e01c85d908b11886311862109524e4e25186d6a723042405c538f8efa15ca9c6c7570a5d4e2e014863d21aa43ea9c4c18b0ff54e1e30d86d6a70b436c4245383a3220ba29c0c5910a654dfe28481a4a6fb2054447537b88a6117c9bcc4a3097d4bd631592f48333066403f53778012015a992c50726494dd6283850511714dce1b980daa6e311f4037534d82164d329b7c55526db12cc22f536b854601ca882c47d22094da639c85890a3d4d9e1b386fca6cb1dcc50d53638a6614c4379871f0dad1ca604f906a880b1ca42028788a6c31034182535f880604e2224c449083d4d7624584b0a6b705ac2be932ea6b3143428588b888e722642395357952a4c8c40a889c8e5f1dec397532790364c9a9aac66f11a2204a9a9c03d1fd54d460af88c4a69f4cac039534d807a4cc29a0c68f11bd4ac607a84c2a1df185c877521389fa443a833c47910c93bd603f8ef501014196410889ca0b30af49584fa5899a06ca7a9c19903360d7277ac407242539e624984c0952b15f454a4de9801202e2059c145014a04e2030c0b31cf237a40308fa50052042c77a90650b0e017c402920d036641640ad804b26813bd60308fa5021637a40598e7920b2012c77a85ed100a48349a080611f4a056c0ca81b30b02419a77ac0b31cf2416402584611bd201847d291871dea045408580291ea6054404f85ed10064a2405c849709c211449a5c5f7142d4d2602591c2a68f13f429744b7896e12529a2c0a7268712d424a534191fe02141588098a67f026c00880dd0632083a99ed2df0dad4cee43886bca5c30d0c0d0506b82c613ec0914aed95da1fb2834c04700920d72811c0390a1a142c2e784589a0f064c9704d03a60211da059c0b31bd241648359231204502ce059906500c23e942c38de900ce02442f68029007a042c3ff8803100a4cc486d916d2512483444c906700ae03240d983ed02b6057c0b28f530a124cec01b8d0300e211a497285189a0710341b4823920ca01847d2858720d2340c6838299044e0b5442f902310f60c1420f86b50e721dac2d689ec922713e40af891302454cee0308fa520ca05649998ef4a673189c88153378d0a17d434453358efa16b2999c1350136294e2508a52a66305ac2c0932fa6464cb60d9932ba41a2042994c04f06b94c8e23d9322816701847d28067230e3bd405981070122457608a895c9fd7057c8ae806e9a13125c682c09f017102ce8c38ef500c23e946f491850ffe00bc4019289007a0544083916d00ce0164048811525a6015c7f580b308a225cc24b81fd840a0302059cfeb1dea01847d281071216140c6828d090b96175c19c896703fa1fb4059896d09464c9e36b93258c5e11da991c16b00dd4c86037931fa1ba017a98ec61f22054c6e08a810512b94c662ee9292a62f0994134822d08020b2a98ac57b0a2d4c4e05c805f2623207440244638bde118a987d289104d4c3613890faa61707e42dd52cb8dde4b2a032c17300c94c261568264a60f11ec0b98072a60b07dc01253038bc21192980c62325fb188436b52f781aa035c37d8332a5e71be419c506d813e233a030cde900c24bcc97b902325fa419482c804b20d94bfe90d888ea0db341468485d3126611542288feb006e125c138823f1dea18644038805232222643128477234613c434586a90a3a146417487b120d94bf60308d051a124164025846125f717a497cc5d308a2128c254881b0dae188c23b52f7a5da416297ac2c504d5221e44388a0a5e737a40308e7920b2)) (q (ReplayFast.packedGroup 6 0x419e24584bc956713cc83340b595664a6483a827f006243ec403880522fe226405a869f090215dc28c849708a600648729062956718c494c876b03f60b3414b85bd0d3e12142408455006e2acc0e98158a53308fc0fd8631059a0a5c13f803121f6201c41d92990b7a1a7c24084510a4e14a45595299841a07ac8f9862b0a06140494c8264816b43bc05a907ea92709e4138907d12663fd2997c16b265d1dd61f9871b071618cc3ba41a3a926068c9b3549f814a04ca0f8c04f03e152763c6913f07fe0f8aa4dc67f08ed4ba615992e8a9331c643a243258dce0c92a3dc3f328f5525e4359138a92b1b8c19254938dba0c8a3e8c7d106fa43daa48c0e90339523e0a69484a91b2164192548b88121e32a44c7990e2f1c5c3bb4915922a17b2022c04510fd19c623e8670a1a3434410754878b26078a8abc4f90246455c8e654858eb614caa41c71b0eed51ee38d85470eed1096a3d8122808b010c0228860848b0da42128244a9030ddc19a547f86ee1bbc199547da4422012a3dc46900dd51e68b68056a8a31d8c329511985ce446487d52eb85d244648e6418d8f0206342b846738ce64bac2a948a7a8a2155240ac815114d04860af8073101a3434412805f00060482a3bc2e506d20b9aa3ac031261920fe281883ea8e74c4405c54718ec21b5aa34c4fd28d146ee2818147237551be1ae90590722098aa36c23f04e20ba29dec39502652d760a193bc807f00fc5ae546b807e015a193c04b004909461938251043151a62c78570a8cf022424154658216015aa31c06305464e12a26d44d23b14ffe23d93fea70b4e141725461a6562312562c3871589517e20980c8a8871054a21545d86fe0952a2dc35704a951661ba8330a8af18ac34446718ce201c2a2ac2bb2769514e021816500dd19c640988d10ce15146453881500dd513e13180230271513689f8688a89713e40af8124966b0fac59a54498276008c13154478546511688d91cca8871cf41dc5441815205f409a543f865a08628ebc14323ad50f688991cca8770a5431285cc838f02140e38080a8731d0430b919890d30c2c1f88868a86f08a42f2c5af0bc950c61e9876a82d305a44625425872a099aa0fc4810abe21e29b7c6ab09094bee145920aa5f313e40914c5f8afa13cc1114ae989e6223486d857d264605ac01d936e8b9b07cc1ca82688aa31cc431d406b8b9a154478891e525f2200c8b680891c5e11ec78e84fd1e0e3664014803d011a3bbc2ce84810d16317c63092fb003200e4230845f08ee3b8425a85b926c608fc88e81bb00ae01ac27485fd15d14bee2e685511e22479497c880322da02247178d99005200f40468eef0b3a120422a941f00ae13b427486010c062ce297ccf110aa20224717847b1e3a3664014808d1dde173487d82792849154678885cd2862163c78e847b1e0e38bc025845f0aa211fc47f80f5097e128c9d545519e221734a18858f1e3a3c1c23d8e2f009611842cd8f2318be3184242808b1dde154434992fb1e41154678885cd2862166c7918ecf0b1e3c7423d8e2f1e0e12140458eef083a3664014804b08be22cc230810b022a15dc62f8c61151215440db85e9105e4be46868f21286b09e487d5431a8623662a19c5b7264a1b5aa18cf11090200a4767805f100a4834788810b0d6e1acc7778f23285f1074a04542d894618b49b15425a4263c828e5c279239519de39286768b9b173478341e780fe079c0238049085517362e68d98a42b122c53ac0f5097d173653a80292852125c2e68f1d05363c5a53ac5cd1e3a3c5c53a8f211517174c2284a7588a6009c23d8e2f1e2211ac22880390b7a3664770827f151643ec4038803100a45fc8b6920d0c8218f439c868b1e4612142d0808b1d9e0324777810b05c2485486945cd9e2e173453a84531e423c44a1285770b2a3c8c39c8d99004e11a4a15c51b2853254444e54259e42509401c8ee0a84f023424454259b32009c545c27f284a3c4253ac5cd1e423c5c788849714ea117c25a84b10dee115401380391b323b8413f8a8b284b120434591cb0e7249f47914a8b8aee509253acf11023a17347908f170032115437b84b1096a11742fa85f70902165c2ca8ecf022a3c8c9f8810b0e7229d426a8a8a892b02b424a542588d24f5e9eb90faa8471bcc25845cd9e22317c630862508ee173400c845f0ab64e9aa10c18b11fd507e11f91e11dc150768ab805ea83710b417f54198eb2195aa0bd3d72399118e0278462a6530134994541586fe044aa09c4670ffd50460ca813a970f0c845c3540f8d6e184a5aec04110bd13965b384e516b950360f98220a81722fc14b54098b1606e2a03c32114115016025845e88870dec221540386a60d0c08d4203840608141de540182be23142348122939b0e944e653ff82e623129fec27b21f54fee26a89e2a7e3149c3798764a5ab102c3c64aaf955e2ab41d18ab09053027c0178829024d2d4e189831127e12d469f18de0969f1d4c96a4b4d829a0f8a5a5cb4b16b22d3c1d18b5296972d2c5a883ab16992d2e1d383b116954fe69628684866f034419b40eba58a1a22073c0eb01ce009294cc26905864a629fbc14b095600dc06e53f5807a306a9f9c2bf05860d7229bc14d0eb614da9f8c14d086a1d6c1f053ef8b96179c9854467a1b2436c23d84668b93172440d53ed81e2) (q (ReplayFast.packedGroup 6 0x1c243828572aa5309dc3a08642a3d305fc8dd40eb858a07cc07591e891df062c47751db83e6476aa93c13f29251f0e3e19136aa4b05fc404552387ce09641f040a381460092a90c6171565547e3a0950aa28715f48a18c5ea4f7058c93d87289153056c454484fa41a213aa8ec9d713f21e361ff878c81d70a2407591d8a70313f49c0551b870e0ee2a8cc6170c7d178e2c8852e8b8b16bc2e285e2aa2f1c143839457858a515aa8ac7710d114be602e84fb110e540a0d1c3b103450cc600192f8842b08541b983d70661544e41292f8960f050c09c42db85b60b44583543f83e650faa88c02501464162097c0ef025d50fe144943eaa1f056c428540d8512503295cc27725714af60ca92bd02755406349841d2a02238aa86c89f0cd5542e0dc88950a3d542643b88c6aa0f20ec05ad16d0169287e07480a90edd08de0fb82368493092450f5505815204eaa41c63329054a3e0828729013e4a3aa81c16309f61552a80d50105d1467e62f8741233d54068b5884aa9ff46bc3f154fd814a050c26c54fb8a0604daa6cc05d29b1531628494c4a9f30e541f154f7a6c611daa7ac147026d53ce1ca81a088070ff421f412f880604bc0d054f1883a0ba2a77c57d18be225492f54ed913e2122a75c89f117902ce28180b2a9d3162420b81b481bf006c06f54e782b253140aa4199808e0662a72c43107cd3bd60248ef4a9c71c1c384804b08c953860bf8136a9bf10c421e8044a59b189496654dd85265142a6dc64f08ea14baa6cc4fb10c9535e27c84f31ecd04960b18124a9ab18941588266a9a70c5c1898138a9a31894327547d8a062d721dbd0fb28fa0edaa67c50d24c90f1e11083c70ca953360118132a99705240bf9492a99311d432a540d806a0cb4a0654c78316020aa62c0a502750cce37c83329a77460c69d54c38e1203d41ae54c187be04ac1f34af188f22bc210dc32d043550e61409438956b0da455a537d88f64df2495c05d12550b5e02e82d6a3f723fc8fd549da2965272032c4fb00c908963478224a34b01648d25109805a4422185c2810615068e1b381a2831b16640c6535380564d4aa5fc28123994f9613c93e4a31b021c8c65489809a27c22d9c44d0b65520e1f79488a7df0fcca4145cd85121732973c62d27dd14de2cf853688030a0c97343c7878e100236fc1830dbd4bee31292faa97b18b4985433786ea0cda8bbc0ed22a927fe384917693fb27f44ee87ab13fd52ee281910ea97303a40d254b78eae14caa5ac503028214caa59c41d05cd52c61fd82caa95f0dc422354ad8d1e19baa55c6250ca552a62798554a94f056c09d417d814a41f4218813d16ba0e541428475293e09a41ee826702fa008400e8329046107c601a81f0a94b056ca4954a38566509242ec85d0d01528608480b6a78705bc9e15493814a4ef2a32c4fd0b2614c2a1fc035287d07c619681f102de13628efc14523bd507e35b8484a32f166c2405109861a0c248cb430b86160c243a083baa0ff140c0a38534a0fb04fc8845075830641d283dc28507220abc13150758a1204fc09a50638afa13cc9ec502d8b1e121a7fac6b109093ebe1c187149d0711ec0b84df3807a4dc2061c0c30049348629184769a3f00f4991494d89e6146a148c2910c4a25324d8c08b21e9189e0828d04873f00b4a3240b580ae002c10640458c4e41f46f98061008a0e7c816868f20fe02d483a439f80c226c4046808b1a423ebc741934d20f5011603089b11a3e37cc014862720fa26c403080451a4240b4a1a880722fe09e4831808f00964b4c5338ff5052e41fc11f911d21de0a642de808521c24c940ca839f04c53486046808b1f5e348474140459be6189c83e804504fe41d2022d07b283e3a0c01e80611be600a487d87ff21b64c8c0228faea83f37cc014862720fa01844d8808b205a50d4403917f04f2418c025845f25a6299c7fa907f047e447487782990b7a021490a8450936326c403051178c561a8488b49b19362418a83ad2d31fe926c66f98627090a1adc9d5902d20ea524c2fe85f525223fd414b823f136141d6230845d110a012c2458e83097e48e483a53e98b7a1142891c50922454ece2e984548c4f418c31380609a47189413246278d56189a574c47b15d1189e24286271a3f02240228e828c4f4ecc3138625090a348c68f808f0096468a313c6b1090a37cc046808b0c4e3a0a9d9ca8b00c24ecc2408521221d4ece3558060a0eb4b1c3134d219be6019c0d380910c4e34762c793b2922f04c448b48a782d611ec2be84f3114d189e7d7803d20ea347469080290bda1ffc401880521b645b4906932320f6189c83f847d00c601c4a298169054a00f408580c900ae0da422453b38902163c24186eb8d6e023a313cfaf0d3e00a401e8d231a3e042c83180570472507c2f588790d02184430684b50dd6189a77ec47b00dd01166f993b3090652840229075276648e483d84f30aee418c9d5849727b23bf401b84a708aa17d444293e8a94312149d9c08d1be640b4a498029007a43ec3ff90db220a41fc34f84810b2e41ec23d880b053218ac34185eb20c501160228df280e7163c2404045a30e3bf40178d1d1a42069c94c868b0d6e1aac34f902d20fa41fc1519493286a185c23e88070ffe45fc8c888d121b64f6ca3b82e7044a441403993b307da011294cc59d0901) (ReplayFast.packedGroup 6 0x11842f79405230a20149068803251245b401581052ace58b4472856b032a054c50d562d8aee13f426d802b020a030405c83190136002404f80572c6208e4b1988e4aacf15dc8c288032512351c85595671ece588e04f84db0171559e02584610bde58b233ac04b08c217bc2f0940529c64614402920d10064a248b6880711a2041430b96230cd619bc14c8aab02b603d40d981b10f4a0454b1795670cea1ad4b1bc587214958be8c28805241a00ac082962f0d6a49ac8555635a14a15f48555623809611842f785e1280a538c8c2880325122014906916d100e234401581050c2e1a2c346962f0976559cb13561d86ba1c4c30987e3070a17642eb91af0671559e08a802b020a15dc33a858709b634fc85280b92c3a447c0ca9623010a584c38982992acd19d62bb802b020a196427e84db018202e418c809b0012027c02b82392c6258cc04291ed05321dc433a563382b606540cd81b118de530c2068713070958c67b68195027610142b8562f80964614402920d10064a2432c962f2156589c6a3804b08c217bc2bb84db0172027cb168f66ac5f4614402920d00961604b13562da266063c47251338096538c88f96230e2644cc3f482b708162aaab15c2b12c530a14a2756278366056c472562582b649aab11cd0706ba0adc04245d1a226147a2e4c5d10b91585e9029616ac430ac4a1f536184724d82b0fc0370ba61ab422c84a725f9086e12785d90435587604f8f64ac37065404256198a1206542b756178e62147a2a8c5bd0aa1506635a85d32831178e27e85e2ac2b0e541ef5613810a0bb403f455782c61ca427d8556aa130c8413e873b2a11584624b8450ac1f206c2c8852f0fce128cb06c77b0dad582e1428302ac130e1c09d560782c64582494c92908a157b613f90d18c32200c9448031064257b40608011092e4fa486856058a12065409a5459937a51644b15603832a5312b00c0a5160d57fe27c929a8b6707bc2d955fd8e725602acdc28528495426acd95090c852ab65029459155957ee1ca8158abf31d0428f544f8a06051ca27559185065642afbc75b20fd57d630c95f3a2264f22a6ac28729a94ff601893fcabe30b5c44955ef8d9a1d9aaf6c0332bd70c8405b55e98642083a868c32121a243ea5f0cbe117be0d72955c2b12555155e41288a10aad4bde3b98dd481d303a497b5579856255e2af3cd671ad20d72874c6c521d157966538ca906b9578e0a98982abc344f41ef55df8eb65582a38c74f28e157760a38a1eabb7162484f55d9850a099255bc3b1156d575e1bd8116848f26444c587a3132d037e12380deabab4dfc09c55d387ae036aae8c09b20e9091e126824706b9573e1ab8345022d5736118823306b9572e1ca83dc80a308240048051016d513e1ca944ea4ff0e5409d4b4d8a0605341ca8b4d02721d3c3b08023015a49fc13443f5807a202c037822707ea217a329c2870ca557262ce9426a5fb0a4c32b875f25f94b3635892ccab8f1cf491e55c582c638eaa0cc2932831570e23a8534a587163c961538783f203a49c355c18a122d72adfc47504d10aa642182a8ab7b1d8c32a54dd8d5a1894a6e55bb853208e417f55b98ee62d029e8c47d09f605cc9e855b7966e2cf43d18b20ab6b1dcc2a955b38d161ad4a1c90a4a243050c89055b18e0e1c0c30855af86220c5410c55a1832a01fa41fc147107d50fe14295a0814707cc83d943f048e07cc01a943f049a0d7499480a2ab5b16e423b55aba1ee1c543768534ab53447c182554586225512ad3c5770901569615991d8ab471d6c0a852018efa0acc900559d8d6a5672ad0cb5d08ea5092acfd14500bd567621982fe86071ad42198302ab371cec20b83bca53b1dc494e879f0f4a27aaaccc313062a09aaacbc4f10275565639d9518ab27021c15894c6ab23021c8c6843105620bf2ac7c5eb10f22214340885d097e1b343c5558d8e725462ac5c28505fd150e1428542ab1319043d7863cab0f226428e55858d9a1d92a5ec5e92979560e12382ad05f907564f681d513b5560630b868d0c7555fe2ce8532aafb1c14343557b88e2145aabcc28505f955de34686172aeb1cec8cc55198d1a546210dc28f043555ce24b86e0aae31c0c38287e8aadf060c09f8395239d55a6ab481e8aad70accab5556981d2079291ac6b924690ae635a85eb2ad2221415c90c6a46b023491a55678fd218443b89566aad31ad4ab4556da99e04eaab5c28506054bc62f592f0aad317ac8728611110a013c389835d05730ae43bf8686a22f17ac88b55678bc219d2ab2c59b24e14a6e39c929a88db1acc23655638dfe1c0433555618a06051c29954fd865a53f2aafc59b24f9498e13591b124c54d1e2c79346aa6754cc25f4fa588f2540a263c4c71f4955760ad816323be3d624a6c57d1299556e04f8f44a9f70504a7d55598282140ca7055578e724662aaacd07155504be0978024a83b50748355553883a06e20fac1f5004952ce34994b2aaa33d4409b554f8a0604ea32dc65b0aa5446e88d9434aa9b06540a8554b8bc219baaa4c2711ff9551e3178264aa7705fca9d554586e20d72aa1c313062a4762aa0c47929b154fe124821eaa7b062c042553b8b9a0e54a9cc13f08ea04daa9bc6170cdd54d68ce8642aa67122c06b553182b623faa97c4b302b652a2a96c07f003e03541b881deaa57))))) (q (q (q (ReplayFast.packedGroup 6 0x42042a8810b0192161c0d9815b02c2057415880850076015c334c3690476112228dcdf50052185c140805f100e20148bf889914b6422401b851b21021d0432085bd0b0e19868d395f88a3712ac94984fd0b2216f4479852e800f0adc6fa8439006e420c32c8cfd0052016430b800700c2086c8c38ff7210209fc2f684f30afa505c40387ff100a219424b917f1076220444c80152b1a3d6428d9089014a050c35a80dd125e0c6431a820e800f420c014800700be4204402955d241a49aa003c28100b2185c62f8893113a2acc90d800721f515662559293029e13f49a284770a6a16dca3842b78cc20adc21c810b006e2fdc02594e3230e50142308e010bd217bc2c3855923ae12ec6d284f9114219a413682b11556056c0cd81b3218e20bcace920525363822334c4f9280a185c49182b1050a2aac0ad85610ad60b5c5a4866916d5248e45e88930c7a46a428c48a1896a12ec5fb94e30d161a347048433150646bc53046618cc20182440d0d92a82004c8354661856e10e408591871c02161c3a0855914ba369427c851b113a20d43304559856e10e48c38e01009611842f094050966185c32c8e030b4a11e42ac88811c12369435a8922910315f40b192f92a06004ca8988a08df302941cc8b06856f10e415b88808aa3554413f958c856f00a48c3804b006e466ca718617280a118425d85ef00be201c8bf86f9150216b42b0855f0d6a447c5559613056e0d7438986130aa21f8a540c02914ba017c4028899241a200c448880722fe012c23085e90bde501425a84bb096600dc8cd86171502086c59b86b50bea2d3c22b849723da554413f9199021613bc3d581b8a3db42949ce8f6c966f00a402f88051132201c8bf94e315062d3c56a89e923da554413f863d16ca0bdc1eb8b37040a2e2aaa8cf3d2bfe400a8f6c9e90052017c402920d2016042c13f81b316ca056c899c2eb15552d3e2c596369503185c0308a5b2b662a0237cd187280a185c34686f90ac2239a37cc68b0052297402f880511324834403917f009611842f485ef280a12d425d80372336538c5408a832c6e1be2541c4330f0346bc3c04a8180c20a045409637214a4f547b64a81809611842f794050976466ca71911f0f021cc4534c4230c81220621c8029230e284c4404923809600dc23085ef280a466c491913294c315842af8aab0fc60adc82d4a5d832a239a3c0c7eb0fce1c4c3c0835c85e70bcc47f4a5b85025652179c2f31555284e2c08587213d248e07a88e6887310e477f8d910052248c08a810b14263c2c02f858714b5284e0259405096a12ec23085e90bde284c9698ed904fe43ec52dc805241a1982509cc5518b215dc2c58f130d6a447c52d8b4f2c1a47b2491ceff1e1a1604472c0291103017c402920d0df3042c330c923036510e6330802b020a37d40259405110211842f485ef17ee2fec21c8e0111ca12ec25a81150942284c35a911f14b62aacb0982b706ba587438983850ef6184c37c86d694b7447c35a819b0ad6431cb0e4a139c0238242d6873914d2508c53e48e59c0237d40259405110212cc7018479124606cca54888d1059156627984790c2e1a343b9929b0cd6227c44944399bea012ca02888108c217a42f78bf717f610e425d84b5022a156470486b50ceb164433a455980961184a02868d11ce056c0ca85610366369453c882f013e17d440c8928887337d40259405110212cc5fb8bfb1c0611e408a88e5124606cc417882d104a223439485591b4a1dc447386b5009611842f794050326341c07a90c70e2610e425f937b070a1f8c36280390eb60ce2491c15b11cd239670186591c1216ac459877314fd220644085871c0122062bb84610bd217bc5fb8bfb0b02380c25d84b50b16382435a8675a23e2d3c36b871f2c1d19860158105059a019c8c28803100a4a2490688990cc2045433a853911ca42042c384a1019206cc28c851f018202e41f684f907621ce41b0809d02f705ec20f882b1101239633081150cea4614402920d10064a24403917f0056041427e8923037206cc0ad8a13211216444724a138c2e105c50980612c5611446848f58942716f42ec958904fe3fda491c4fd230a200c944802b020a15dc2c59089124623964728f59013e02e424b85312b4614ba491d18510064a240158105032a588c7ac4675a30a201444c920d0ffe436402c81050c2e196467e90830e5249ac2c093c924923d648408a610d6a0ac433a8923142a29e443281470a5615340308a8715120e9c7a88a5c8ceb4614402889921064f24840920d249249ac0ad87ff21b21ca47ac8581100e45fc0828503081a185c32c8a130cea16f42ec85f71fee09fcaf6864100c21cc40a395510fc519d694884551fee006caf686750edd284eb138a13140e051c294806108a257b42ec8ff69427196432f866314262a0c0a3852b1ea2018454083a714b5589e527865f14ed239628184771a4e34ac472801f003204ec22a84530e56559e2e585d7272529868418581211216ac20b8a110ceb051c0304661a30a201490681050cb2012c33a84790cc2589c02584610bde50148c28805241a200c944916d00560414ab3858b022a0414b1696370d6a28540ac81530866065453081ad144d559e2c595670d6a42aa330c105230a2014906867508f2012c32c868b0d1a1984b1381150096) (ReplayFast.packedGroup 6 0x12c27abc6e125a64f8a73fc587282d1b86030941f1fde01843708fab1a32345c0458def1cfe00a4085906f20e2161c2f68803100a4a2490681b302b6057c7ab8509220641dc01b94c508a611543959079894e47e283bd0711f563be40ac9332a0df01847f7905d8b1e409e35b84809fdf1b847d5806102d23fbc045934d1cfd3fbea0f80608dc33bdc03041c38a0600dc25591df224a070c3704fa9a1ba17b273ec2c7277234ea6f6c59502d1344630b84792959244e23e815f05ae1ffc02f80010006244a0cbc19707365312053c0a70b9d05a60308ded20ba05a4688823f25a63fba688cd1120f2345687285eb1a270064b3184529a23344483b816925a63fbca3a87ff21b6201c8c8917f04e21a3c877806305ca16f473e829908a2501490a8aaa9a23345468886ab1a1f4ecc00c8625234524e62d092708da3107402243f58c2e4f6a0b4d02702d241e449c8ef7250a345468885a7057241720b4d027283e3bdc7d4808b1cfa37b449c906f0bda1ffc86d847d02d2514c9189077100a4834401916d100e45fc014803d1a1e344c9698fef04fe563408580c900ae0da420f83f510f51b0e36886c30961487613f868d0c2e555a77bc08d283d24e63758fa9243a023481380891cfa461c77b802b1bda24e4406806320f21bac7d4859d250948769b58e7d0dd63ea42ce921d20f24b4c2448fef1bda1a2c35b86ab204e4f8c11f9446a6d71bac9458fa8922f464c31582c5004211dc041891723b14d2e23e936a8dd7461c37550ed806e114a7aac41d02165022375c6eb1eaa43b473e815f1dee041c9bd81b30aee4d2a9bdcef7013e20bc416882521b650029a5cef7020e1bac7aa90ed1cfa057c0d3819f022a4d4c26d8a24a1db37b43758f55034e054477b802f034e041c08a895d0116409c876881d1a0a125c82e804b08a21184270934aa1db00bc40290fb115609c483b89331fdd1bae82e965f21da4deca02845f0032114c29484830dd612029bdd37b26f30064026937908a54dee4ff850308ee43b40a28ef71bda345468884610b724dec09d872b27261b5c25485d708a14e4e6888d150e564e4c01c8fef0c2a122cb3384510b3616f4022910f20ee09fc87288df0d1a41e29bdd65f1f5243b46f681451dee140c083815b01ea12fc9bd80391fde599c2bb81b3105e34348e6827f221e41dab33c48b27561202876cd111a2a597c8765665acca007c05684bf08bd599602680a908be03d43b750ed8a0611dcb30859b2cca1cac9c9801b00321dbc22f910f01ea2ca425f90ed0a694e4e22a84530dee16dc9c956658a0604dc09c801b003e03bc9bd566388ba2214594566188ee14cc298848309021bcc38f84a30c421b5c3b385b90d7256fc047565f8a063454688859d028214c4a2084a3097e417423b845d0b724d8ab2ec5611651528e14294a2977729ac2768bbaacb7424c78295f52119552613c9548a4170a249054b99975e13545cc56599c3637943478e1ca22b445430c56578cfa4f962048788a7c74f949f1565584e209e480756538daa1302b28c38114e5593eb2491272c9b5924b26564bac9e449cb24964aac9f1e6c3d18795175959363d78bd6ac931ed43cf9648ac971e6c3c98ba8ac931eac5ea56478f261e745cf5645869e1b5425f5385a70a01c2b21c58121c557ceaf99184aa5b01fc0418019046605bca968d3aac83022c2434951952a4d5c44e800112a11be628686f8a4f349e4394563f80e220542a9563d8d321202b1dd4e7239d58e63108476ac6f185c34792b8ac6706542b856318032114ab08c5bd2c2143ae2cc90eaa46f48dc90b562f84f24734403880522fe226409684712535584e24096130d0950860449420aa2315a4342535da6ea11da7fac08b1fe92b068e68807100a45fc44c85df8bbe190255ec1f32a212aee376935c83471eac0d14aaf955e2b0455d83a515792b061d783a9158158b6b16962f173a1e8c5e6562f8f421ee45d7562d8f6a1ecc3cd8ba0ac4f1e4c4ed56238102101c03f561d8e360e2ab09c55d08ed08762ee80390439583e13a90faaaa71624aa940af892603c40574efd807a3bf2b06c6ed0e2957a618a83130506098a127c039049e2982adfc04b08c156ce4128122ab4b0c4c18b817f027a04caaa1c50906260c5caa155a3862a0c4401a821eab1308fc88e4327862a0c5c1934439828210e2aaec61f242d554601f887aaa87060c09d405180160142a89c27104f633645418d16aa071894acc54d38532550aa4cc03904414f2e18a831325e92d265ec815f1691240e42c8902a6ff174c32752f984da4af297bc28d257b0c5418993caa3db042c4b051d3869a0d2c18a831304c609a431582ca8357282c0d58ac299ab08fc66a51a788e21472835c313062e553a63ac313062e31e49138d6298bf00ccaf44b6b862a0c4cad24b4982b60c4c18b8bd917be05ac09d850918012cde1a5834f06260c5c099937f29a52c1e189831718ea489c6ad4a83862a0c4c14393ca95030a648ec4a61862a0c448e9492fab7e04ea491c56b0d0d23ce28492bc9143056c9134675828e10e22a8c6e32931146e08d80d48873140ca6942b781ae0dd406e4161a5ee373a0aec6b5097612d42f485ef0ce9001e00382b71bea00a46928d2908720b3428d806123ae3d6402f8807100620148bf916d241a226410d91871fee)) (q (ReplayFast.packedGroup 6 0x3d040b484f31bae17b44028899251a1b8494d8045254f1acc242528d80c247460dd936e8cff11d42ba91790cfe10242ca87889e83375c7a085ed0b0e201444c91d10a313d060dd84f109f23d040ca88f32542020a66cc89d106a06ca0ddc0611bae00a40dd902519b2069c02f808f10062014448920d11324084a0284b30b0e042c06491d1152a147c27781690f560114941c59524f9474624b84a108a600dc7714cd999b23b8c01b93b323a21b828fdc5a124f9474666c8ee3006e375c01481bb204a017c402889923a205a4972829aa3a306ec8128dd70052017c402889919b23b8c7c991230b2e3d0466d927d0089453e27c92c127a5336e2c2873927a533667c98dd7005206ec81281092be6461425081691006165c944848101721a2c04f8f4125a64e9c93e9103251e1b8402286152aad192639c923c8c8b1ce43468a868377408403091d1011e16747338cdb19b2461c77181bb02d241b47a0850302824e84a16847683770184aaf932500c24744047914f09fa167432281bb0ade12d48fd84510c924d1a8fdccdb19b24a0a322c59d2afe14c42548644a3a3018466d8cd9011247440b484fd0b1e11dc81091872cc201cc0a8819528d22aac392955f2cad4746810853900c202247c9804b230e56fca028ee3020a04542c090e52abe40ac4598045088a1dcc5328a1b14fe14a423f852b08a217dcb2748a7807a229a816d0dd26451c8e2c784fd0112062c81694c728d247ec39193468c8b19143b3514990ba4eb28a0d28d0bd9435e15991d0a0ab1adca1350518e4a1e1a778c57b27b1084647f92a700fd082e0168056800b0844002820a971f2e3c1d18b9e8bbf48148b585de9a07561c46148d78fba169a37ec8d70df9116e4ff802508b603dc2614cf986a20d0c12a4cf7a6ea340a322c64508ed16e604792c683fb16e482881fd1de233dc67c904b806e114c22a84a72291410e44e883524e916e62dc904b03fa3bc46f28029207300dc2298fe7892e3d3ea14829a9ceb02249e2486b806e22e422a46f195d21ffc2f64647806e4eca2dcc1fd230e3bc218fc86b20dd07f66f2936b2096191c251831f20861674a338e7519ee33e40fe905120da40e47a785030282510423b8ef9097e16e422e41fd863e410c9b5904b0b3a519c73a86470212125c01e802b19ee33e427e807308ee1a2c30a862120aa4b4c7f3827f0c32201c401917f22da4a2431e81fd00ad191e18f904326d6412c2ce94671cea11449d08f4f20da414427e934708ee191c378871f228141b683690d727fd4dae6f284a1021200ac18f936b230a200c94480c10172026c04f8f4f25a641d47f3832100894daeaf990509f4304640f1431fa08602c418f8fa126d604149c9905126f6412c08a8581269a25744b88e75207214a4adf84850bea11429c9d2c702b245729b5d04326d6412c18f92c720a24dac8258fa11bca0c7c0588105230a1ffc86c87291e9e051c8ae537babe637929b5c4a120860c7c24185771bca00bc7d081050bda200c94480b90136201490693d909e213e47a790e324ff056c93f51b98ed627b282bd1b901710c7e8218fa1063e412c04785870942041401580671bca4614af993df1006201427c9289241a226452980c10192438c28f809d07620d840bdc3ed02f534260b59642863f415c82a8d09011e120481c9405063e2a2a82bd05725a63f9a82bcde51a123e840829185100a483424095ed0aee163c02281b320a249d40ad90391e9e140c0a396650269342623f868b1f42041c34f905725a61aac7f390550c2e3794017827f2bda18648cc804511be200c39885bd251255842288d091e9d4d8e22681ef0fd94d7e1648084a68b143428591f88b6b123c2468138863f4b4c18f85b4a2934c948fc45b59fce39e42458cf719f24144b3189ff08b6452437b844f0b6a1b5c2fa8025090a18bc23b93e70a1a169c7a780891bca39d4016941300bd452682884551bca00dc77891490b3a57cc8255149a0a2125c7d085a720ee14a43b78f4e863f4b4c7f3802d091612cc24b85770b2e156c7d0810b268a11546f280370bda3bc440188052512224490680c109de06e40d9831f06420fb48a4534588ee33dc67c86f728654cfe010913f23b1235e46b8694834708140d1533386220dcc1ae50f1881243c2993c3f122712dee3d18bce876b0ed41d68b7aa29f023c94c80928dbb1b748a79366a293107c5c1d14926cd0e961d283b3075e2e0a893d1a3224e59245d55291868a0d5c08d528f8dc229349f18dd6a4e3012c9da953d0131468e3b8964aa24b1e7cb2345518756154215fc2832b0508de15f8236a0ef00ac947422588fa0892838c0a526bd298601c8a60a0df0fccb0e502984fe544a7f8c50526893eae31594a29cf303d4b2e40f181e239e2576c03315d907c60a481f08ce711e43394f5780064cfa77cc47526c537be29c85830ee62e843c385011a331c9423b4d17901a3434a3a46e1a5a63eac2de8def1eae1b848148d191a2e3fc414b823f20de042477c803721a607ac22984a723f218bc23b872d04d141be37090291fe23eac2de8def1eae417e11f802928ea434c401800b28f13fbe2cb808e9f5737bc22886e120524a447f8823f0052125c7d584af1df246140848de9900645b49448de900ad3eae68c8d1708aa006401b905f08be118424585e9264e) (q (ReplayFast.packedGroup 6 0x1acc35587890a26311461d8c3f0c2e2f6401491cd2332201c8c8937b0acb08fca3687990f562d12289c34b0d9e2a040d786b30f121aac1f9834d05961a2c1a08315069e0c4c28995e71ada301c8e9826b0aca185468d84150b5d15968e6880723220d341a582cb062a0c4c8e9826b0512185466a85af0aca0b9228ac1af0d661452289c2a30a26171c173451587e606bc540868b0d8e0d0428a8c3f0d5630ec30b8bd9005243ec403917f0c7a16f438a860e8a2b0d2c3678a810f120fcc1a682cb0d160d0418a834f0626145415191d32a0609acaf38d6d0c2a15942d78c068a2b2a040d7868b0d56144c17382e50a2a171e031880d102634348b588d1239a300c1128c0b0f3254622d7c029233243ec39d88071a3646441448cd505d115961898311081a0b5420a841d1a3632ac603802923321cc43cc87b107c226ec0e98b3c8a2b4b4c66a4513807a0d2c3678789069a0d041a7884b109245ac86d8063177e01c4af38d6d02b611ac23d812d1aca51a46af43f3a5a60fca26ec2a308fa4e121f9c34d068209520d7c1af0bfa0fcc6708a811aaa06bc11c868b28c6309a1f9d5bf1a4d0c7e2d788b7114a171a0d7cce1035e08fc5308cbc839b4b9428e41bd847e32da0d7d1cb0f222a043458313062235549e28d4f0c2e06f420681af063e069c0e683f300c22d4c1f08d3f0f821f3431f88bd09ba0d842898b1d16322e0c9d8451386c20fa4210887f10f623b447e9367127a24fc5a28ab327dd13761898311126a24dc5848b0f16262acc1b693b122c64fba1f9c31306222a6c1d18a9c839b353c36786c707e60184921876d029607321f9c149039b2fdc62a802f233106be0de840d23960c4c1888731272601841f081af039a0c7e6498341069e046c04c91ec839b1b1c36a8b5322e6052469f8bf718aa1284afa8b2b0b32351a0d7c1bd278a353c0e686cf06962a048e58577081a1cc43f2878f06260c449c9806107c21b1c1a086d5069e0fcc18f9173022e06bc2b58a72863f4e4c030840d06260c4439883e107e631542bb87e5062e13442b2856b027631bc04f81af16a634fc5fb8515005e1864597880309d64b420d7c341069e324c08b81af035a28720e6c40d06260c44398939300c20f845408d5523961f142fd81cd063e0fce0a4814f1926161c69f431fa726018430b8c55063e2d4c69f8bf70a26145402c861912762cb459887ff0cca219218fc341069e324c08b81af09b628d20e6c40d06260c44398939300c20f8436383410daa0d3c8b98c93035e161c69f814f022e02644b041bda3961b1c1a086d5069e0c4c18881bd00c20734398831f0fb61f641f08b2109b613a458f916714650c7e0e680610f221b1c36a831306220fcc5858b1516461c641b393670dba23a447580b111621544288831f164e1f1c59090cf09622c7a1f9c791062210d43e487df19260fcc57b83d115350fce18983f316020f4455243f3a6ce23a447588fd11620fcc57c83d115390fce2a884dd07a22c141f98afc89bb2a8455483f38afa0fcc38b41cd80c207343ea8b0307a22a9a0e6c06115f62c941ed8a9e837b472c0e681bd0fb61f3459241bda3964f140e683a10d9e1b1c0de8a9f164a2c8c3e9876d164214b426e8b1e837b0e843c8834b06820c4c18887c90faa1f7c21f8b4716362c445a18b3b26ce2a9c47481bd11fa51ec57541cd87420d2c1a093db0fb61f7c21f831306222c5c5868b0f153613ac0e68a2e962f0eac58b8b19153a07342758a30a7b70c4c1888b0b07562c529e2c6a92395490e189831124864e4e1898311074e0ec458451cb95021aec6ac8ce106960d04189831125ee4af422080610c9610545858b1507562c928b3d17322cd2a0634f869d0d421a2c34b8d4f2796024c6708bf71ab2309c01491cd007a201c3ff917f2322436c540846b239611ec096873b1a8e34fc03094d329660b9c5df8c93081a056c2c9814d03c92a0618a8313150201c29bdca6118354dd6872801910f218a42298455091647e267bc5db19ed4dae2b292baa60b1c9c88552c18d2640ea6f2cde50e723782364c6c909614a361788266a04b00bc8124233a60a07dc1198262a4cb595470682731b99492eb0086f924c93bd61ac8ef4a3a316142bc8e16a05717bc2305025a30a4c440604add83b61f7c223465f8cc6197c56e50218fae11124f2c995132e1e4c4c949e38f521e5c57249a5804609aa2a3c5030a5d15064f18541135e14fc4d245418a82151c4f24ae78f3a2b9a7eccad715b21e4c56d4f938d725902771d0c70c25278e4f789e30a9e269a5dcc28324951f8638187050fc115ce2b9874302d12b4e549819c959f0564aa78150952f1e4c59e4a93abaa04ca548c2810e822b023a1c74315222b3c2a78ada9523151c2a08ad28e872a4c548853f152d033e024807e8187033c061471b8e3609cc3a18bb920dd399e1bf945b2829375e01584a1272106ee0308e671f2606ec6eb91e52049375e6eb8fd902d24084af98ee2a043018401b8fd90376114c22a84850bea598c8104fd980c2399c7c981bb2471399e7339025230e3b8c0839021034e06ec08a895d00c2121424185292755399e03081bb1cce05a48e886e1090a120c3458595008a1ce487f92d320563f649478dd70c2e00c48cc4f418ab6443a733cf411cce347c4068d0d0bda375a7a0c0610376) (ReplayFast.packedGroup 6 0x31bc0af803d01a634fc0a985ed09f21ffc4028d2721b6119c44c864700da4d446a38d4f053211f494d8d5525e23562339cc27007a324c069834b069e19cc0ad81a50bda1ffc86d806d00de0a64693847d1aaa21e42f589228ce700f41898317027614242f6902d1a8d06766138c9306960d3c59b8c6f033a19160af897e8b8f30bc64d934d1ab50bbe5b58d5485072fdc069834d06960d041a7851517b20bbc039918718022f74141808d17c6069468f8b4920d620345f0882509f6241228ac08b09090bbe5fb80d305de2d245f18315811a1212177cbf701a612145fb831508a62f6401e803717ba00645fe80d306260c5c0468be317e20414177935b105e120422f8c01104a156c2b093cd02762f7a18acbfd17ee034c24b8283011602345ec8be3169212042bb803d17c6042c0d9882f105a481486d918b00dd0bbe06995a721c50a0e5fb81fb81a612120d7c2b12bd1044e044848480a7014c9698cb280a7014c6704079a346593c5d8405380a609b40698cdd00f25914a02887908be33cc00c848509024ecc22a8cef0b7a185c5f5808f2716168434681fc80f333741a681fb0682095406986cf0d8e0d041a7848100e616542cb8ce503fa1c54643811b0c26184408585d30bd633bc3b2864519e5014e95e8ce119de07ec069834d06820c541a78313062e474c131826908ea171c5f5805900620954242808900f601e487d8c870276466c3ff880318d600dc9448c510226041404f8a2d123a014c57640d381a606bc28a828319de0bbc65985c784fe2faa28ac0d304da4af428a82ef01a6171c1398be68b8f300c28ac2ef01a609e413892f919a10bbe069826d062a0c44530860329310a0e97c80d2835f1adc54181af1a9e034c0deccbd04fe2fda0d7c0d304da0c5418982ee81a7034c0de81af0a2a0c549558d4e837b034c35b8515037a159406986b7050632f435a8d59037a18c434586730b8e0182339c02d0c2e55d45fb45c788620a1436786c706260c441ef83dd029a1d922d7c593031647c22b2c00719250bbe01c82ee8a2b06f4069868b035e309c5fb847d00522a0c28a8d4f050a185c8cc80610e761ad46ac4515862a0c4c131829907e723c48e642838072034c18a831305060bbead782ef04c50a0e14180d2837b2a046aa81af8d6e034e0d786ab01a5068e89592b50f321eac3d88bcc81a706bc1f98a810d16034c6b381a30d6635ac6988089009650849da8e751ac60a648f295bf280a31e427d87731aba1784259857b0ce5068e0698d310a2a034c601834b069e0d341a095e507e606bc3458327004e1acc6b595bf083a17d42fe90fb100e20148c8920d05ce0a64555815b28da3344ad1926f18b9034e06986b3035d034e28a83f3035e2a0434586cf06960d043c487c10f8a111c069847f034635b42b2917f07ea1cc48c8861700b20d341a08313062200a445587ff037a3584a1c804507be0a242e38255122226cc4dd82e91566520c83741bd8b1e1f220d1c3410696111c36787890da60d340d1841d13ba27048e68807232252cc14c9599276a18542f987170b5d068e1a586cf0f1206f2069c34106961f1422387c115021b3c3c4851507e606bc34580d3034606f665581bd0acb201c8e641bd86820d2c22386c7069a0c4c188917f23220fd452d873119160f7c1448c7f04aa1c542b241a3869a0d2c1a08315069e0c4c188841d2c5e4734403880322fe464494494b305d20a6411c959904c6185423a85af0c7e18f452d87310b7a00a4a3681a3051222fc01a8d0b003214cc6f786eb2a9a02120d1ccc5037a14cc33a852f029e31a424b86271899034e28a8caf150235b430b834106961b3c3c483f3035e1a2c1a78311005222ac8cc880710061cc48bf928921de34e4adf9405064e17ec2fe811b2c8a042c0698d610b0e450452b8a39034629ea069c4fd28d214cc2978195092e034c63d8d0518c51f362be94a88f8b0fcc0d787c528ce0fcc0d785970f935914a028d388f8b0fcc0d787c1150214543e285970b3a5914a0288ab100e45fc696958d1a691f161f99467035d1f06540834b0d9e1e240d7868b180e302c3e082990f8a1f2424186170b2e16746008bfd15e253acac647c986961b3c540878918161f043e28c070a2a06bc3638341088e2f8c20e87c9258e1c5460096450ee62e623e4cc0b083a1b3c3638bfd0eca4b223e2c2991502301c30b8515035e0fcc345847f00f602245f194b30f8a212c424916b113e04b45788bfd09fa30023e0cc0b1502301c1a586cf0f1214540d783f30d8e0d0418a834f0626566413184750f8211fc044844717c610743e2807723362fc4adf85fb0bfa44ac11f8be7051200d45f7876702262f7439d810514c51f161a6834b06820d3c1898317027615c45f08c0102c61dcc2c18af48f834ed45f847178cce27522e3c23f19ad14560d78a810b8e14545f54665a33a147a2e3ccf30c2e171a28ac515035e1a2c355938b19dd14560d785150b8f1aac6774515835e1acc0fe85bd0d1600a42288455092e00dc62895572aea33940dd867518d6042404f947321f50fce0d78a810d9e0d341a5831506260c5c16583f319e6307423e803d17d647343ff90db00de056c1358475027631ac9a893ff190e33a42cb85710d661e221f9c3f30a29144e8e690d521dd0fce1f9834b150206bc34586cf0bf6)))) (q (q (ReplayFast.packedGroup 6 0x16ee23a881b0bd216ec010846093bb2f345e787ab17411a6e34d93ae93ab206c52c49b3868e0d0c0d2495392a62d643c98b5692a71e7c3cc8b6e92972dcc5ad87ab16e11b76ae980d687f30fe41fd91d8843f0dc41bc821e86cf0d9c36e493f89e61ce498a45678ace29d249ec4a308a124ee1fe81a480fb021ca92817f003e01f249bc4fd291d24d639c95350c91145635b8514924709e487788bd118e436c90d9105000250d2488c1450a06477c83881a4920b09cc0dd48fd84e623c611f87c491db4dd48c048eb806e16c424d48e988a6122c2fc845c8eb319ec229474d828e4e7a10ec279043a09c49698f8c878f18bc1cb920a843b174c10e42218a0a11da10ec26d0c4a1954136827104ea08741e38f8904424af431287310e9a1d7c3ac8f9111d6348ca1284ef11d223c475f48eb878e09c41368275043a08843ac8f910ebe1d343988f8919064af431288eb1d7e23b427784f911e209a41c388b109f2000c0138ab921b21164449922891e3320c00e81f90dae129c22c48ed872a09a40fc924a91d71d647c892bd19061d7c3988625059a00bc47484ef072a09a401181f903ee55b4203805f100a226491e8f8b032a0b2c8838f8691d300bc45bc4f911631614a1543c784da09c413a822128760f1a3e0c7c1158e2b2c3ce8ac28f831f0457287a515ad1f063cf87b715b508864998f82843b189432a95bd0eba3e0c01c929303e608748e0822089df1f0413684ef1e4e367413882791e4a3ccc1e3c62525f607cc2ee8039078d2296b1181a0914307cc22d48918ffe51d22f8c08f0909013e02785f108c11f063e092d31e491f6e379848d09611f063e08f331e5a3cac3558c6718ca343a3e0c7c11b391f562f596628f9313cc47187390af64e6c46147c58d1e518a3e0c7c11e6a13bc79690ff011e299c79547c189de3c9c8e687ff100e46448bf823f0d1e0fd4877946d223a16f414c8f2d21b613bc79380631c6611542288019010a3caca0295bf1cf2120493e85fd0bf63cdc3d887ab16711c2e39386848d0710cc3f144ef9e5a3cac35b92d31e4a48c47998d9d04fe145471991cd100622448b6803d090215dc3418f350f8216f422a8451003200dc24b845f1d5e12cc084820b09de08e4385940e8f8311f49698f2524623ccc13f91cd0ffe436c4058299100e45fc02d8617271619043468f370b3616547978f310e822acc7948015050a4404ace468398ce319415c85eb26ea21e4340885d0d064daca4d46ef806e11647f88cf68dd71d04a1541f583ea1b5a06fc0a901bd1b3e4c0899105c2262a2e3c035157915861be87dd2c1903ce20380f285df1bb47d742178dde5202109c1cb1cce5054109821701cd03de07b93ec849f10f487541fb8d1a2a220cec61708fa223a036c0530506034c036819d03f6093c0148c4d0a2a4fd414180d30a2a306c1898317090a1204046857718fe017c08287ff100a4cbc86d90d9241a33347f581b3114231a20fdc19d00da014c01b828301a6093c9d98515230e114c0fd8cd11836331424b808d18fe17b44a88805199a22649b484810b2a335a0cec06d00a6034c18a806d00a60674141834f06960bbc0d283410236158408585c70bda161c402920d113206cc367849708a600dc2508c1102d6316a367c313062e2a5428c84f109f204ec63b45c78d9e1bac8c385c68dd730449a68c5a8d9f042cb22834f0682046c1a581a50b8e41ac3678c77186e057c9a984c914451b3e9a68c150acb49e493a4561869e0d2c0d28c171946158464d918720d631248368c648ac30d341a58341069e0c4418b84f32be615e4624803701b64ecc24b95e504fe505a177c0d30d8e0d041a78073090215dc2ca811b0e2a15846468c2102160bbc69645618d8e0d0438a857700620d341a58341069e159460b8c9b195e00f42b08c6509f250ac9ef87391892191caf24561982e0c4c18b85090276017c0ad85610ffe21e486d9371195515962bb803101a60c4c18b810b0aca30bc62285ed2282201490688990366056c36793d32856565c60a46cf8f5e1eac5424565821615dc177810b0aee14e42b2815b0ac206cc43c882d1abe436c6f945659ac2034c3678b07023e057c5148a01144e13840a987a71442191c9f88a2a85df00f429c80d306260c5c2f68803100a45b4906820b036608e40ad815f0c2616f42e98c7504fe2b0439c922718f50676069851480db014c0368a8316d6353c6aa819d0ac906f618983170a1250420ced2ed1a4d01b6029806d05060674613824f037a48c46a741bdaa86351c23d802906260c5c0de90fb0ffe436c4058efd02b60a6409d84752b310676029806d184e31bc0ce9231050600a469f805f100e45fc3ff824f0d9e1b1c6a781bd0dd61db43e0843d1ab2563417747c19a9e01843a084f900b20c445b58d5508fa185c495886512960e8c4a946eb850600a402f8805113213e41898311062e10c43758c55006e05241f080dd0e2f1cc491446eb85061b4e014867380be200c9448425813e375a0cec24f197a00f4141802906820d3c188831727ee3154836809f1a8e164c02f87ff1006436c86c9289084a056c0ce8431029a3e820cec311062e4fdc62a806106425282036c2830122324c613819d007a093c65e867318de01b436987ff239a4e9481494dd1a9d1b4e86d90d91fd6461c62a406d9926) (ReplayFast.packedGroup 6 0x2bc01247b98f661ee45d64a9795362a5c5e587b5173d2a5e3d787ad0f4e2e724fec7b90f422ec24f1c7950f5a2e824eec2d513010ece4fe8b572c4e27621d6c3ad07662e4a4e7cb6916ce1eac5aa49cda56a2a5c59c49cb88162d1a4dfcfd913c62b9c57143af93ba44945e5879917390ea61d783a913990ebe4e583af139d1f0e3e18b8f172d1f0e3e183b107562e4a3e1cb7d074e2e123cfd4cf02691c5eb169129178a1e7c5cd43b595ae1e6c56d43a5874a2d2c1da8b8907522e5203cd1a300f2449c3e187a7175d0e9620683a516950dc61f283e306e244f234bc40b2759179e2f3915b1fed179e8ad8d270bce456c918902f1bea420413891cd100a226434b8d2b1a4e187c9bf85d325ce114438b86f318a213cc84149bd8f22168a1d1c9bd137e0e8c4e04d2d82924f0a674c73d19d1348e02593b524d2026238bc64f0e2e114268dc73d29d2105c0ad9609077115ae33d909c88cb15ac2324d0f8966154a583c03d160d2296452807e898f201444c920d0ffe22340b5847b098e2a524eac00926411f3625489d4898f131c3e64ab7830e5222269c321156d043e01a832d0292043c2694d0ba7fa444c14d488b893e12644454cf789f24f5a55bcab7017d146e20a873d247a4f1c6084317806200bc76c4311862e0c441a783410a352c4e0b58b1299e710742c481b499df00bc8a893228eb300dc3ac4ce98b0a4f4a672c7830ef2169a670d35908ed337698793cc8fb71f6c3274c6b850209e40dd42bf8baa31aa126c43103e641ecac882bf049a34ea66bc73b247d0f1e41f80ad0959029e0f983c7281a029c01240eb8c5603aa1ccc13f073204da66ac625051a5092666c15b2ad93316205935e996f027c05f4cb382b60b5a34dc2870d3532be2849120886f545c21b4ca3803620fa2e4c5c924110aa615488d490db0e9c4364c8b8e82469c8d248a989f620a44549160990f1ebc0dc4c1780420a5c60b4c7babf604ea63cc4fd18ef471c91b48f5892e02f22a8c551292e23d25bac74100890b3e1678b7498eb0e5447945c98b92443a540c503150131ae312828d2b792a060a38a808bcf187c34b8bb30bcd31a6209921e8da31b440fe84170375319e1d5820898cb0a141ca944898c703c409d4c5d894e1be48fc4c158c564c9460a4c51a3ee47ca626c01118bd312608a8107142930de24b95f8984315c4a61856c98370c842508c1a983b0c8405d4c1b820e02ea368c4130da1305e1628264982b2ecc8858476982309bc190873d07792fbe99a857496e7054c5b94beb850a56725f0c39704cd1c1e38387030c1d2f7e40d91f297bb1e143444bcf8d4a48025e6c40722a60b2a554c6a923d5245e8df80210a86245a550c897251202ea2f3c61f221a1a5caae8aa10b92179c32791eb22922aa25dfc27f04fa36d25ccc7072af913fe7a98aea892b13fc25184949543187c550925a9707056c0ca93cd09dd2dce048898296e304fc1ca94e096df029401b802496d73444a7682e496c304f4a4f430f8c4a09aa186c30d061e1fb20d6c17308f64c820d5c48b08aa00dc25841a9835606b40d48a1096b71bdc8d94b59a10215e48414b578f321e7c4fd4aa58a52149c1f340c18c2e1a3c55240bb8182000c05d40e9936603a40d24b51880a493489f4b4d880a557489f48418dce2102326c4a30a610da61b4864c96931efc89b4b47a57634643c54b458a122af25a1c58f08ee1fe48e38ef896630e5409f8b2fa99a09aa596cb0325852cae13583c504c92c761b08b1c920b09f44824b27868e3eea57ac2d915e90dce1b98610964b1acc355876a9647076c879486d87d221b41c54b1f8dc24f8c9f08b50963b0ec4a4a4b17898203d42b8438b8e320fa41d3838a95fb36ec3a08db490b711d442d4a818c4a2bf249bc14d1501093e352824e8b23164449b4add86f62b7258ac70526090ed61d983b48f871e8c58b4567805e2c52248c4910acd01461ff87c280030004028443988722d3258dc02f2aad2c66ad892d8962f1a2cb264007834e001a58ac2812aed2c4e0b984ee96231ba438e8764961f08e43074b0d881644da585c081038a0212584c15b26412c1e0b59320960b1bec19c4ab780220822558c27921f643740314aad868e457a4a5c94b008a2ac455b8aac960713f425484a315792c0636295ee95fb0e5414693c095f7060c8e749a5934a04e203ec2b100f92be61628aea89bb1a3c13c84dd0546000488d42c3858618ac135826507220a5a521d02d230913aeabd812c89bf290c26f84eb16c12bde284963287f70ff41fd80828c9b1ebc170841e887f193497140e786fe039c08c42f586f20bd421f4af587d6107a1e7c371079e10fa563c4fd0a650d96563836495d741a4042436586ca525233bc67708ed21a6393847683af075c87940e381c621a2565ca1109ce285a563d49710a9100e8b28402957b4c949404aa98c3e1a5c3404aa78bb25032552c063054611f49aa495388264baa4a5c95312952a862e4910c890f02242434a9f8e3e1d9254ec18b03c528a6312828d14512a6e5e28bc70f562e6a540c59f290929d62ec91ac94c30a248f34a598c4a0a34a284a33903653da517c7090e0e1172515c59d274d28a62e995bc94474bb47ac4a21a86a43748824a1d854656222ddc4a30dae47e4a5e450189fe14048fc8451095216ea500c27120bd)) (q (ReplayFast.packedGroup 6 0x1152308c0990b4a248c01b863510f243943ea85eb0e1259144ff804d26ea46049f987130c222ccc9b9463591561ffc4948805113240247e190a30b02042c4a689e90c6a2802494c0590d1e15ac4f485811f79248e45587ff21b6169408a8929124621e453387d5108e1c24b2285bd26ea2b5474191809247248c90190a292531a3c4f484e912ed15ae347861712322aca170c86321de29c47e141e9a5a60b8208cc59f029a10d43ad956903d21fac1c1811885c30b8419c856b230e00dc4318df51fee42045ac88ab09e6201c402883b1132088c0308149084608fc0028a01063203ec93380d88ad737d401488ab100645b49448ff71dfe08fc0848057140200242de892885c30ce404c8fb105c217642b591870b4a16044f489e70c6a42042798df512e700a4a15456b822a15ac2d2857d8b02042c4b8456b8bb200e422c8581021625dc4b889730a4e18d44bd42e186723ec404c886305c215f428885a5138627a414b92cf16964b9c4e8803713b2050c5ae86f906222ed49a2856a93b3067c4ec89a693a3045477f810712e10b8617087dda30e4202170c099022a42047d88eff020e25dc17087dd0c6a25ec296895c8fbb2d4c7d842e181320ce47d88eff022a277c22885bd13a227843028581020e25c44b087dd05c225aa4f0c9e11dfe041c270897893c32784276896c93bf04544ef84e312ed2d2e5a5919324e60b1499f4b539bea3fdc5ab8a00969718ac5a58c1723252d2e3159193058a4aa4010804723de53cc8ec49d19c123f1480589d11e252b566be8e491cb627447134a719c0e402478889d1820a2802491cfc32146418c78848a1a14657d4788488f9c4e57d4748488394e213b45e044938046124a431c27304f2372a3e2c15f24bd1e6e5a98937086a55c428047638b3e24dc526829716ca1d8c26d8b5e8ec7167c49b8297149a2d9427484cf149244c45b1475d93fe54ca2e6c5cb023a254a26ec03911410fde25184ac873f43949bc8878844b12b423b404384f21a3c30b82a308fa248c26e9105044a4d2ca3b866f045250dc02183f710c50ce685590a7067240f470182790b9a4b4c8028031073e42a43478617047e46643e287310ec63a4a1cfd03d1c0600c4455880322da420c533839e8b9b40f470182791f7e4b4c80294750b9a201c854917f0d1e43bc2de92931e1a045404c810512ed17367df9475100645b43ae8e93047e00f41058105230e3c3219cd0ab0672173485490a70c2e40f43478e0304f222ac01487ff2332436c39880631d261d8c80280392106501445095be8ec7351c11f911d0532420c02595bf0bde1c6e55581c7030a062438d45cda14e40f470190ab0eba22ac014880322da420c1cfce93007a352c6a385eb26ea21e4872804f10ba1a04442801f00324ca43bc871325ce1824308895304724ccc1bf805701b604247864339a14e40f47018279239a1ffc86d839f0672018c7494339a13e429c81e8e0304f24734403917f2c6e018434785cd067240122e6d09f207a380c13c91cd100e45fc1fa873f0e6658dc03090ef0c2e1a3c32c9191243601646a28d490b7e026411f946d138a24644c882e507920a644e893b5071633f44378883111d0e7e84f8e03207a3efc8538279239a2014906839f28be05a21cfd0a91c0640f47df90a704f247343ae8e93073e40142ec862b051250342e68b72873f00f4401916d047e0e7a3aeca672105189e0178626888354a48d48c8a876b136c28e433981320a244e242958f220b6c56a9231052a4e6419c8773076a1d8c220857f179229fc34881091dcd11063c891690e2e0dec220835302310ed63b9857f17921a440368ce316950ce614a939905b61e4456a8d551aae3c442bf810916961d8c3ae833922b2125c29683b48673018419c879a9697174c9bf862129b50a563c8918924620b6c3c88ad5052a1dcc5e4869116962df413686471bb657d4773429596ce48c416d879115aa41045be8b7b0f220b6c14a83d320121c5c11f90f7070256da5bec5d324111e6e3c88f11201204241908a5717222e2c8b4879b17192dee8748b698c8e508c5454b678c4a4dfa5adc5db0c9d17762ee833295ab41448a5937e93c7278c5bd8b9e959b11f49a843b58f222b541da8acd05de28425abc1051dfd2d5689988fe9697428c348903a90d3414443487869687535c590c4fb1ec92be69888c1c8b930a1c2e44ae78e7a50aa572d3fd2226571a571c4f1026920569ff87b3902a4f42272c7bb0996154a26fc4df09c91c5eb1687170f661edc3d28bd28f671c5cb168bab0f3a2e9a3d0c13f026d0ed61da87b30f422b9256dd4e32aa92b5e13b8cd690830d8c4204aaf89fa2d0a522c18b1705124e00d84928973013425c49fd8f5a27f24f1c7af13c5254e3848b5a87574f2c1d544c5869a13124a5c505268512de28284b68fc30f9c4a5471b8fc249722f3c27512a509be137871a8757545c57c436587560d92109c2f70425067602d819c898b0d5c77a44b7815612da16dc9330bcd0b3e16d82cf1641124e24980f7098927ee0e881dd0a6513962728a4493b72b5c55795db1f7d276658995c51c910ea61d489d90f5e1ed44fd49d993b21e9c4ed47b98f5a1ee256bd6351f892abe2c1857b1f792a6e5e48bc70f322e6a4facaaf00c112e625c80f8875327dc4fa87ab13ad0e8e1d483a2815f) (q (ReplayFast.packedGroup 6 0x10c41428395171a0f7437a8a60974328bc0be4a618eca18bc53046538c4a194a2eeca2f16ad0ade01b909d056e177406e4b658e562d925cdccb311cd277e08589de972f175c8fc9345095a0e744d24b578bb62d5a3a8ca8b0ba62aec30946578ea2195a098c131221d1956052803725be19ec15b46518caa194435787689727129c7f84b91a99e126a5c6c13f29f1208e399882296af4c0467049d185ee195a3c1c49721d9173e1408b568573006c22a4181830228bc15c428f82de2e320c0c6a110f217ac51784bb096a4dd4340885d0f06431c8fc860c81bf0e6405685cf051e14240c080df20e90ae635082b913a12e3e140888e971b19ec06b4b89a73a41946824b85a64a254a5c1caa12bf12df616b882c96f744e439f873326752dce632868788ea2cc2232c6a10bd611943434b658e5a11da3afd2f7051a189466a839504d2008c0fb81f9059652c41aa8343080e55b43af95e10ca92d8e13a82771c092d7e284963a9113190c31f85bd08e22222220c275239a201c402917f113211025abd1a508e2223a5a9c741100e20148bf8899234e4ae25a5c73b0e7a411a5a1c27504f21b82079c0f303c52c6e245852e94c34efc96f4a4b84f2010c87d49d5a7e62f723d9c7b3260d010e40380430ffd271613a92b32399220e13a802f22311e06312828d262d1d8e44184d70ec510be9f98a60884f1ce430c8b1b100a11c4ac343398a0a1302170d5710f0107c6217842706b9000e8ab800313a90786581845283bf18ac9fc920682e739ac0b98f448223044408c903e8223044419c811901323e5c6ed89c50bd9044608c81e103fa0ce46ed8029022240ec3ad859f0a6e125c25595611dce3d14084809f262504466ed8029086a338c03695f31dce05241708e6b012600f40d68f45014a41f481781f11fba4e943ff90db1dfa056c0ef811102de4ca481542e19bb657cc7738149006e13cc02c8ce300da40bc02582e114ce56fc22f8fdd208217bc31a845b04fe4e9423c861706521ffc8c188651556095c49341e1823207f419c8b431bb631ac0f08f97013247344e2c7ff100a436c9068d1f1cd6271481741e19bb600a463581bb239a1ffc40190db251240bc0f092d3230e3f74a028ee713fe042419095252ab602da0f0c59f1bb639ac0498ad51dfa3d140ad81c3028220240f081e50876292a5a1cddb18d606ec81d84f30af2223a021d19111a2436c0214b33882649224fac1470a0627d2583c2790c312b5623387ff297d29c6589806e93eb477c83894b929f9279e3b589f693c311ec36449df82123b32364c029160d1afe35f86c893b3461c08a49d1a6ea563a4dbd4052a5e2aaa108d2b10421046608c833925a626dc84290071f823814018805f100a48343ff90db0132347c74a89c5ac4a23fa4dbc119067242bc96989b7214242142cf8e05200e00c4138823f230e1e6c7878061064243ec403880310764a24002961109a526de8428e05200e09c48e687ff21b626dc74a847b1016018c14c90ad0c5646024dbce05200e09c411f84f30af257cc7878037280a56fc22d81eb21a616f422b8929892e505a491cc69005e47d4417491999ba109231ac9ff0c6a0372053c039014d02be0f9953b015d228680183211e15223ea1e822290c71484539418183020e4c3d0476389aa2a1238dc16b29dd18e608581091d8d18461ee89f48ad7140411245558826450a26ec4f30af21d0428b4373805a041454a889b112e20ec944905682334b4c08c42e1a80a1374adf41e989e639fa08cc2e110c607a419c811917ee372c7048bfb047e0dcc70091870a0236443b1893702121a3c03082971c0e0c84533809328b10dce5fd8bf709e615e41b98e0710f2299c87285eb26ea12cc6be803b23021a0423d82990ee258fa1b9cbf70d1e185ca318d7d280a56fc02584b30bc217bc1b988bd109218fc172873105321c6a1b9c479111a227c2aa950f1a210466170886303d20ce445587ff21b60dcc8c3856b02323454455880322da3a5c80486391e21046604988630d1e018c4e28e9902320a5a2b5d1871156200c944880711a245fc01494e3280a299cb2289ff0a0254942b590b120123c447b589370212027caf580608ad7538c28084772b7e17a42f0804b21de34442de8299127a43140e38ef886e722ac3ff805910c61844049856b111e00dc4508879009e43943ea85eb0e1259144ff804d26ea563c8c0885d27e605bc389837301b52286455880511321ffc86d90a31d2e13cc2bc93ff1dfa088c7b5815b2a4e0182447c8ab0ffe436c45088790e1259149ba918105324b5c447456ba1b615ac0318e908c2322ac40288990ffe223440388d1107645fc0148863280a56fc53384b313fe178430890a3201213ccafa8579047e3c44111803700c2116c0a481eb041a08242de831908ae18d689880d48c23012c34784790c2e0fd4688866b0e620a643b88aab1a462c2c0e3815b16861f9c8c4855485c307a419c80990c6a0b847e285ab20161604085823f0c2118d604c8bf71b962fec6dc823f0b02042c30885a5230e140408a89770d1e47cc703461192e226dc948945c85c302643089187022a0c5ca1a88070ffe45fc31a8d15062e50d4403917f022a0b847e185bd0b02042c22889710a52257231ac8630d1e11e430b90ef123227144bb94d90b7a0a5c08584ef1946) (ReplayFast.packedGroup 6 0x3bfc64585bb1e1a119c75b4a09a46202f4166806d189e282408a80911f8204249d2827f100e200c4b1883b25120a140308abf989a584460e4a099be6354c0848e0b214e41b48428f69028216ec6ce8439215e4bcc030857f064228244c381d9157d382e6a9894b210937ce18b847d0c2e09fc01e8109274a201c3ff88031076436c8b692891016015c14c82391bd64e2c345868d189a0184a6f958a989b31346894deb8b7a081422884970175369e3989518989f0b340368cc11f0e401c7fb894b200a41b479e84390b76369c0304c4b9da63b7c6278c4b1495369e2b3900a9b271a2c2404d13806257aa631c28121f52ffeaaf81fc959b00b401e823f22e123c6085935309b6328a337d103200914ae0b58f6683f74b4c2958d7f03f619bc6ee88f11c02069c51348f19b9a23f4706466fa46214ac6e68d7f03f619bc29581fb1afe4d3470548139a261182337c10b1bee383470092831c221a3435b8485007a185c4788813101e2044468920d159a19bc5b6d16d0472082a337ce01264a1adc240857708fa2ff45ff8b6d053219bc2f0845d0c1a12d48fc4b6d85fe10340dc4acd9c22383417c82851bd61dac20b873b175123c67068e110d1a00f423e81a7159a23140388da702b60a64284910318ca37ac3b58b5f04fa1cec12e8b6c8a574b4c29546718b36577a295c67103f623c40d3852b144f023c9b748f1834e14ac04788f113b235ea478c8f113b3209c24248f19b92376447e8dfa8a5748c40d386590a56360c085905d1b021adcaaf8d870d1a1dcc4ec8ac68a57417447886b7145e069c8c382830a0204549a6810b090215dcaaf847d1c26385c3468c5f144e057c6d4876313fe04d42958147150e1cec0b4476388be11743b180190bee115262fc15b17974cb44624ac790d22a22528c6b9232d23c682e88cfa69a37e23ddc40518c51ece2c78ac68ce307ec6be8df517ee2fec9a6894b1c050ab61ca8147237658a441f83e507c60ff415680a92a8907ee05e8d7f1b761ecc0fd8ddd0ce2191c70647b39c0219646c981fb1bba0a8c3388e0d0d564dbc24085970b4207647058e1102121dcc3488a5129162a22338c8fd25a637320fdcef71c0102f605e8db91ae636dcaaf8dc303f636cc15186711b7e1aac9d380730aee36f43d994bb09dd19c66dc8db72abe370c6b981fb1b661a441518617011e00f433841fb9b72557c6e18be30cb21adc03984811b7a1dcc8c38bcb1b1204546df8869021207ea338d2c70ce21dcc6de4489a10a23c47fb40bd817a16743dd93a709111eee05e859d17b235ec3dd8480891302f42ce84890902209e06987bba7561d262518df289134b4c6e48dfb091202343a444899bf637242ce84890d6e1d2647e8dd8817b2fec6be8bf71bea140462892d31b96381405e88fd1bb502f66fa8e051e4e380c8c38d91021200ac5fd80bd00c21d24704857f102a10e46d240bda30e36449698dcb1e52209c6d292d31b9609f48c38d9106422fdc5fd88cf0b7616f4704868d0e761dcc2bf86431182230c9448839115a317c3dd801109c202f2794c14d028201844138da49e4f2fdc5fd894a961b2c342b74f25811a4792443c47d0afe221a252d2c3094a2aba586cb0d0ad903066e880c11ae9061e2c784fd28d215b40c391550982335c5809346958b09a45628024885310a415782fe82bb11840ae845e969706ec5a581fc910f13ec4434ef5894257e2536c41d1bfd29365268a6c97df06545f796188c6718cc9f74ef382be06ca001c15f00053abeacf81b89a133bcc68481689d070a141c890d6970712841908107170531de27e8cd70b2631da733c13f2b9538ce9a28b5c9a0b066c1608aaa815f00dc0668452814f00e405380ae8c9b04246824491897e1244326493d927a37ce254856a9bdf1a7408845e58c56513218fc31f0bc9375e01d820a8087010c4554db58bd64dd434e8d3b022136760a088ce9ad7054c4ae4d658216042476741d7a806075a6b1c29924e1358620a946c8caf1aa432b437786ee0d7245ac03b116935760bf8b61027a0e6ca964883882a220a32dc88d0cb5356e0ca88fe910f016c30b888727a1352673c94049a8f4bfca5f465b89e6196c5594d458e7a2862412d0e510f217ac01d88249a771df434e868088cb0aec0258465155534e69268da299fb128c2b5ca2f0ad53376872887900321c2422992370fa9335e0a6946499ab1f54311424d810e09348c64cb3850218625e5ca8b0d5a149c5e545bb8282233c2eb859f0b75233e49e8451297a1154254801b2679209e04f80330642233c41392892941328e0af932d26a11abe68f90b48b931ab42e446538eae1abc3294439886210e257cd1cd020a2be2097c03900960ac447392ed03e604bc5dc4b03a38e2c0a645ca2f12972c0c992845308a2006c4a591f88fcf1dec3f34c51ac722a2a60bc27f05023fa23cdc27f05023fca077d1bb107e0abc07747498b3e1ad43cd4439850a10e22ddc5010a6614c43a485ba97bb09fc1408fec97a72aec22f4bcb95164dfc517862081df03bc0d24bc996263bf2328c625050e19423aec04b276a2aac862818503821d725e0c435235e0f8a5c6c5f508a9298608581091d811d7601b875c92b3097c5b7495792b2452c4ab48258966436c44680710aa60a64a8a43319a1a2094198805e851f052414746f5827e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369427c8285006e185c0a4843117ee030c6fa8b9301e63824346858521da125c2578517095a226c8bf863b0b7a03fc1cb83dd04ce09a419480cb01a20abc0108ab7046103ce0a481cd23f2172c07941cd829252f407f80f3872e2f02061cbfb050a05242188bf70e621ce4a7283e31c120e5c1c885991bea0ca41978285006e05242188b9326521b5c25681f901864c240798b2a817f48c405f40dd97264c9445c86510ddd02fe702803717ee2fec05f813d014a4b7c6fa80ff0b96195433d833301b903fe01b94bd0cf6115a05fc06104fa1d046d284f9006e073401b8617113645fc534407580d204a46e580751f521c3a03ad00300ea018405f8149086200a401e8cbd198211f430b817d050a3cf40d6805f200a1ffc40290db1256226440583871fee336c14c826707c62e4c8058755095901d61668075017f48c4803407588fa00a402f87ff21b6202c15382a5100a2264401916d100e21d48bf803d2642056c3a0828106c656341f48f3d048a04f4a8d949e80d304a423e865900d23e1c64a8c911b7200c403a80bf1f2e02541388a4b1f820a343af95e2817f11f409480691f0e01d46dc8fbd1d8e128401882850122045401e8109230a40944b18803040251e203acec71f7a12846dc8031192232540308a2902b209ec19088070ffe200cafa883b10ea436c9448fbf09a60ab465b80bf01fe13bc04d80090a1204e48ea838702b60eec1db80750e7a2ad2034c12905ae01a41f88ed91dce208668b806287e30fc425091852be61ffc40190db25121c3c5548063084a40f4ab78f448e1f018c7ee43f1a006313c81d406985ae0c5c094847d00d23c2c76c803d24623c3c30b827f274a201c3ff8803100a486c8bf90db22da2264ac6880b118a3c4c14c82a502b610f41f8828516e6567475b823909f224ac02b83e9033a0434436894487e33c4c35a843d05323b649d288051132200c8b6880710ea45fc13f803d1e16315c62982cd062e016c03087410c8216f41b18eb707d208e410281ff0482080c18283bb225a0e1c0ba810301ca3c3400b8afb2192184ca3f891e87d300f402b84e309d2147a1b1c74127aa13e41da406985ae0c5c094836307d248c4558847d050a0fc413f8619100e1ffc401880522fe436c8b6928911325634034803d0212202c46280570532056c11c8b732b3a3db21f8d1852be6200c85392892ade10947b44069894213e404f806887d304a416b8317059a0d8c23e803d021248c4850861704fe4e9440387ff100620ec86d916d25124204405806f00ae0a64152815b04720fa41d08431050a2dcc17f8f650d16027c46f8841016d0fa611c829904fe350c6a08d3d059a01b403083210ace313468990a50b7a026c04e809f087a1ad430994bd156a3d94182947f0e1e1e7c8648a5486c70b3423e9003197e32ec250803d0212017c81287ff1006436c8b692891016015c05c82a5054e0d8c04e883c85af372c6c882d7189e376a16bd23103f6372c6c88bf917ea12840848e05071e10c414283a1021212845fa8bf905ae3694ab78e671c060c64550829a85af185c250847d084a13e440b92891042067449582d7112e113422583f116f614721c7c61700c20ab413e83210e82207c944917f10ea225c32083bd077614742e085bf07d213e427a84f726760e3a558c4a11452200c9448aa982120ab2514d3fd00c10ab660e80608253461c51482ad017a04a45548ab11d82023c47e936f1d992ac601e847d0b3a2ac41518271047e2ffe6c993849563167455893a71dd92ac62ce847d04fe4e9440387ff22fe436c462815b24fa07f452d951903761cc40a691bb22de3acc9ff8eea955300a475f8a2b189504a651482ad017a04240948acd1552023c4ec8f94955331440848acd0376167455493a7029a16740298cf1165a41348368f4b206a52d49d08d9d0e9e559a554c59d007a00bc30b827f274a200c8b6928900ae37ac6c9938a825302f40178a29055a04a40478f81190231f49b78a4b1f1904a62ce8ab102524e9c0a6859d19a2334c5548ffc82534e9c7f193e30252018a558c02f15622ffc0a6859d00a632d45548fda97ff18c49f191cd0ffe436c03181bb0ace2ffa554c5012afe14c43b08cfc94530ab405e831714522aa2627c10915992aa623e8ee71db200f415188fd04e208fc78793850ba618943488aa91e2528a623e8109189e2b3462880611be628a481f4df398a2018402993a50ffe40bc86d8c8b118a40f40ad91bb02e531460848f26989f3f746608cbf197632f452590071fee16ee2808c50855b02f42dd86b708fa01ccae482ad1d7e3b2c01e92311d9a09fc9d288070ffe45fc86d880b14e20a64b148ec32abe565476842ad8d6e572408a82cd00da04246278f271be648c435b95c900e60b340368ca91f9e1b84142906d1f6e13bc280883f055a1fe405694709be7042435b95c900e611f413f93a51be61ffc86d880b118a0a64aaf9629050a2c4c524868d1fa53c9e13d90d09c1720ec9448abe9be70424039865904fe4e94403880310764a2455f81692abe28240224c4f821201cc32c8c831f163e14280955f18a23e447c68a098d1a1dcc56345bb817a282476c8ec718b248c4787827f274a201c3ff917f21b616ec030814d08723adc9ff8f0d0b2245bc6d38f128b7748c47878c591d8e0b3403695951e26) (ReplayFast.packedGroup 6 0x4a0c1f88171011e121434583ff07ba28747ce43dd806223f41ee43ff9f9223f47cc417180624a0c23e82cd0d6e01b4240857707fe00f42698ca92096277c7668f2727be4614370932109e213e43ff815b09de436c0b88c6489a700f423e82cd00da00c413f93a5243a0fcc3ff880319620a6486d928900de056c8258ed118a24f7c212804509e2319427743ff8d6e00c47e48fcd0c2e09fc346938b233216f494a84551f4e00dc14281151d92042452443f1a5063e246418c8118fa31fc7c88f8d0d1a1ce40148a4b1f021adc7c2904b022a3afc3b184a1021212d45359423150d058603480bf03f60584197d231144d05866d892831b8636fc47e868d1b661adc2408dc31b7e1ce45f18be5264a412c08a8d890942042454393f114d5032e35c91a0817f02fc0348129065e05840658821054611f41f883ff2be6134c2e986ab24220fca269c2a308fa00f401483f3035a312c136827904ea4a3c79f803716ba474c66985b087ff010c01e802900c64ecc355880f003200dc8b68edb02123fe402b845f04721d421f8c2a308fa333c665802907e6292c13690150c4a174c87c40cb80d204a405f832f02c2196403681dd07fe0fc426991fb03fa2b940dd80cb0ba64ecc355864721c2006422f87810ea1032e0fe8ae503761dcc5178579102a1224af98f4b1dda1be40658b5c89a7134c9d980372be63b92269c03d0af213cc01895f3035a337c81a8ee51e862e3c01b833303750fc681891fb03fa1dcc24483f1208d122623e861704fe4e943468807271623442de866b08aa17849d443ff806241148fd81fd243a41341f8c5d315161aac312910f0723191c3ed43339c6611520eecfdf1fc232d42798579007a00a40d695f31e723b4c01b845508a64ecc62e8fe3171e06ea0b0c1fb02c2077419993b315161aac00c80370722118422f85ef16521d441ddc34704a90e460fd8333276600dc56681091b1d0cce23e91fb23a20ccc2798063159a23f440884d71c36228cada433391fa384a0eec65906664ecc54586ab003200dc6ec936f274e117c8fd886903ba122c55d81fd16d201e2199c1fb1bbe15e4279847d1bc2185c6ec91fb03fa379434687731026178433588cb119a481445188ad09ca24fa0b0c1fb08fa37146e784f30af2018c40888a31b920ccc9d993a70032168422f81611a1d0cce6e280c10bc2204a197c069017e04a42cb9283274e1204069833307220eec018832f03fa161490e8cf120963bb462893df037613e4ab78f4a87bb48740fe43bb80520eec98f80628777165c9d380290902034c3459283196a3f8c0fe8617234a161439c81bb1fb6412cab793ab18963ce424b83b687230ccc2cb848101a64e9c1c883bb159a23f40848c052096365a1ddc59725064e9c19983910902034c6f08bed03fa37942c28dd92756125c8258d8d076e36840c18509279e55bc2b88abb120a0a5c592867707fe273a1dbc4f9084a419428b43918b2e4e9c9418dc51ba23754031880d22d62064b1b95fd1b8e16f4ab784551b3e00dc2128d8a8667165c9d381fb00860ccc197c23f065d0cce2cb93a7006212043459283208e185c13f93a523324e2c4018b4b0b7a4a24ab7845508a23d1c01b84970c9a3ba2197c03d08fa0a8c1388bfe8087403c7ef8cc71986010a185d19d2bf90b5e2ed84af21390a4e3f490f10fd5091630b827f0d1a4e2a101c27f0d1a109a068c6b715162494068937e82e7023435b92ae81a304741498768817f3bdc0344075a79e1eec2b8406980d23e1c6dc807510423e5a03ad23100d204a47c38db91f7a11f47e0861704fe02449d288070ffe45fc86d958d10163f1414c86b500ea582c0304075a74a201444c880322da201c43a917f04fe00c43a083e90c824d84101406980d204a403a80bf01a205ca0bacd3d1a8240ec52590a082e700dc122864705ae208401e847d00da338c81f93a502ea1ffc03090db029201bc0ad904b207a524c0b942d7a05e09c424442458062073669e8d412076292c9d990a081a302fc068807500d2073432382d717420b34036803d00620c2c6a9824486170a140a482cd00da09fc9d2921b124e067427c8c732096535a16bc2cd00da01840bac47d007a00c4990815b27fa1ffc86d880b243619640ba813d014a448c09a949f25be13c47a882d71aa6032a16bd439033a198c4984175a7fa201444c81751aa60d8c6394175807a00c40ba82459ed206b4118d04b214d05d623e803d00624c849fe87ff21b6202c4028899100645b4403887522fe09ec30b830b0e8256341b183e90c8231c4101904b156a05d47b341cd859a01b40e681491a56587c842827f274a486c142817d1eb213e4493819c839b00c423e806104f64ff440387ff100620148bf887521b645b444c8d251a5248c4842803d10164c8430b87412b1a0d8c1f4864104063d6455a912302ea420a068c0bf00ea01a40948d43059a01b4068961f21424e9401e87ff21b605f47b2923301e7412c84f40d180c2034491890a081a300f46a182cd00da11f49d287ff21b601bc0ad904b213e2b544758f6481974d1407f40c3a3f203fa05fc07500d202fc6ed88fd0c8e381205fd2311c0a07ec034812900ea02fc0a48bf717f619640be82851b4a030c70185791bea032c704949d0b46221c3b9895481970a1401b80f3094e114a061cbfb02fa)) (q (ReplayFast.packedGroup 6 0x1adc2408a2f059a01b432b810b032211f432c801b00320074230845f0bde17a421486f10b4e1fe414c8801050a41ecace84332a8e094c86385ff0f1e530c05594fe9003169c3c8810b17ba47349a688071006403478a8e0b0ebd1fe640583f3101a09fc68691851db51bc635b8485145e0b340369325096a12ec8fc86d708a21bcc376940f1dc60bdc83d8bdd148d10a634c81150d6e12042bb81910c2e18c432b810b005200f423e86f12282244c2f69321081a201c3ff8803100a056c8bf90db22da22644058057053208e417f826d050a56340ac84290ebe4a0c5c78ef515c63ae23f4c2812ae91f6e0af934f1de51eee39882852c291e06a6784768ed3142433147638062428402f8805241a200c94485871e1e041c2508a5327be06cc156809b09e249fa3a7d289241a2264331c587020e3bd452981b30c77018404d927e8b9b20fc0304371850a0e548dd883f289e051c1b88023015203c4157874f0a4e1d6c134885b0349158e80189131e790e3e22985cd08a90bee2fd897908fe29ea175c2cd00da1964596895d10d20bec1758a1b142a198c503430785024e2a038c587021600f4250950b0a3e1034449889721b645b403895bb04150646918819085e34b4c8034191a5a611f403381fb00d2042c2c38ca3032200f401b828308aa172c178803708aa114c51784a70bae0c1c9a6904b1b510c1e9a2822485e300dc229849700ce07ec0348bf30cf64c949ab8df8832300f40338069021606441838699022a07ec288847d05060e3c6cb88f126b636ac70992831c3618ec03cd2830a121adc2408485145e0a1499283950ff20bb42eb91f90eca12d4056845d08be55b42fb80210ac6098c17880788c7714440ac876b1a8a1b821c7c191007a019c034810b060e1adc2408283145e1a6408a81fb0a220e3c2d384290c761a3439c8763150e12d438f93f123f2114231dc28300ce07ec03485870a2211f46cd88f11b5e0a1499283950a120bb43fc85d723f202b4ab6815b28c2438a214c51102b21dac50a8a190d1a2dd21c7c6b7090228bc033806903f61e449418813071e10a425084c9114e3652214c06703f601a42c3810b007a11f430b863b25060a0c35b85110cb24d6c6d48285072a0bb42fc85f7268a2fac2148477053218bc038878f101a585c341438f8b0e4d346ca8dcf17061d7a183c06700d207ec6e48dfb1b1e1284103935b1bfe4a0c6fc41918d32045403381fb00d2161c0858511059a11f40368dcb012238145fd8bf917ea36446fa897109420e3c47885a50b5a369414284330d6a0c0c18382af04a6431c9948191015227c23afcded008918ee0af95f12739081e30b868d0e724da444d889722fe4a24ac6863b040e02ea3aacf0d084a3d9a3a8d005207a313c786470f8d16453408c43b789420eda377d6370e82340a35cced9084a3cf234cc1a70caf019c06f45d58baa18948fe46558c8e1d42328d43b0ebd1936015939082e32a0c0b8463f806248722edc47b14e11726ad28d5c8b632a0c2e444e5973223b2126c415182106be0d7824c82330b3408c42958a720a5225cc1f7261102ae05584b8898b0d1426244d79fea0b6a269d63d05b50ffe86f82da87e31a6416d439998d6473219fc4fd160506ae9fd89ea830f4d1c0c38cd70e3a20020b0cf0f1dce314c62b8a4a825313cc2bc8b8e81bf4b4c03440758306142403a40bf8a1a0e62037c50901be41d2034c1ab02c202fc034812907e20cfc03786ab0ba64ecc5458037092e48c431284d726fe43e427985791a161cc4136828d222a3b0a037c12900d202fc0b081ab07e20cfc03782a7811e05e624284830d66169a037c3ff145e0fc401882cd00da05e4af9806f1d9a00f401b81ad08aa114c26984ee80df13cc23e86b7090215dc02d861704fe4e9444787ff21b6119c55984ef001a01bc038815b05320a9c01b892908a50a9e761959b08ea31920bcc6b709020fc423e85a70aee3f3c6508ca50c2e09fc9d2803d07e61ffc401880505320a9415390db22da22644628179041608e45f581690e8231445608ecb0b7a241a1ffc3f107fe3edc47e8f9489af20847cd43ff9f6a3edc2bc84f3006211f413f95f5007a0fcc5c781ad1f463b142778299287d0cfe19f93b3006e3b249188109159a3e6219fcfc7193e326c018847d1f920cfc13f86b70902169c01e93a507e61ffc401829921b645b45e483ff1d9200dc22a845309a7175c9a284a704490ffe0848c5104163e9c11c8bea87e33e247c583f11f1a4ecc01b95f31d7d0fc67c5857909e631fc641803d00522e3caf981ad1f063afc2778333806e0cca0d5c0bf02c201a409483f11b7e1aac2e993b31516006401b8db726de4e9c22f8a270b4e06ac3a882f70cad0fc605f812900d205840fd8db1007a36f447e8db31b6e1adc24085a710260fc41ff84970942114c01b8d8887ff15e423e83ff072a0a1417685f917d60a6403890db11260a6a176c6b7090a115422890e1003200dc131845f15760bb4a0743ff8c2e13cc23e8afd177e145c44d889322fe436c446863f0c8201c42de866308aa154c00c936c87e302fc0fd81611b7a185c01e84f309de2f24589937d101a004cad9433f993232747e48a4b1f3105e60868103067e2184415886f02f20d8c8a79327125505c6966862526b9058603480bf065e04a403480bf02c2) (q (ReplayFast.packedGroup 6 0xf423e805b0bda0644651932112ba201c3ff86d1082e106c208816502a6234486d830d0a12202c23b82a50c2a558c430886f07120e544b44175883a06420b0c037276600dc22984a725a6115403880670d32023c0619325090a120c069859523f228bc6978cb907ba34ca061c07100ce1a64153406380e21a6423e80631f2e0a8c10e83f280c7030c085807100ce1a640478659022a25740a981590ca21a640388067011e042c08a895d02a600a40b08175230a12842c387ff100620149ec90db2512483444c84f100c6198c81f40c3805201c401b81cd021601c423e85870bda1b246518bcb0ffe056c86d806300a6338c817903d1e8a2e4c06194c4844b16f45484071880201c20cecf2702d10646085858722810486142839516ba050c23a8b3704d200740ce40c5828e20fc07780ab815a2aba038c071018a02ac0c886570d3211f403386b72462461c039812101de4d3478d88f11ee903be077962882431b849a68f1b18a24052038c6990242045406280ab0cae042c0c8847d0d6e48c41338285044a054c50a95a7269a1adc0858ca31d763dbc79f8f7500e2450494187af1ef908961429231269a0b34036810b072a0894157815b05db0bb400d801d125d0bb622a84530b96175c35f84b1091e55b2157c10b1796161c8464225a4621adc166806d05da28bc24085cb0bae15dc1128bcb015a3332133c1910cae1adc34c82cd00da042c23e81590dc20abc13384810aee328c75d8c511e7d0abe7828c511ff9099e9a6810b090215dc5e5815b04ce006c09a91d509e23c6c9ef90b284cf28bc22a838f0b96175c22f801f0f3d048606280ab059a01b432b86b7246200dc22984a708aa175c2e5810b08fa4d341128267211a04847af4267945e1204825857719463dd2112c1f7212634cc5a241f7945e533c112419d850a02945ae943f0df2050c1ca84750a160abc549949f04d20d6c9c341218b0e328a062c69900ce064404880ab059a01b432b810b08fa48c480380c5230e04547878c5111e2257403081471ed103166a9810b005200f485085870d92328c99090a71ed2056c84285090ec6029409d8b9301870e7406140ab8242461c090869900ce06440558091059a01b432b810b005200f423e8943053207dc030828118c64d3499088032436056c0af916d00ae08e413382fd0052318c403917f007a11f4990815b24360a040338091006e185c22a8453015e16f4062890d0c8206743a084f1026a3d9217ec90b12ba06740aa84f129ce09741ce803708aa114c88185cb1a9619ea133c96306020bf4a0186b5088507de142869900ce064404886170cae0c0ca1f85ad169e270c13f856282431a6403381910156024430b82cd00da195c085802908fa045409081f700c20a04631934d100e200c41d928904ce322c7fb8abf1dfd099e8028abf1e1907de085828512c609fc76c88f112ba051c79e4121921600a401e805b12864c8402f895d0532056c3ff815302b221942788c648157195c0858191005200f423e80ab0242250c21481f684a731745ee41f7853200dc22a85cb0b7a114c25386f7230e1adc0c88617059a01b432b86992b6219ec256932520ce06a40fb826d239a201c3ff917f21b6190468f81690e82422a0fbc2990352185c32c80670972099c17f8b190be63d441ce88d702aa067c2b9865f060d06a61428be0824302ac35b8191059a01b432b810b005200f434c847d0cb2019c0d4807304a6015c11c95b10242114c22a84a9094647e425681f706e20e7429a829904d62e5c0118b09159d07de0c88029007a195c23e934d2642057c7ae4121807a195c0858191005202ac35b81a900e6094c02b82390d32045423e81f70241094e3fb87f51a1a436c9d291851a3e3b72090c01d0216048429a829904ca09b48e688070ffe200c402883b21b64a249068d1f1a123fec55f8f028243007400d8285107e57641348299070e0fcc090827f1e7507de35b95b108ea094a0d4c699022a02ac35b8191059a01b432b810b005200f423e865912860a6431b845308aa1afc08e91f9091e06a4214828507822fac17f81f7085a583458c463788fa064432b894305321a6408a810b005200f400d801d03520f04214c23924aa015a0d4c699022a064430b8657021600a401e847d00b605644ae891b142a4d34990805f0d1a056c0af87ff182e219450284f105f204d40d48f5d0b2a3d8a1e0c28504c60bfc1e183c11432285431b8a0481570b340368699145e1adc24284810156461c01b904b08a6115440985a70dee129c2fb91f9095a1c7c23b872d0e4e1f8c17c928c815728bc166806d0cae042c0c88699022a02ac280894b08ee204c31782eb23f217e4251825308a50bae49e845084a7006c52886b7090215dc014847d04a614d414c842904da09748e687ff21b623140ad8acf05d514d640583f3101a09fc1408d0d230a3b52214c2ff081a3aba129c01b107e094c14c880b07e61f6c406827f1a1a46147584253850a007435b82ff04c610b41e183c12b5614d4227940e81571adc2408a2f059a01b432b810b03221a6423e80ab08a611541c7811d0b7a47e4474848d091e10a43fc829904a6169c5f5880084a711dc22f86b7090215dc30b847d0cb24a0c129826d050a09749c5815902721a346518f7284a70084131840518be15d2055c699022a) (ReplayFast.packedGroup 6 0xa0c17e803718121154229849718ba018c6d642fd806e010c085858704a637c43a0928308a6387424b84172a15094e021934d1c2901e602d8079055e016c6fa40798086381a031c15f19b24e7202dc0630086016c129905280b701e4031805b0d6e0bf4039934d21250bf602d806300f21adc88b804300e64d3485e407980f2018c1cd82af05fa42321cdc04305fa42e2186d289241a099a03cc05b00c601e4157830c8713115483c8452861b01e492789e1212501e60218f7b1ace42e40c885ed098e426485e92832186105c03c86e0860714848f9406380b60c0c0318067061a0e6c1c4808f07bb48ac1b8438980b6018c181830d07120e6e03382ed07361a9c9a68073055e3d721cdc06d066600a49a6805f100a22640c08eb51eb63d7425091b726d23d8a186d18706060e6c18643c189061a8c2d3439b80b6019c17683898d4e12042bb8371821600a4acf8ef2861b0c0c031805b061a0cce03382ec861b0c341578f5a861b1a9c01b806d08aa114c24b86f712a20abc7ae83058b963052181c06300b6010c18183051aca0ccc969830c8667010c7a68eef02be0cc6478846911c201aa186d34d20ba010c80b8f1d1eee09fc0af935309b60a9a182c05b230e0c0e021830d060a04546b2815306063dc478b815f11e211a447043038086161c1348a110bda278475e88050602128444c859506050c360218f4d05fa4122182c5ed0ffe436c1828bc906010c1602185ed100a226490683051ee2042c35b95a71de50c1601b80430b0e0c12183c78327390c169418453092e4e74181d3691efd0c0602190b51eee0bf6085858704d1018e9698062854b321c32041218e721902031c06302420a9402d806705da1a9c2408fab23e649342818800854b016c03382a505db023c87f42a593c23eac2c391f3249a13c45c78168824301b4031811500b6010c0338d6502423bbc0478fe5005e46149a6827f12ba200c402904f12c640dc944920d0a1227641339048824304849a682a4854f451c8e642a58086359435b82a500ce031435b82a50086423c85a928300f242ea152c0430f3647343ff90db044a01cc68f819d9e3a067480b42259e2e404479390728243010c6b285870bda201490681b302b6010c28885ed100a22642638121072a0a1417641218b0e0a9424b84a108a2089477d406380c60484129c067011e43fc02d4063a5a6010c090805300b6019c03185ed209240dc17d82a682434b4c0904063806e018a090c05b0242445c17e8037230e01b422a8453094e175c18093a5239a33241294301807a1ffc86d9323211634bc99c42fd8b0e00dc22a8453250a16f424b8a9112a2161c08585ed100a483444c81b30a324da40ad84f122421d7a157c06d0301048602182af230e17b44028899211e016c2c38067006e114c24b895102420a92157c05b055e17b217dca2f06650abe3ff90db00ce010c09082a7145e461c036904b0d5d0a9e40288990ffe161c5748783054b4da4afc8045250605a2151cfab00c109a60af8331105e3bca0bcc12100c1016e9698179062e042c08a8067012201b4021805b208240fc7738fdd274a4d344ae902f1006201481e8cdd2512483444c903b0ed2054a133ca530136099a02dc04300b642b40e6c1812109016e085806701220454021805b039a421c84091ff007a3bfc521908280b700f4485804300b606047888d5720124614521827f12ba1ffc40188052152258c86d90d922da4a249068feb04163dac57685090136099c4a590a284cf14442c3815903660f24a53417982f200d48f0417980ce0244036804302f2410481f8ce31fba042c9d2902f0ffe201466e85eb26ea436c906903b1a3e161c0c8903d1de606cc69d8f4502b632bc3684179a30e010c0bc90a303f7445c840417982f2073602190871fee0acc350803d021606442f6840d10062db41824179808606046ab934d209642a20bac9e508fe26fa0b2c595088903a6ae085a481bf573c16583530686045a061c0a502860e5459b924b06b60d5454940c180ce16940cf89a700e3057c2954063a8fa477c05980a5028a0e6c25280e88087195c02180c300c5010e969810b00c6010c038869900ce059406f8acd011e03045f38be91b9217840bc846108ba412c00c838e82cb019c03440df80e2018c08580430d32037a0b0d28303f9037e029806703f6023c5f68dd9090a05e424193250d664eac82593f11bca04544bd406380861a640318db880d314440fd406380864b4c0858063159a372a031c0711bb5010e03380df0086018c03880670d32023c9b780710d32042c969918700ce023c9638029007a27640348a21159a3ff2034d0351fb63b94819827f19dd018e014803d00e21a64033806300d23e5c51089331f81018e021810b00e2461c031893302c22b3465e8ff71982252c9a6875082c3018c499918700e211f47738fdd276623c4628801b0b9a3d12031d2d3021600a401e806314422b34803406380e2461c9a6875100a6322c817404380ce037c03181610086030e038869900ce289a021d2d3021601c40338699011e00a401e80c325061214241857700862884566900f02ea4072021c68b25061a6408a810b00e2019c047802908fa07f40b290310086411c2448617128609fc8cc86670f260bec4ba416580e207f408580670d32023c08a890b0052)))) (q (q (ReplayFast.packedGroup 6 0x387418690c286634a0c85d40df80b60b34033808f00b601340388079022a037c0838043060a25c495385a6860b16042c390b48573041c16680670363023c8ae40df80863c5c7908d991e3a09e424740ab89b6284203cd187009a016c0218079081a02ac06f83311e41037e0558079081a01c4026805b059a010c033810701be3dec93d85b92179037e021804d0156041c03c840d00e2016c1668067036102ae03c8071009a016c1668671015619c40a385030cea163c88187b32586471c58687610786122c51981390b6e0ae2055caad00ce24ec8dd407980e2013402d82cd0086019c0558f21020e01e47bd815f022a023c4af92c7033d01e63388079083a430a055c04d008602ac18280df00d63af46cc815f1229037e02d851100e20b3403385b900860134083805b081e10741668067033e09a404783a1059a019c4af897f01be266c168899907ae0f241ed899d133e15444d643058156013402d8043060a0cc675e8d9902be48944554305815601c4026805b059a010c0338107036316e413481b1105e20b46868b071b5a119c70a426982be05ac7bb40ab80e2013402d804300ce09a408380ab059a023c0a382cd12ba577406f8117130a0dfc4ee4269828e140c33a806718c246ec1ca883f004602a40568aaf034a101c8d889a524c651c4ae186fb07c102ae038805b059a019c083808f028e19d4033896b2bba045c8dd883f015626ca03cc147059a023c4c54071809a010c038840d00f20c14851407980860134856805b00f2018413b8071081a0b34033809504d20cc47b5840302be03a2198c503028a0294838898324820f3c26c829684d3010c02690ad00b601e40308277059a019c04a8071164e3c4408395d712c64b4c14b407980e21034021804d215a016c16680671c0e025413c80791e22053ca3e8f6b02be22ac3228983100a2f341fe83cf07a60efc9068985130e26544c481b1053e0d9203cc043009a01c4206805b020e4614402920d285e06c4858815f00f23daa038c07100c2010c02682692146016c20983058322381a134c043009a42b402d807100c209dc20982cd00ce381c04a91cd131620149068269028a3dac0af8b7f0f8909a602d807100c2104c1668067012a010c0268f11020e4a1a038c04d00b60b34021806704d201c435d90b1083a453404b89d684d3010c02690a304d23dac021804d0b0e0dc47034269808601348518043009a42b402d8e0704f2123c85485092b8211f4788407180e2013402180791aaa355c70390870ab2010c08ccf6b02be0cc4788407180f214443c88043009a016c1668067215204642c0809700e101e63ad81472702010c0268078832f05544c540fb8d3e11545da91f881d30b344d092ad0609036e3ea90ec818357fc44a8cf2809b0ccc02d80c100c2104c29580e9009a0644702404d8182018402d852b01d2161c20982cd00ce025c3a0804d02aa263c4c589950fae16b2026c0c100b60b34033809700c2104c5b1852b01d2161c3a085630e360f0402681911be90136166829703e62dbc0308413006e064402680a5059a0a5c03087410b0e2d8c5fd8bf71c06042ca2f8197085220bc99484970bbe0cac2de80db22f6502a074c2cd1c0234fc6a190a10732042c402920d210250bc6da90a4818314ac1e0805b04d2161c07484c700b60f0429582690b0e0b34033809701d2030401b863701f6161c2e6815f06e2372c01e810b047e06cc39b820a8c6f2a9c1e045cd859a31bc6398da52c5e36d47b640e980b60f0429582690b0e0b340338143012e03a44c74269806e3804850803d021622ac014880322da420402b90e7047208fc80185d9227503ee2c383a1008637d47ac95492c5e4734134815f09f242243ff80fb22ae39fc3be90d90136125ca2586dd0eea27222b1c9c1138640844e34535a7aa22543e2452ba30e0f02263ce0506e23da2038c79100ce01c40cf89a70fb21f4c3ef87c7135626b44d089af0db6104c2078900894b08fc1054443807a3c0c085933087830ccc1e08c551e1e316402d82cd1b22110c8ff8f0b2c5e3c4c6da8efe8887016c1e08f0f1b2209e478684431e16123e26391cc88870f041cf8efe87830f04221810700b60b340338115011e123a199c05b059a0cca186c02f160e09e44018805061a258a247c95d249a054a23ec02f08fa2c1a1e0c44300b6045408382cd00ce023c24483c1090912262d28a1312e111f6401874f1009110e02d82cd00ce023c87f811523fe016c1668067012e041c951806700e2067c4af442d8b1e13f45c094688853104ca8f4063883a1ce4a85405b80c6016c033808f0086378c87f8dda8837010c03cd34d2151018e03c806300b6010c129905d1c0d0e262c0858b21550c16085895e80f3018c02d807900da0a0e66e8df480f3016c03186a700e60e7c467406380c601e402d8dda80f3018c02d80430666378a031c06300b6010c70c82af1bf5018e03c805b0506018c1578df685fb00dc1c4428380b60a0c03182fd055e0c12208c02d0056362a182cd8f09424d4c69c428385fa016c03186a7050600dc22a84530dee0c1217ec05b00c6042c01e82af26b637e2031c0431c1e094c021803d0216018c6cc84a126a636b4881861500564b4c9418dd31c3a1ce49b4889b112e45fc8b6928900ae02ec10282010c81018e021810b0b0e) (ReplayFast.packedGroup 6 0x2fdc5fd8cd5104a1f546e588bd108e09cc2de88e31b6a3822090cbf705050196001811902420194166806d0302420c166806d030213cc2bc803d005206b45c780611f563d62090c003023203a6166806d030237d2032c00302320b34036806503024202032c2cd00da337403291871dfd0196166806d01d2337409092d300ca420a090c2cd00da33742008ff718a20a8a032cff71eb209fc03240e9800603a408cc6a70629043e01b957281d30b3403682831c01037e9fe91130445034639c91dc81871ce4496406b8e721614275404d806a043c0f9828904a210ba001c043000601ac6e080c30c8e000c035804301863f0c355800300d6010c01e80c3009a3b3c6b291851f72200c9d992d322da00647c7820b08be08e432a40c380d6000c0218dc1000601ac021803d25a63e3c7ea93a50ffe436c0618fb9195632b417e86cb0d821b3482581f70bb63f42061c00300d6010c7e192d31f1e3f549d28803251245b4403917f04fe00f40268fcb1d9e359425095f5204a10941058fd1040a13bc94191031fae1854090406b818601ac026800300ce03448f984f11f66323464790ff250a023c2bb82b327be033476240d1800636da066d285006e0bf422a862919ca4cda061c06b0c5647cc34f85eb08ba1a0444291e280e30424768406b8006325c649806b209601c2060c44100c101c60338003009a3ef46dc8c931d8e00bc2508115012200f4084896d230a3ec4361811d100621e42f5916d12a62aec587805680d7000c0268fbd1b720b6c7e08fbf0af211ec279806b1d8e00f40148b8f035a018427781431f563e5c10e88ab07e61ffc14c90db0c560e5477e815b165d01aeaf98db8809b000c0218067009a3f0c68e8043000601347e1806700d6023c4ec8fb880d7013400180431fa237047e18cab00ce461c9698ecf1f1e41b462884ef018a3eb2026c06700d6023c87f800319260132035d1ff00060b3403692a309de33748c38fb520da3b12026c00319ba3ec2001c04d006e4ecc001404d818201c4026800300ce054c061806b009a01c406080431aca0454001815302a2019c0cf826912be537404740c38086046470340c1800648c4038804300ce35940d84079891a018a038c00300ce01c416d83f10c3e2b4487f85d3144e4e9c9bf82f7281e1f3c06840718006019c038808f07fd01c600180710c3e348426940718d36000a026c04d0a12443c001406ba58e01cc358808e809b000c3238043009a3594035825308364b4c001804300ce4e9c5458a270b4e125ca0c822512a20672035d4bb0005018ea118b5b09610136001861f08ee142c28684f1263a019c0318587269a01c49ef806b009a110a035c61f08ee140c285850d263a01ac0268c5b0bb901c6001931d0c3e11dc286850b0a064d341f88bb300ce3004670806b87e2187c3278451009a508a031c0030c3e11dc281931d269a456c845405b94da3762026c61f05b60fc45d9848510d6023c166806c8007000c038804d00b60b34033808f0182018c5a1806b02aa033406f8587091e104c4c7830102ca065a035c06300b601c400182cd00ce023c03c92c700b6104c06082cd00ce023c001804d0086067c13480e880c70304001804d00b601ac03140c180b601340388003059a019c04780c10186037c209804316864734402920d02be05ac2c58587244642ea0b5d1cd100a4834923415f80860c1492340df9686010c83986e1091e58bc3af84828187016c1668067011e000c02680431c32383c6f885870e82042ca2f841304ee158ca85882f052e125c2ef85bd22f9030602d82cd00ce023c03892c700d6016c026807100060b34033808f00f2104c5a18043239a201490680c10aee16042c5922d218103060da81b902b6477c6b240798dc222ac3ff90db1a3e4b1c0b4406b80b60b34033808f000601c402680431be2042c209806b1c2a163c03c858b08da387203cc9d3255a25c2035c10b0b0205ac68f932b036d018e0218e191c1e36b46f885870a69000e02d82cd00ce023c035804d00f2018c001807100b6033406080c3073613e413c87831cfd030e2c380431ef658bc085934d1efe25c42ca8f768183161c0218e191b5a057c085934d0182030c4b840cd8086383c1ee8f70818738542ca8e1c80d7016c1668067011e01ac031800300f201c4026805b0086019ca0194910186161c7b8815f0c8a136c06689a28187010c05786451ef63dc46d6962f131e16547bf406b80c6000c05880790742013402d82cd0086019c0cf8269060a023ca019291134e0b2c2d3899b0f220a7c06189af0eea267c035899905a20b4c4d08add1351030e3e587c713420b644d4406b9ea20f141e583bf135e26744d689a1163a240c89a40638006050c052804d00b60b34033806316ba0e5423a949f00d646c413580c3003a186a035c40715a60d5c16540638006570403394030006050ca5c9492800701e4031804d00b6010c06f8f1700d63c846cc8ebd04f2000a06fc1530572016a031c0df00f201c4026805b0086018c78b8f211b3258bc9418f2280c7045406f807900e2013402d82cd0086019c083830d081a023c0d883d112c60cc42c384a112e206e42ca882f1a1a461470c80631c390cc685c82791c1d0c36021804d00f2041c08a80df0a1201c402d82cd00ce023c0d8896b083a0cc42c389710b2a)) (q (ReplayFast.packedGroup 6 0x57cc8084229a09e57cc82442058006209c94c41dd809a010c84795f32129075602680431dfa4252008c129009a000c0218c09180e00446cc803703aa378c969918705fa11542298dd31c1e16f424b8273264a38543e4820480230134021803d025204240ea8de303ba37c413b802b25a6374c11f832100ae1fdc40c8837000a08242de801111ea11420eec02b021200f4026800300864b4c6e9823f00ae1fdc3fa92051032436c0ee8e0f094210946d6956f1c2a24fc102d1fb1c39077601e8043009a301c6048003029a2cb470a8efd2466056c8dd8dac83ab04a40afcef7000504a60268003008642b470380290252410445588051132075403081dd1e22461c85183631ed6448c854870f0af2057a0eec8ab100645b4021804d005200f40848057047e07720eac043009a410445588051132200c8b687ff21b600a401e800303aa3c448c390a3154e402411f805709c613a410290a922464e747b5420580060524014803d009a010c0d68efd294a3daa0eac8ab100645b4021804d005200f40848057047208fc804803914e904a6021804d1c0e00a4856800303aa3c448c390a3040a0184631880511320d8c7b59123025242a2102c043009a381c0148d551aae000c21882052152448c7b5805f100a226466d90b10b321ad41119087044b00dc5c9838c84471d2c3f34205800600a401e804d0086355c0d6817d1ed50756021804d1c0e00a4001810903aa428caf984a1230a42a44019289084a02e47b5809b20ea2ac4200900883ab013402181d500c231440eed2d320110756021804d1aaa421c0ea8c8b2151075602680431aae000c83684391ed5073e2799416809b0134269804d00060b6c2ce83f10c3e11dc2e9839108a107362cb8480832f461c787413589421372090c68b0d260442087c7911bdd019639d87412149013602680650006030e2cb9284809f006c1c7404d80ca000c033804d1c0a043c85080c3012600a40908f6900be200c94484251e1e421402f8805113213e46a78d5321ca17ac9ba804f1a7642bc2c28ce9285614640308731092e05240e188470f0a217430089e48243448c36f8f0f215e12848c28585210a20148728899003e147c83a873d00c1030e02680c19a9e0732026c06500ce065c049812123fe013406080c3210240bc4558805113204d47ac8cdb211104d645588051132200c8b6802900061a747ac836300c210d40a490eb0d9e1cc411c83e8818703040fd90808183000c36f9081205e422434985850b9e04d2026c12100ca065c0018067012647fc014803d21ca17ac873804f145e073c0ee80c303aa081445588051132030466d83631ab2013403040c1a1ca006402790e718de3db4349804d018108167a2819d03f9076639c88b083ab17ac0338093207634fc852827911561a4c403917f232221d402680610ed61cec20a89f30c8651b41748229063e1b9c1de404d809a0b0c0e140c383aa07644558803100a4a2444c82051d6e3db425080c2840b109466d8f1283bb18ac69d41d99dce1b4c7a241d5805240ec7b28f0b1156042404f880322da4a2402b80b9047e125c3119002839f439400c801f0306550c28486df20ea04ec0308c6b07321dac1c38807100a45fc43a8899039e1d044e3888904b21a2c27241cfa0762b5c8524121824237d209ad56f00c104860328003032e019c04981211c02376c5fb8bfb26ea21e487285eb009e007c69d8e090e72161409a8165039e01843b5841503aa26520e7c4bb17ee2fec0e1834313a9070e00c801f1a5a4ca209ace011c12161489181830a1241d409a8d910ed604244f681cf12f5065e0328003059a0abc07481c303b207742f6880511323d6427c8cdb2112093c398819683f73bfc3698f5883bb070c0fd41d98006448c36f81d900c20a0484087411dfe06d42c2908883b355bc00141c3859a0abc001806d243231dc0308eff18a210047fb41b7892e19320dac4a10ba218620d8c6c52b09067639c88b680df060c166806d00dd065e1da93d282cb369470083b71b21057e3a0828118c6466440284711132088a087d1ff00cb01940878d152125043e087803d00ca000c68a869f25a647ec87f9299011a37ec01490351a6634c48468ffd2a92426c572965b0dc20bf437c81ad1ebd043e032908500ca3814853847b1a9e354c0c09375073e1f5481f90a10c4613cc2bc9007104a2242032c00300ca057c68a810f007a00a4841869f25a647ec94c903304f222ac4038803100a45fc8b6889921163fec84b823f025a015c23884e301a1043e68a815f00ca000c23d810f04f222ac1f987ff0532436c9ff8efd02b6059434f91fb21fe12045cc929903a60674af981971d6a31b417e862b0e1647ca0cbd0ff0d3e12040e991fb032d06767ad81978c564adc597416582be019468a810f11561ffc86d8efd02b64ffc23d827907e60a6400194d31eb234ac31592e716620184903839d032e070c4048eff01e231440b28ff6832f2d6484084f3171d059686684950dad043e001806d205e1a7c96991fb21fe4a1494c81fd03b207749d287ff100a436c44c93ff20623d0caf9893f021e3b920afcd151bf2000c0af90ff1a2a00f434f848103a647ec969806508f637646e48273047e37fc349862b270a0a643428b4719f22a8a0afcdf51c0601946ed81211c0218ac2bc84f308f6) (q (ReplayFast.packedGroup 6 0x125c326809b2385009601282651ec9009601c81f32076350c69f804b004a026c03a84fb01e501d60938123074e056c42889c4801302ec70380bb0462376c70280612c6e230c44c922111824a248b688bd113e1a3c13b8741034e09240bf8bf917ea364408484a100563bd409a864d0a3a15dc2c28e030136002404e846909e22bdc09d8771070e2a3c03a83b8849336942128d9084630a0c70240bb80c202ec82090ad115600e4401928904623c44250864d04d6421a118c8ab100a22643a08d551aae03dc7b5925909e248a481140f79156201444c836281770184118829f00a6338c773903f021212846598567007231ac3a08803100a07f4afa81b52512226481e85770bb2109405d851d1e8a0c642789619031a07cc45f80f704910a7e118806116864734403880322fe4a24b1b8f0f00721284326908504d7026c9a4423180c209ac0298ce3207e00a4a1c868b0d1a08c2135cb4300c24734403917f2c6e42140308b43239a201c8bf963704d609947b4426b80964734403917f2c6e353c6a987ff21b200d427c81f3004a026c091815b15560a642e3832b04d6511411c80058bb222fa000c005000238047038ddb00c238146e58d912c6e042425088c125120ab2000c06127c6000414f900915623c42000c3172076400c78588a121f608fc0848807100620ec8b692890002015a14fc31727c6018487d880722fe0a7cb1b8fdd15623b9a14fcf0f1562401a002c0051c0a381c141cdf51c0201846ed9637118622641328da509f24f5426d86ee800b01849f18037000a355c6aa9041214642b44558741100e20148bf8899111209ae825870e800b0014850903b20061a3c11f911d05324204938875d2809001601490fb100e45fc002805319c640fca1c8a5b0d1608c68258110800b00a487d880722fe58dc803823f210a09947b48d4d1aa2353c6a98005046101e6499826b1b96380403086471bb6364431281090942443c156881f10ea093403c8e0884d70184312826b20063f7413a91cd10064a243238ed90d7257d4337426b8c4a443c323826b00c20a0c03093fd100a22642788a8b00f2125c28e8d0b0e7a42ac8818f6c84d70184135828398a23c2a135d10f00c218949fe8803100a4a2444c842519d23c4c03cca8b0d5201e2132c04b02fe348c4ac8b60800b4ff44028899100e20ec3ff803104f611e42bc8f4f27a6126424f8735000a5504495801518cd001641d91910c3a09943f983b1115e170c002426986520f7a132c2e30cba0ba2129c62b05661a9cb0942518c5609948ec8297072e0e54287424f850a435a114c99107b627da102c06102b2104c4c592a512b90776082841d2281075656b829923b506b639c85891581067613c827f1fb5061e5268b1e82bf018448282771fb904a63b584450da2011439c8693253e2e7a03acab500ad013639c9088802309e40084043888a1dac564403d88261d041dc40118d26109a001c0110c8e00f40088075009a000c02181290d56019c51581cd03ba3c1a094c15f00e9019e9d9801925a61aac54593a708c2117c94c8597165217bc1dd8654807b0044323804d008600f49698dd2807b010c02680750006061c0468de3025236642508109005600f40088067047e015c3fb8819084a36b43288c1d1be1061e03a936f002104a603a8011009a000c0218a2b1c1d01d6008804d008601d43238f1080eb013402180752146128400881090006381caf991852152200c9d992d32512006c8048425055a41d47b54075809a010c084802b007a01d482092d3201208fc02b87f71a1a4c347034075802201340218e070522402462894dd00c10046094800300ea013402180111c3200a401e8d671ad248e4046905325a6406c11f94751006412c8b6858d1e4101d6026804300224264021804d002242f470c8029007a359c094800325a647ec80d90c300ea42e4af981ad15ca3c847bd82fb0dc101d60088043009a04a46b38d690006461c94c8f21275641b425484a31ef612b4929401182520134001804300224b4c0ea85972506120482a868b01a600a41148075030e067413c88ab0ffe200c86d916d040a3c1c01b84550b7a4e2c23588c502b654ac8254205805200f402680430212494402b419da09207f40ce8f4c830f08a409481d52506000c102818708a108a6008803d0252000c0ea85970902034c345905525064b4c0268043145e4eac24b8205045209e44558807100a45fc44c824f20963c5c0358f22849f22ac401916d04f200a40848057047e4044213901e84533f9482481fd04fe109c8258eee840b04a400181d50b2e1204069833e83ab04a49698011009a010c01e815f040a093c1148f07006e11542eb85cb04a222ac3ff90db03aa056c84a804d0006010c9ff8f611a6a34dc5c84251809a010c81b424f840a4b4c0268043230e40dc45587ff21b607540ad9095009a010c9ff8fff1e0e3d848dd8c5120c10816969804d0006010c8fd8a2f040a00dc8c390ed08aa125c25785bd0b96093c13c88ab100e1ffc8bf90db04a2430447190b484a30134001804327fe3bf40ad82510f9235b45c88f7e84a3357c5c88f70849f0134021904f1fca07f482493a5222624fa102c00323f600a401e92d3009a010c10282291e3a3c8c78b84f30afe1ce4a1542298052042411488ab100645b402b823f202e) (ReplayFast.packedGroup 6 0x56c0cd86e502460e1c04d843305620a148d8823309fe46bc13440f38c2e1d0414091aa81ab3f042f687ff09de185c7df8479173502ee631911327a901d60048075017637d47d8810b0b0e00a42f68803100a4a2490688990366056c06a8eff094257cc9ef8a530a3e420c278809b0e62475413386ad295503567d885ed1a56201444c8587059a01b416b90ed092e129c28c93010a8902ee03a94d50262239a03ac64700ea07ec6fa40758012191c05d8db91b22042c6d28587094201d205dc02929aa239c1c3815b00be1ffc40290d9241a1b9427780258b0e4982004d2310012021c21895790562020c0c2818925da0b340368d2b218d002604392ef2b2600249768df4801301848c692ed2106535c2bc908501be3fda000c00100123ef40128f0b020e40ec08a80d501750096012903b1c02428c04c8647214209e44558037100e45fc87785bd2102356c47f9405031e2ca422b40259f7a38047b2903b1a86428c69f810b0052009432390a10c2e1a3c13c88ab2332201c402873122fe48348779275285e16f4840909f214a03fc31783970a0e1cba012c09900c20554209895d255a262a004c001004a002203ac02b17110096000802500ea045409a810b01ab02640798c7501a904d603a8115004a3b1c0848db901320874af9896312ba01e47df4075804a01d409a8aa70132078c0bb8e0683c7026403a858703c638146e5868f021609cc11f8df511fe4ed40ad82990366213c17241e3813205de08585870bda200c402916d241a06cc0ad88ff00fe3fdc01d84a4826b3f0c7e0868f1b72026410e88ab100e45fc87785bd026a50347c34135847e447414c93b51f6101d603a80099f2e376c2c38099021617b4402920d001101d603a86470216045406a910f0a1203ce04c8d6a81ab02642444079879223cc0a940759b72191c763821d0c3257d43ff8fbf21b2291404c88ff1f6100960128ddb00f2009403080d500ea161c7028e071b2258dc8ce8ef480eb3f0c7e080751d8e1a3c45e88c30942436444f88990dde137477a846909f23efc2bb84ef148a2bdc3b88a8f05322aac7d840d580c2009403c8db90b0e38147038b632c6e185c34788c3233e488444c8e03007a4f541c396031b4901e603c80251bb501e63238079021602ee04c820480f336e4012c061004a01e405d8f97207e3b9c2c3874118d606d205dc061168602ec2c38413239a201c402917f241a487c78896371e1d02ee7e18ec71f821284659868f16a501e603080791f2e40fc6358037014f161c8e68a91100a16f444c866080f32d0c03091cd100e20148bf920d28be01d67e196371f81009632381590132045431c895c801340bca9881b2800300040128e012076428c03a8f0b001242843478279210240ec6a18d3f009650140539003047e447414c8aab1a4649c40ad8f6522c2427a03ad0a30c8e4284840903b04f222ac403917f21de16f43478d431a7e5034801823f223a0a6407f8aab24e21b34a028185097d0096000802500ea381403c8ddb1c0e02ec6fa8d23053205fc025813f0d1e54ec1ca956f1b9604cc701823f04e627fc9818b6a817736442508bf70d1e185c6d284f9084a207c40b928911a2436444b93cd1bea4f24068851d0a32056c5558e031c121cc42bb8299086a56fca0285e10bde17a425d84b50cda0b843b885fb0fc901e66ed8e0729962a9c6d28df517ee538c82584f900ba381434786171b96380c016823f04e611e405d87fd10ce003402b84ed2b7e01e44a485fb128d02ee139804b0d1e464406a82e480eb009400080bb00ea54ec07981fa824f13e475b40f380ea00e419394e30096029c22f40d980523da43398f0e80eb01d47ee903f1dce09fc25095f50c3240f44019289084a1934ae88f4480eb00a403a90ad20123c44455823f021212846f4407580ea05fc06c80f305321a1c5b840f384f222ac403917f21de200c94488d12322185c014868f23321ce4399873f05ce51dc172823d047e0c7c65d8cbf1db219b468884a10c9a0fbc3bb809d02ed036678795f32ade429a03ac1fb00ea3da479e8eb70d1e08fcaf9911d1ac63d9a03ac02900be1ffc401888d2512109435c8f0f047e1a3c88e829924e201d43aa40bb954e02ea06bc42321dd02ee05d9009208208fc856908704f235546ab904b00961c3ca2280d588be0a643ae40bb805202ec06a94cb1e8903566718053205e035482580788177532c01b80bb1eb200a402f88051132200c8b6880722fe4214aa48ff70d1e43bc11f911d0b7a0a6422b849705364e7484184e91bae54f205dc029280a02ec06a8f691e7a1a3c11f911d053249c43ae40d5a80a00dc19394e30096052427c805f0ffe201486c889901ae49c468284bb057a0d740b781f106520354308802304c22b1206bd4052b7e00dc19394e3029218d422d875d13fe17bc2f4832904be0b048c192db02de4edc06b8bc1092e46249ce40bba80a00dc19394e3029209b48e68807100a45fc44c8079031649c468284bb057a09641ae816f03e20ca406c81e307c2125c2bb8731273a0fd47b44079a80a56fc01b845b04ae1d7203ac4790af226da012c00100130a3488785d3151653242468b68800301e400080092142380401c903b21461a3c03082770c2e22ac01488070ffe200c8cc917f21b24a2487785bd2102012c0128f0b22fa))))) (q (q (q (ReplayFast.packedGroup 6 0x19c8fd83ef080e09cc34981cd27561a7c24b840f2b1a230c463889910a6034449f82e905ca13e41f484150532123c235818301a9073616591fb080e07341f488131a2a1784207861708f205ec3b9950c8bbf50a454a45dd8c2e4d022edd4e31a5517462b380608b9f09ec57c41218c620482091c01308de048a053c05900be243497f40038006029a2e6c0031669172600191b48b8f000c61d45c3800630f22dbc0031add16360018d728adb000c61a45638006390a2acc0031d39155e0018e3c8aa3000c61c4545800630a229ac00318550aae00182aa8a57000c745451d800639c228cc0031c9d14360018e6c8a17000c60f44ff800635fa275c003186113a60018e3089cb000c71644dd800638a226cc0031c55134e0018e1e898f000c71144bb8006303a25bc003182512960018e8c8933000c740448f800635c223ec0031c8111ee0018e3688e7000c71c4471800638ea236c0031c6911ae0018d7888d3000c73d4467800635ea230c0031c49110e0018e868883000c611442f80063952213c0031cad108e0018e208837000c729440f80063612203c0031b0d100e0018d7687ff000c5ed43fd800638fa1fac0031d410fce0018e2e87e3000c71343ef8006360a1f4c0031b010f760018ea487a7000c73943c580063ab21e1c0031ca10f060018e9e8777000c74b43b9800639da1dbc0031c950ed60018e488753000c74443a7800639ba1cec0031c990e6e0018e928733000c74d439780063a8a1c8c0031d4d0e360018e6886e3000c723436580063a3a1b1c0031d510d760018e5a8687000c6ba43338006398a198c0031cc10cae0018e448653000c73243218006396218fc0031cb90c5e0018eaa862b000c72f430d80063a42185c00318650c160018c188603000c62342e780063102170c00318590b660018c2e85af000c61342d580063092168c0031d090b2e0018d7c8587000c5ec42b980063a5215bc00318890ab60018e988547000c621429f800630fa141c0031cd5050e1ca8f64812b0d6c25b8abc80df1d6c83f85e3034100f60018e491d22161c03782db007a35f404a82831d261694af9898f0286389a141c0031afa39ac74a85092b8211f4713403d80063a446be8e491cd63a5413c91cd100a2264906880710ea01842e7925f007a4f54090815b070e2d7c71d41178006051c7248e6b1c4e041c4ae95dd022e575c1ba837f1316260420e82d51d3226143ad952284d7161c083803304d312845c442678ee611e42c18556824b000c7d5824f179e38eca6b8387024a3a4a012c5ed100a48340124265800601ba12fcfbf000e42a2124c02125e908ce00182db00dd08c65438793150908965dd84e109c62a1209ec279027901d60018074844702242e4419b833611da10dc68d2a11081696a94fa83e31a44adc4129834e144402285890251078e18593688337216c0c2856c83131b342838185162e15b20c2c5071a3105f63b9857b168226ec23f8b3c82f7224c45e95fd2c2224fa04ec773013905e635581cd144d031e30b80c6800b00e400241778c0217ec985413da39a43541fa4131a1fe3fbc94240dd8caa2da44e840d78c2e0a0487e40c78d1a2bc200bc09f10ae031c00b40d5872a54e4598409daa3a27e4206914b0e420ea2037c0d5074200046be80a71c4e00bc74884a100ea0b34084806f1c92024408a85870bda06445c495f3204a25c4401880506c216b4944920d0f22294c871809d02f501be00080d51d2235f40538e270942016403a8c2b1d2e037474a861701ae38ec0988e5b00de3a4c23c93c9272a225c0098135a5121932098c27f2bea55bc74940dda46201d206bc6d31c4d035603a8001014e3a446be8e271562100472d40a7800201d406a80d702f200047488d7d01aa00dc3238e950502029c72440d78002035471d8e911afa39242c385ed100a226418340d5800203548918e931d2213cc2bc8d7d00ea30ac01480d71d2a1bac0be806081af000474880d522463a4c09e80a51afa01d4615817d00c20adc24b8d0b01ad03560008d7d00ea3a5c7488e3b006e309c615802901aa3a5406e80610862052410d81311cb6125c13f8cf70aee15e42c28e931d321ad47428223044904c601b80dd00c2185c10d8e5b04fe43ec40387ff22fe20ec86c84570b7a19047ab873115720e1c14283e281bb185c27c87410502318c403880522fe22648d540d5984e30acb0f90ed092e035406bc2911cb503560308e91184e30ac6858e9301ba3a1203ac07500023a446be8e6b1d2e389c250802f01aa39242c38107230a4f7c5c48803100a13c471d9289241a294c0d98c690c7503567488d7d1c4e12847358109230a57cc40388031d2645fc94484250c9a38ec04d907500c20ab4b1b8e5b12663a5203ac0011afa39ac74b8029006e017c403917f0c8e3a5413c80d6800300040049081214648c4850800725da3ef2004c001001201d407980d51f6203fe8438007210903ce6dc8e05000e381a06ac00101e6000400480d5022a016403a8fc31d8e3f04084861701fe239c0ca85a51f7e15e427993c908f2248423940ff8da613ba06ac0d501e7161c47240d580ea00247e18fc101aa29740148fbf0af213cc375962100c103567e0803709de13e42f688070ffe20148bf889919b63f1406a80f300c2239c5c990d909f200dca7182cd00da) (ReplayFast.packedGroup 6 0x57c13c868f234a466439c9283008a10143d0415f819e03dc891807501be014426384a125064b4c0fe8203085d03de0148075019e037c02880f708f6017c402889919b6058207bc0cf0b2e12043458617005201d4028827923321ce407b92830ac503de067807504f222ac403917f21de16f42cb848108aa00dc40192890c2e00a434591990e720144941842509d1037e0b980cf819e0144049807500a2057c23884f90a22099416d82b9179e01a4156802903b1033e02880750a2209940678283179e0ab42c280df02be11c206fc51104ca037c03084310d4255aa06fc4f90a220994974835d05b60ae406f8068819f01d4028851104ca0b6c15c80cf0aee1664156873902be03dc238415f80ea14449268264819f014403a851104ca0b6c15c80cf055a1ce42c2815f08e255bc8dc415f855a05262c2851104ca0b6c15c873901ef13e44b98068819f01d4028851104ca0b6c15c86df0efa11c4067806101ee01a2067c7910a22099416d82b9086a033c1f88425103a20144558068819f0e8416d82b90cb2052403481e51156056c3ff899721b21dd4372407580a201a403a9283019e01d42c880cf00c2486402883f101db04249698f2706b9033e028807525060c32061c4fd238e4b0c2458ef880eb0144061830d00ea0144156805100d2014490982b90b260b5c90c833f07e2335c2e840c380a2165c06184fd23e64c94067834106961b1c06982b70e2a1e249578717038a51a2067c59709fa47cc0cd9325238e484c596814d1916033c260842d06a61e22061c05107ea039c2ac80ed02e6030a076c051034e155c2e4850909364934ab784dd078211a42b380688187014428680e70ab2030c1e0806904f222ac403917f21de16f44019289264a0c2c16c82fd08a2137424b80eb813e1932073c597274d033e5808b1a80eb47fc1dd4051a47601d402880eb02ca13f457784770e4a1e241a991c50032012c8aa845280eb03ac2d7826480a3039c0758051242e0992028c07500a21b541a78599031645e412d8aab098101d6028806d01a6033c2cc8075257a121c65e82731a9d01d602880cf0b3203ac1a0834d00da0b3412a80d3257a121c6aa8cbd1a9e08fc3478afe80a3033c0c585992a5603ac073807504ca13f40c6959302de484c14b815f00a20674a3f80ed153a137c0a58b0481db03b41ba92da833b014406780e7031603ac132959302de484c0af829700c213f40c6859923e206749629525003e4a84a9e419d84ca06741d1405181ce062c075826509fa06342cc91f12a5610ec02892db13f606620cec611074a072c5a4852d09bd05be0c580eb01ce099403a80cf029a1d6c21a8537290e0cdc8bb83e707c20964555415f82be2c7a078c0f1173a0dbc52f40f186d60db453d40e78112166424140cf83161664a95807501e2508404480cf0332594c0f3842b03ca0ce40c68089272e008400c801f298e06640c580cf0e4657340b780e706ea086412c828911e6055a078c0750c46062c2cc952b007205948f890cd0ef603c4193833e81e3122c0789155069e011c0fa416581d6099203ac18b0b3203ac9d1816528ce01d20b2c59903164e8c0758f9304c903ae16294c7237a05940c580470096007c0758509231e074c2b791550c4503ae8de8021252e059414482c5298e022416d8019271203ac5c681de82cb0b14a638089237a062c023804b02ca141426084750339059616294c7011249b40ce412782ca00a4a158409024d036616d873901b111d62cc938e81b3036470244678dd21d92204c1b521010676477938905b640bc8428df5211206747fb88ab00521a4c11f88071006201488e917f22da226414c953d0076015c08484e31dfe01ac3ee404d809a4212038c10b00e104a61c890ab0a2a07f42048fd325a640640948f1f1c2e103e11f8105005609c4a3a8807100620ec8b6928900ae00cc005849727d20832204d09721560e4404491e5081e42da094d097215604a41c88089081104a60949187216d04a61c8804b21ca119c70b8fd30bda201c8608475203224cc0944475920e42ac2338391011607f47e98e170b7a11ae0858a00825345fc85583911c2e022c0fe90bf04f243bcb1b85bd281a04a2233d0ab08120e42207c391009642ac0448e7511fe3de40ad89191e3e102601b95bf171a1212110c4770442141c8fc440788ea19fc0c285748807047428743ff834e02c462443ef8d4620ca1f4d1cd222625321eacf2507a50d0e2048b46846308c454442cb8c8e0fca161d2d306b900ce019823f020a4ddc922429b80e6163c3018a38840f410c9ce41cd8e3e4fc20c0c6f3153d037694c85f081ab14c41ea852e80d34b4c034846681a309cca80406981a20b0c0348cdd081d01a603480d185960d0c16184ff01a21adca0f8181011a103c2c680d507de4ecc2e98a8b0032117c24580dc81ab0b2c01680d5080e4a0c1f488130bd2185c23c812d091e073408582c307fe0a6c4498897113a4a2441a926b02b6003c05c85b721da1d6425780a50f021cacab6400f8026003ca90412da4ea058c5be40d581aa042c09681cd892e128487685b6825b0b0c1ff8207209616da06ac68d0c2e0fa4409847902f61dcc2f0950c81a3100c06882cb21fe12149b78483081e4eac35983ef0aee185c24b840704e604b439c866481a3100c11f82cb011e)) (q (ReplayFast.packedGroup 6 0x19c03480290a22058402f880722fe010401f943901ae1a2c2de82650052017c4028899090215dc61b845080830b542b69283054500fe034800d007e032c0338161032201a430b827f0052032c02f880722fe0394401916d1076040419e833b047607b4020841f00ae082443f81052919040603480cb00ea0fb401240e58e7e170432040758052017c402920d100645b4403883b04fe01d405080570482107c43f887d10c2161c0d980e502021ccc27b942a8203016402f87ff26c609fc080888b282d040613f805908de13d43f681ef03fe232439f8ac08197032c1cd8391073a48d41d340cb80a20ed4941841a8143002c050824106c20822050d551083d01d61b58101089100fe006816100ce185c0348029115609e434791a52332201c401873f0e661ce48bf9191107645b4944863d02d6070c884946d047e16fc17282a101fa00fc104800b00ae042c455880723221a3ca36823f100645b4014805706d609e417282a10c2e20ec884816b23321ce48d2842110fe040c430403f80520d8401f807510be032c42a88c9064a1274050924481fb15142a89283060100fe1b0842110fe21ec42c8325007e15440288304807f218401f80fc8387019c0b0868f00d209e430b802923321ce4006817da5a60d7418a9283065105ae14e823d05c905a618a80510655032e20c87ef00eb0404a35400d80ce058403a868f00d209e430b88ab100e45fc31e85bd00b21ffc559844b001a113423c88d12ac6200c8b6883b232200a48cc87390e661cfc8d292d308aa114401b849703d2032caf98422819700a4884946d047e1fcc02b82e510f60dac150842080eb0584279806700d200a403a80530af21bac1c681bb25a610bc13f95f5098e43b417d80c9892e33dc23d407580da4b4c288826501921a3403a861709e600a42bc86eb08f2507c04695f3019657cc27980290af21bac30b805904fe4e943ff8803100a2acc8b68899089a003422590390976134c25b810b004a06440f4816d129a015c24f882306d1032602c851104ca03243b987390f2214e430b86b702f6255c55940c9a5a6144413280c900eb0c841b2827f246a57d41b8807508c1032627980290af21bac23c8617283e0234af980c90197109c195842305f604b423640c9a83e1adc30b80590a2209fc9d288070ffe45fc559863d128e16f417b845108aa503c00c803717a5019e064806700d200a47f38a8a80cf032403380cb05a248c40bc40cb8a220994028936f011e28bc0b8406787360ea49b780cb011a019a065c39b26de4e9c03480290a220e742d3808f00be0a4440183152512191ca0c84d9183605a2064c16b01920e5c03480292be640e427240c98a56014428c82b902fa147403480cb062e1624014805f100a226490685c70192105c37081c309ca43b417d8497273a0ff20e1c0510a3201a4014805f100a48340be851d0192105c370840d0216162444c84a104d6409428f83fd06321eea0bec06925a60cc4a3a8805241a0b3415c817d011e1464242810b285e1acc18b417d82c201a496983310a560ae40e594750ffe223411f8271059a170c2e3805123f60e5c434831709e611e42bd87732bea1a442a984e502fa12cc67c845f08c6070a0e5c0690dc24b4c1989475100a483415c945f0a3201448fd839715ca0c5a0cecb6524c505ae969833082c301a40b083c102d6461c1f9416b82d60f4c0ce83c3021605841e083bb230a1ffc40290d9241a29441e2858b0372105c24c86b707760f0c03983dd0e5203bc23e419d877605ac0b083d5078105860b583d3033a0d8c0b083c31dee0eea0b0c0290396125c25081608397017c402889907764da47a783c501960f720cec16b24620f4a0b5c16b06c6074c1e181cb07ba06741e095f30595067651583ba82d7074c1e181cb07ba05ac24c81d9078a0eec45584a5100a2264401916d04f20a7c0ce859d078257d466d83f305f611f20cec3bb25a60ccc11f82e7053e067424083f3275657cc08483c10416053428084a3007614cc121947083b3074c1e191fb0775074e16683bb034e042c04781d306c622ac402920d285e4a9c1e241d3a6de0eea0e5c2cd00a2023c02883c307764dbc1b192c724460f04b1783c482d7074c13a81cb0786104c0b541cb805207641f981cb00a20f741dd85a10b3a0f141e084f315cd076608492d31e4e0cca0e9c2cd03a6023c2bb84830775074e2bb83bb00a20f7493e857f0789072e1dd927d033b0f1401b864706c622ac13c8807100a45fc44c918708a60f04035c49700d5063624b8a8a815b41fc0a39471092a02b4958876e83174a5c1e592f483074fa446f417386920d6412a95b082df1a4ca7840fba5a647cc162848d11b2094400e80fa82cb56fc8aa415f8b1e4d1c1ed84de81ef0d1c1a983570cee3082073c087122d01d603a90ec81bf15e437540cfa4a612543108b5708b1026e38f911080eb125c0f4405180a201a406780e7019e165c94280df00a200a403a80cf0b2e017c401928901ee139425084250c9a0ff404d850903064a0c09d8b510ae103de02880df0b86171c82540df81be033c03a805101ee0f4c45588051132057c23e8cdb25060f120b0d0ed07e5057e06f805101ee0f4c4558803251201d4891956f07e6126408484a1183a4b4c19940f78052033c2cb80750c2e03dc28481830ae2) (q (ReplayFast.packedGroup 6 0x19c489f936506c90246015800525a60c842de85d30a56185c034827f01663c9c46f847307721a34338836480630584018809125a60c82048c0050b3a069c009848127564b4caaf8093084605a404e832880630244002859d006212049d580050b3a024404b8030813b04242bf8773116644c453f40978902034c3a4409388be117400c8b8c8063069c05e8031000a16741c6846104e2024c24b8097274e14aa04bc0050b3a185c34794352332200c3989289296a03ac239409388a22a2c2de85dd0a550246792800480cf051c50d4023a85e4514a3a401389fa47cc01f4005802600fc00291ff0619004e002830d0736008c1dd80670026024404b83f1014a0ab43b980a70126042404e857f01722d3410240b993de25f429382ef03b60eca053d23100250296002830d0026194c002830d00261d5c033859f296a0276141809707e211c404f80690122125c326881d100a51d4161409781220014255830c81232a2c009c023077601a415c806700520e6c002830d05ae14d4009828301261c3ca1a8279100e45fc87785bd25260fc4076806105a2140449b82ad0d760272009c02307760ae430b8069005202440308281014a004c156868d2ae9004e002830d00ce167c9d0847100460eec034802918c61ffc1cd84790c2e536400982d110064a2416b8535014e052c1f881091a26025a053c59f0a0214c2052c06900c20014186849709560fc4659810910064a2460e809788020d72048c005061a019c16b8535012224dc28082d08123001418680670a6a10e401183bb07360ab43b98005061a019c0a680690572185c014847908e2024424b84ab07e2027c08480b9102e2074a6c8805126243ec136949c81230014186918700460eec15c82ad0d1a0fc4048862306b90246034861704fe060a033c005061a019c141809100c2025c0778470812f0244030811f012d0246033828300460eec04883b500d20e6c23c8005061a0e840528471033e13ec0b1890f12fe054405382b926320d7413d8287133102ce440894e814f016430b8d46814b0ed401183bb00d20244014839b08f200141868503014a0ae430b828121f61ffc05383f1020a02cc08a80ba81973d442a040bb80b2242c43280bb2a0a257c7a8854d12f902ee0ad80f5054e14ec4b740b3876a0014186839b00460eec23c80690052024405282b90c2e029c1f88105050243ec3ff8059022a242c43280b302b60694153840b0a7a25f2059c3b500460eec03480a50572185c140802921f602cc002830d073611e404880a707e20414402920d07420454b21854b0a9a25bc4be89ff1ea22b3a059c3b5000a0c341cd8023077611e403480290122029c98d83f0814f24448ef80b3028a03d47a880a7131a15244cb40a5800a0c341da8091014a24440a28a1f02162572052c005061a0ed4033828301220e6c1f88105022a16044b886530b55019e1da80690736019c0308275241e4732033c067057200141868a81012f02441da806900520e6c002830d08e2067ca0e8163013e25fc0a783f080cf008c1dd83b50c2e0e6c0348029286a1ffc440847100ce0d74402920d059a025c5998060812f0244002830d13ea045a033c06904f200a4a1a880722fe43bc2de868f059a02441da8005061a08fc2f380612526045a020c69303aa220a011c005061a0e7c1684005800a0104156800d0c5634ec2f582d0800b0104156800d000a01a401183b50bda1ffc86c812505b6043a011c023001a0b6c0288041021e0ab2011c051073613cc0348005001a0b6c15c82d70a6a3eac974862b05660a142a1824f1d0612e4238835d0352008c00e81f9070e09fc414828f07e100f62c38268800b003400292e9001a0184002806705b60ae43a08041055a0d7403480bb012e0ed2002c041055a003416d810f00a20014288803d02a9001603080a5076a003416d82b90e820104156800500ce01a404bc3e9179e0e6a002c061014a0ed400682db05720a0c04b82770826260c4c5829703e60fe41e782f5000902ee006802d00a20e6c27982db01be0ae2052c05107360184052800d05b60ae427980df00d102960148068808301040a48470808301041da80510f22144405d83f10b4602941cd857b09e6003416d82b90e7201a401486eb00c21be483e878b01960a0c0498279138627b44f7846728624a72065c041076a01441cd84f3005215ec00682db05721bac03087910a221bd205dc041076a01441cd857b09e6003416d82b90e7200aca158068808301042c4800d05b60ae439c80692c5e00a4a15828309f23eac23840418b12018420b804107e249dc034406785b60ae413e92e906b901060308589001a0b6c15c873900d217b4014942b050202ec403880509e211c443a920d014a346a01fc03f001a0c3416b853512960b4201fc051001a058401f80410a1a0edc0bc928325a615641fa831f0d1e1074139823f25d601a2020c03f00a216e201fc00d007e41742ac830b02e100fe028800d02c2185c034802920ba0edc08586b725064b4c81383f5063e1a3413f93a52332201c221873122fe18f42de845508a2006401b845f022a157c55d8230801b05840348067001a00fc020863f01f900fe01f8041801a05f40b0806700d200a4006804100be201c402917f113257f4b08936880834b4c0b4403f82c2019c034863f001a) (ReplayFast.packedGroup 6 0xd1c023818f015203e40518f5101563ec484184bd0216160436293b7144a29fc53b833502da1bfc52b82b1221e0c2452780450cce08ac18e88448157239c002408f810e004c048808f028a001408a90f51f6215f484140a78b0225c2047c005010e004c166806d0156063c04782bb0d4a46fca2a82c704222e640538d0722f65942047c0050156064c0c78013059a01b405c94e3276a131488f86b5011d02e60028091031e021c00992b11f62420c085858112e2046c1c181aa815700142818013012223fc3b78137003e124c8df80cb2105021e0028091010e05fc21e87fb000205042cf81e4814f001402480772b510296002834706a6063c57540a3800a063ca824097800a341c575408f852655c482d408d8e7a1ce4370408b87b20e12035ca7f14fa1e6452f405b80a202340a9402380a2008c08a803d00b601440358d6a80b7014403581530046045401e805b141a02ac0028a0d0b2a11fc2288a151516132427085d7141e285c54f855f0bee286450d95bf0f2a37fa02dc005011e008c028806b02a6045401e93250116025c2ca847f142a016c50b84d5141e3d049f88a190f4e596202dc00515761584a028a0b00b636da04bc02300a201ac0a98115007a284427384cf142e2aec507408f800a008c028806b02a6045401e91f3011e0fbc04b8a110b0e162c7084097800a11fc04b409d800a47cc942869f012f1574939408f800a013e5338db6807b042c0848d8880470014027800500a2008c277808f02123b2401e85151d8100f60288109005208748e688052506226401e8070811f014401184ef011e3b2404f80911f3208748e68803251206dc9698f8908a2024e2de8a0081231454002408f800a008c02884ef011e145401480510ce63b02047c02900a208748e68803100a4a2444c842525063b4401ec58519b633dc0c68ecc8047001402880230b0e01ac0a98115021600940c8803d14222574049815b00962aac2ca847f08be28542ad855f08ee286c3d181fd05be096c502403d8b0e0144014810b032217b408a8093100a2574508920d1132165423f8a15007a3b94aa98f08807b161c250803d0a3e1ebc7b14023804601ae002804f80a249340478509037a0654027806a804701440a98091020e008c049c00501164572011c00500460244083805102a604544ae90312506012c22f8a6703fa12d4824858b142211fc2af8a1514361a343ca904716d22862011c051022a02440a9810725a64a0c049909100463fe2049c00525a6041c4ae8a67081e4044809858b0d22284423f83fe812300140288153022a042c4ae808b1dd24b4c9418edb00463c62047c0050a1211dc0ca96190aea101c2ca840519f50236002805111e657ec95f406b98f65812034c199098100fe6ee81fd1bca162447b4013800a01a401f804700960144009850900022fbc8aa9630802700140ca801280d300142848195239206f4034808500320782034c2b1000901160028ec71e1e001c788403f800a586cad082bb01160992009c08b11f100369f18186800b00143238012800b004c8c3800d0ab20b641858069002600dc02283c1088611542de80670a1a0014140827f08d2028c18f4005801a00fc022844300d215641e08013006e11542de80670a1a00141db90ed095e129c30b839905b247343ff88810aae172c0fb406784f2144a002cef70009011600684431a2a00fe0348029001a01441db810b007e00148db83f500be2014906942f08860abc286403180be451493a400d80d200c4002804502320032022c031059a00341578441000a0b34036851100260acc0664031808a00c428c800d00a2004c06d852a80630034033806b005201441d3857909e61bac0dd850b00a6004c01b92d321da115462e8031019101ae028800504f222ac403880522fe226449c801301b6004c1b2806b21d9019e1768004808b069c00282ed001900c613c827f085d004e0028013007e094c09840138026001401884dd05b20c2c1cc804507820424034844325a60c7c793846900ce156413f93a5100e200c402883b11a245b4906808d047e023c45a820a811b00141cc802b02120b84275850d0d6e507c0468481076e169c93592490f220fb40b380a10cd2082a047c617000a11e4207868f076e19ac8fd877307e9019e3558a8b0ba64ecc00c881308be17bc32a8b2909160d1c97e8254808b004c0188d15088500c6006804500d257cc68a83a88027004c0188067000a4a142ce869f25a63454181845101ba172c166806d07520424034844106e20c847938565077202b423940678062004c022cd1508c100c6034800500620cbc0028013012200c408a8093021605840478a51008a0c5c1cb84e50ee64b4c133833107fa3c9c370886900cd011600980310122024c002810b022a023c528802902c2185c96986b7090215dc02284d9062a04a48c2827f0d1a20145639199241a1e640dc4045800a024400980310126042c08a808f059a01b45288161141213a419485651e4e158c0628044811f001404784851026034c2fa82ea81270014009809102c200c4269839d022a042404b955f0a32106c3b9868d158e1adc049808f116625f2048c03101220dc204bc031065e0012048c031022a042c0b0801308c2001496983210752024422a84510036125c03490770b9e11cc1dc874d028e)))) (q (q (ReplayFast.packedGroup 6 0x2249dc8b4724e502de05b89070b1e008a05ec0052a22021205bc45508a2120401b80d318f2008a052d297000902461d780910f521e743db8bb0812302443d287b117ad02465d68797175d001e003808f075e02443d487970f622eba003c001034607f400382e4812300042bd85831f323f2c6dd813d1f91023e00081fd025208fc7c8901303d2375202aca9900aa2812037c00107c652bc1f24045800a01ec9de403180025962003c00103fa212c4248d0d113e43ec70d8d111c39000600280011fea001400084d701960992000c00500620244000805125da420a000c005012200047d88a67000a02440008fb100623efc2ed82cd00da252c1324001800a02442ed8031017a000412f806f0562001404882650096042c04780bd0052017c402920d000e0b340368aab02b606cc2c5815d21610006048804500620354841800123fe4202000c091011e00a402f8805113200042c3830703f5011600280bd0122001c01880011ece3dac2328f588063029402280cd012200c47d840a5800a011404880bd011e176c05b827f014902de0668091008a036c77f809f01820424047908704ca13ec05e80290c3220a44038803070e45fc944864d016e125c18c86231fee344c0308431029a14dc1f08da72111036e04880c101af461c1324045800a4bb40028091019a00c429c8045025e3e1a022c005017a024406a808f019a00c47e1861704ca09fc9d287ff230e4364aa08115008a048c084815b16aa247206aca67000900c60478029006103360028091017a00047ac80cd09de001c5338f6a819b00140488001144503060738004816700a405940bd800a02f44d88005017a4bb400280bd018209947e080cd214e0b3403694e3129503360008f69018209942b28196818b163c27e819a817b024484240b1a9ae2c8484f40a5835e3fda047c0050a2a023a045c0d50115023e6fa8005246203a497680f280fb0d1c97040139e1e3c4c78686491e15000600282cd012201b4000843704ca001403e80018162000400986ad012201be0628fb0802702c4000809100de004c2d5808f210500060029405000a00040378013014a1ab4179818f097e2ca436286cd017a58ac3b340a5800a0ac405240bd80de024400985ab0a8d0296002801313fe01bc04885ab01560004166806d014a2aac25f8b290326431c06485ef15b6033405e8546819b000404880cb815616c205ec6cd0d8a01bc3b380bd28350326adf8004817b1b34362876722ea1d32058d2a30001021e54b87b9010e1ec43d48ba6810f1ee45d487b717a1000600980050122021c00040ab8bb60012043c005010e1a84939806f227e02ac17c90d68157245c00240a98052177a04bc9e31535023e0488fb100de422414a80c4810f0014048806f13b616a4166806d04ca196416d82bb0d422e640528087259602a404793bb012d023e002806f0122099416d82bb0d42021c05485a913b60b340368b99014a4b2c04786590216040c6488c951f7a3f147e0873916f22e7c2e6822704562cec2ff8bc2812f29e45278a5f14ae025c53e40a988ce1c74064409787d60ec43d780aa811f0d7c086811b14be0d8452b4087800a0b34048806d04ca1a8415d8b99014a0b6c03789db0b52023c8528fc5025213cc0858097010e0d7c08d80f0812f0014048806f05b642bc166806d0d420aec5cc80a5178a29e408a811b06ea02c45c58367171e3822047ca970e2e06c49d6871d097e500c3b286f30999021e002809104ca0aec16d865900de276c2d482cd214a3f1409490af0d2a13cc08588d51086021c37e873f093e145c44e921b0bda3822043c2cd14f62e745bb917b07d6234c59c406f800a0b34048806d0f22004c043806f04ca169432c82db05761a945cc80a5011e02a406580cd223e495c3bf90c7012e0bfc1af8713017a1fac261912f0eda134436c80d7173a2ddc5e283eb044e0aa434a40d78dfa2ef42658bb6819b00141258049046d032e3bc80c98c521a1205ec8d90bd61c4c305843f0fd502ae34a88d511b6210c46e82ab06762bd2054c09100de3eac132408f94263ef42bc8fbe80df194c002809100de042c04392a3011e140c00982cd00da176c06280ab0866051c3ad95f7017a53d455582f316aa1dbc7a88393056a2a9405483770d0502f66a48004815702ac2bb80bc818b03fc00240bd800a03cc8e68805241a06cc0ad88e701fd02ae002806101e60a0413d9085025e401a037c00505620014281808701223ec423b8db9230e325c166806d014a2aac0c9806f014712a41fb406f9d8e01bc03086230179023e9518503010e0b34048806d011e028c64b84770a6614c43a983f68147024400980870a06023ca5b80a30b02461c05540b996525012055c10b022a2842051c00504be429a047c0050122023c2818087002605140a38061014602ac095807b01722ca49c680f3008a03140838f271772402400382f0818b36e47638bb9017b31447c340b9800a024400980870a0605140a380610156056ca028fb1210649ac4178d0d1bea3bfc659910f210902ae00280a30122021c0a281150a06004c166806d017204ec00d89ff01763ec40558705210e001c06790848177501400240b9800a3d4447380ab89863ec4841810b0b02289453f854f14dd028e0028091028e01840438145022a140c00982cd01c2) (q (ReplayFast.packedGroup 6 0x32d440d8477014641fc9a38f390aca3f8201fc001274a461476940338002377482382451fbd00560008791000e174c00585bd0b120054014805f100e45fcafe8033092e43b42508eec8067001400080070ba6002c014805f100a226428880a90a3e4e748268b4b1e96475c01140158002002c3c880070ba616f46f095fd1186226400a849703c5005600080070ba6144400590ed007e3632005c0050016022487f8005009e002c028808928ce1684060800702264a2c00a92d30bae180c2fa8a9f2b7e018c0198dfa80c700049178dd8806737f46fc8df71bfe1ce40bd89410065013e2e98006801700140058015009d002e0008005002a37046d980070b7a4b4c2e98db11b7e00b411f868f04e643bc6db88c12b7e45b441c85f70bf217d41068b3f001613b41054059800a001cadf93ab0bf228ea01ec00500d2084200ac005000e16f400a803d00a2022496985d321fe044c30186010bea56fc1088055047e3ff40338ffe80ab26d426a89b8807b00f400385d31f6e001c2e9803d002a4b4c7c6821d0b7a01544ef8a0080ab001400395bf0bea12042bb85d31952329c87691872096125c7e481cf1f9d00f60028015043a00a400385bd1156019c403883b25a600f46558cad1f1e08fc500820d1aca07ac7dc80372b7e5014825845a807b00149698a671f0a000400292d30d3e05cc53380070b96005445588071076087401485bd047e2804106810903d632341628ec5019a43b200ac005007a02240028001190a32240148059000e16f47ca92d30ba6299cadf94051f023e747cf85e10bea12cc13f93a50c2e120440387ff243615dc8bf883b0b6618f4320868d03fa4a0caaf8f9b1f3211e4af9865b0e820394399801508961af4106820f0fe20904a4a403da1fe00f40028001000e12142fa95bf1f2900f60028001000e00f42e984850bea56fc81a403d800a000402880070b7a00f482792d323f612149458fe503fa1a2c824827f126900f600280010c62014400385bd25a6175c8fd8483090a4a2c0fe80c10aee17d454f95bf20620014000805100b21ce4afe88bd1186226466d803319da3f847a4827f044606d477540338e7254843b9895a804f515c002400d947a139c51c4007800a039c04492d308aa114400c8027006e125c003808502b60034941927d2abe48542bb9405006600f4085802503663fe405b8830807b3ed47a78fb2806700046e48dd9007a36dc0d9882f106220648b68032808b1a3c51d40338066363a006c00508a2115400c8007010a003490a80e701124b4c01b804500aa12a42518063022a438403583130146218c23b406b80020c3c1319263052e0d3c1a586750341018e1ac806e80ab1c0cb06834100fa028c9294045800a018c006886908aa0064003808501ce022401b811508a2125c96986c30d7e169c9d384810302034c02292cb0c0e58343768abb06fa01f425880db08ee01ac2da839504ba0152035c0010b4e04540ac812b07425304136807100d629844ef803d1aca042c09e873902123b22035c06b011e2a343d88a64811f1e5c3d28a6280e3169c038808f01b90116002800d01ce02242d3845108aa00640038085006e04540228153031e02e65948a72808b0014228800d01ce02242d393a703021204031886908aa00dc08a817500e22b2a006c455006e008c2288063094612a40628073242e1c2406984ac800f0014073806300f6001caaf800d28d206149f2400d800e557c22880e7001a011405c847f0a4256b407440b9800a003402280e708aa022401b811508a2419c240862d02ee29ca022c0072abe11440738063219603a4069847f008a0d14116960d0c1d0116003845125a60114037c0010692095438340458952128c06f8a32801b001422880070952128ca0296450ad5001e002800108aa00dc22892d301ce022403186c301d6001c23f85a7001a432c11a940501722aec1a382550c250036000860d0c1208b43898254800f00140758455006e114435f86c3023a039c03d802700364b4c044806324fa4e9c240948b01a6001c965960d0dda2aec233837d01b611dc130825b2ada0e941ef81530ae5001e345811500de00340ac8a73000a0004a458299092e2ca42459067068e0d5c5569423096256fc12a8091072a1bec2f0812907be09b4003400d800a0004069948b0d7e1b0c03d81150f3e04cc37d86f314e62ca4556804504b2024400680710fc101be002811502a6100c23b82bd0582096c1308a7300020454594848b068e508c12a806f00ab003402a40eb88aa00dc01140e98c1a18241c0960c81cf115401b80e7258e008a073c00509064dbc22884850d66073422a80190102034c01b801b25a6039c2d385290a4211dc051826106b604e445240e7800a020403f859d1cea07240df840308ee098412d83e3001a260a070c1890cf6008a06fc0a30a4a11da06eca41147228dc518853f0c6641ba006c0010019036e246881b0961033625384af033a19ea031c063250902e600280b908a100e601c821e819700041a28351088d030600289cb0686020a05bc001251245b47808fb3006640c2031c4510c5603042cd86a308ee123422a803700c612c43638005000202dc07d40c1800a02dc060847f08aa114400c8037010219e423b8521023a169c73a850e8183114405b80c10606169a060c005016e) (ReplayFast.packedGroup 6 0x17dc941800b0216003c28885d30b96069c01b90ed20ce00c494880af0be60c4407d4031946e135451e402d8002001400385f90bee4b4c3598173250649f43c8800b0216003411f800f0a22175c2e594052c8a00b401b90ed094e0bf422d8e792262026c2568b65155628f451f84771462095c36d8727145a09bc520402d800a5014005810b034e001c08a838f147a113c2708a34802b0014007800d000e174c2eb85cb25a6002c0d38dd117ce042c00a8dd50d664a0c6e785551b8e00b453395bf280a374c2fb861708f204b46cf82fb03ee04542458030805b4b4c6e44015800a003c00592d30216001c2e98dd10a2200342eb8791083a1a4c39c8a9f002a17d4adf8dc8802b000400581a7090a2a1c0eb8ba8801f001400680070ba6175c2e592d30016069c007801517d237445f38dcd1036461caaf8477022a3754349804f1b910056002800f001a002c00385bd047e0054139802d21da461c085801902de384435992831bee299cadf94051c1e17e48988044805b0014006823f002a09cc007800b034e001c2de810b022a00640b7802d1c222ff43598df714ce56fca02838f1c1e17dc22780318d1e0892016c0050016003411f8273000e16f4085801902de069c08a955f005a299c6ff402daabe003413980070ba600b43498030805b557c00385bd001a08fc00c85d70b96002c174841d181a302c40d8477014601646ff4019805a212c426883701690056002800f001a001c2e9800b034e38348c3955f0216045470d858b0536384c6fd8a672b7e386443485f90bea07c2007c00d000e174c969800b0b7a00a40078015230e4994807823f021600ca00ac00f0052003400385d325a6002c0d385bd13be0054932900f21f608fc00c4015800a001c2e9800b034e045400685d70b964b4caaf8015007e334480d8cd3203a206c34884771ffa013eadf85f70bea028c112403f800e174c00581a713be00a400685bd047e09c4019d1cd0033201ca838802802b001400080070ba6002c00685cb25a61a7c9428a6702e601cc2bb8ffd04e234c48498f050f9a581c4918f5f015a1b82007c005001a4b4c00580070b7a22ac402920d001e299c00a9565021628047aa9000802b11ac7fc400f800e16f4006806725a6002c007918708d64042007c00d1156201490680070b7a019c969800b034e359450090112abe3d5480f400d8002001400385d70b964b4c00581a700a600340fe955f0d6649f494181730aee00540198a61001e37747ef8ee9208a00fc13f8565280a0a9c7a389ff02b61e04ab682611555003e00081a714c205cc031802900be201490681b302b601a4027849708a600640009033000a00a402f880325121ffc007919500d5003e000800f14a63b92035c001206d01a60028001228200a402f8805241a06cc1f6815b11321ffc446840d0b7a2a440fe80530bae172c53395bf280a17dc25989ff00d213cc4a681630e621f8c3b88f510aa655b423c8f4c80d30004014805f100645b4403883b1fc2339c675827f014201d411d820a80c7001400084111b1a377c9e48dd91126225c53392891bc6003c5294033800200340fe92832abe002c8768497006600fc6ec804f800202a4819403f800240c2019c0050002014c969800d03fa1acc0b982fd0e3e43b424b84a7002a49f42bb92832abe001c2eb85cb0016299cadf85f7095a07dc23b87270fc6103401990491bba41147a38617016500ce00081911bbe081c6d04015800200340fe92832abe001c2e98de1208e41340148f4f2be6125c8768eec801b000400280070ba6003400a8033001a1e4400392d30016069c2de803f250a169c96980070b7a002c0068033013a00fe0008fe51bc6412413f81ac80670014000800d000e00cc03985f50d3e56fc81b403380020034019918700a6001c2eb85cb25a6002c2de803f1fca378c67a904f1dde09fc9d2881b0b060414403880508ee45fc9068615054a18f201fc00100a6001c2eb85cb25a61a7c0b98bde8067001400080070ba600568298a67206900360008791000e174c969800b034e16f432c80150066461c0068de11fc63bb40828f27037600fc0278869209a1dcc1338f4b028e045450d404f800200148c380070ba63bb49698fe31bc2002c0828f270376172c2eb805319e2206c0318476807f000400280070b7a4b4c2e980150066461c0068eed1fc6378400581051e4e06ec2e585d700a633c440d8477034e09b405184530036007441f8f4b04ce4134039858f165a4d1c04a81150c02180c04583cd20b2098a006c03f001a207c8bf804e807f000400580070b7a4b4c01f8dc50ba6005401991871b1a086c0dd85cb0bae014c5f6881b08ee19643c880691bbe099c1e38da080d3000400280070b96175c0298bed103611dc8c3800b00c7069c039858f018a045430085f5018603dc0b2815e801b000400580070b7a4b4c01f8dc50ba6005401991871b1a086c0dd85cb0bae014c5f6881b08ee04140d380a308a6006c41f8da104ce34046ef820100e6163c08a86010c060032027c0010016001c2de92d3007e37142e980150066461c6c6821b0376172c2eb805317da206c23b95810e62028c83f93471b4215946ef403f80021a3430b80070b7a4b4c2e980150066461c02985d70b96002c01487e9037600fc403917f2b0218f4398827f1da6))) (q (ReplayFast.packedGroup 6 0xa6401d80850142026c0e0807f14e6280c3038a1480330424015800700a201340008009003209e44558803288a45b414c80570076020200cc00700a200040048dcb1bea09cc05d809d0152485414c845105ca16f400c404d8036001c0278e05200e3144030804d0036001c8428d4f01aa01dc49b807a809b006c003804f1c0a401c6288061029a0144853908501d61e4406a90ad00da21a43b98ae08037001c00d8003022a0134006808f0d52484c2d5897107123efc2bf8fc48037013406986ab003601f4016401b8112022c05a801b2765022e02686ab011600a47ac80930ba6027c87d84511006125c09a40938012022c13a827100c20afc7fb408b809a1aac6fa8089809a034c03e404d94b22d9c02687d101110136049806101161d5c04491692596484c2ea804d006a2a2c80581090a5a501a026c2db00120a5420a90a9009a40143488b8681271204045c523221d022690980890ba6184a044c9330ba61144a6886090a4e08bc029834706fe02e2041c3410696018a02ec00704c9005e02e80168027000c009407980f2056203fc0f5092101f651785ba80ef28bc28040758f7e2c42039c06b19fd01c616d80f080db1c3c0044067a29a0022000c0010011015601b80be809f000c787404d80063c32023c0031e2100fe0018f0a807b000c6c8403580063c4a016c0031dfd00960018ed8802b014401e84ee801f02941df80ec801b000c31c400980da001c03f800d00ea014400a8073004a022c0048083016a006c4ff80ce8013001c0078511001100960038025000e003403a801500e600b401b800f0112014403b800300fa02dc05a81411ea227fc01a80610ace03142cf8742806b001c0068075002a03bc0394015800e0054012c00f04c9005600380150116001c03f806d0b76015200ac007005a005413f92d3009d0056003800f0112185c318800d00ea014403b8479000601f48b0861902b6201c02a88d1015a0a6406380eb0d16552c064400f800e003a006c007001a003e06a8054801b001c13280070006069c08a800f034e001c047800300fa04144ae800d00ee14a4053400f800e000c03e8105034e023c0168055000e188c027807f00da2a2c0548501011611dc13f825b12c5003600381a7011e00b4001807d001e01cc02a809d02b60032007d217000e069c047803d015e0984022400d821600a402f8805241a06cc401928909b6189a001c00f00aa37d40068fb1011e042c0018ff7047e005484085ed004a200c0ad916d1bae00fa00ac00d001e01546fa8fb10216000c7fb80932525000e8c38035001e00347d8808f00aa37d469380ab000642040c880250826056c03085d9018600fc19680710042011ca9f400d801e37d401480512106461c0019081001a2d6407884f3009a50aa007c0d501ad003616d8002801703441bd8062800f003400385d325a6002c2de800f002a00a402f87ff100a2234906810b0b0e3d54a2f8a0100ce33447fe901d0dc2035405d9283203612cc80a8fa52be63cfc17d8ede80cf001c2de8015001a002c0858a010052017c402920d1eaa4b4c03380f901f6035480f9283202d03ee00385bd002a0034005810b140200a402f8805241a3d54969900125063fea07cc0070b7a0054006806704f2003c005810b14024b4c0f495f3092e43b476b80d51dc100060008120800b092400240f791520012079c18b00090026004800480870004021407980f20012078c001021d03be8f4800481db4bd400240eb80020442074ccc50009039e585800481cb39f400240e180022c8a06fc3ab000903768ca800481b7000455640d187f60012066c0012581031600081fc8187001400091ee81834f2c00240b7aab2001205ad525000902ce8c98004815f23cc00240ad95560012054d3b50009028ea3780048143071c002409d91fe001204dd0c5000902669398004812b21cc002408181020012047c001013102160428004809301240024047808e0012045c001207d022600090408107000481d407f8002338a03ec0011dcd01ee00086ba80ef000481e407580023e5a039c0011e8901c6164800480df0af4002406b858a0012034c0010889018e000844680b3000414b4055800240ba029c00104a9013e0008fdc8097022400240458106001201fc07f000900f60ca8004806f05fc002403380ee0012018c07b000900b60008dda8047012c0024015800a003c28880070b96002c0d3802d002a56fca0285f50902169c011803721da0c9c5c24015805a37fc000800f0a2200c401190ed094e001c2eb85d3005a2a7c005800d002a08fc96985bd006605cc0688c03095a0882019c00f0a22008c87684a7000e1804301803308fe00f402a4033800e180c30080d3001e144401190ed0016161c2e580e10e0a2732018c0070bae003c28885d3005a2a7c0058587001a005411f81a70b4e37fc24092850c02180c43489cc805b0004002800f0016161c0858015001a001c2e992d30d664a0c0b9802d2b7e00cc24b80311bf62fc46fc8429040e379c62e8da28063001400a802d2b7e4a0c007800b001a001c2e985bd006100ce0028015005a56fc941800b001e003400385d30b7a43b4018c23f1bf6363c6fc827309420dca016d2830016042c006823f034e001c2fb85f9005a00cc08a8a3d006213848338a348067000400280070bf2) (q (ReplayFast.packedGroup 6 0x1c0058fbf000a00047e2807304c9002e00280010a723f14004c07104c900160038001001200143c880470ed50026003802500120064002879101e601ac01080e7010a028404d869700561f02004c05100310016002800b00120de400681c525a6014c024822d010900363c880090036032c034800b06f2036c041801700a50026000800704661e44003800f001a002c008807b0bfa035400c8013092e009c000802900a21e4400440138016001c0088603003201443c8807b0bfa115c00e80270cfa1792008c00b002a1814228800b07021e44b064009803e02c402f88051132004c00490a11de2429a004c001001200448404015802a021a007c007001200143c880231c0a023c3498031005a003c5e3402d8f2201ec06a8df4802b001c3c8800f800216b402885a2801b001c000800d001608e4001800900c210540ab8ac90e7a1cec01f8e01214200bc13a960f05b600ca006c015001e00b40064033a146201c3489382802b0004007800d000a1e4402585a6801f0034003800100a24f72006c00f00161e440288037001a44fc048860700290036002804b00c20024006803104ea00c40028009082a012c001800b04724734403919110ea0b8c17486930d221ee43d685ff0c0a4b745ca8af315922e945d183bd04261c04115870d0dce171418d8a6301c622ea018c001000a012c0288e030af63802006c0050012012c03084150006002c5618b9f0f860eb410a8217139d002e00080050f22002c00780510096002413285a3231200340488087227e19f416780d5006200dc04a401f806e014409f801e80630004132908100060364093401f80aa007a006c001000a003c0e881c50096099406a9081001a0004002800f0096099416d80510f2246242d1808d15b1007e89f87870f1604cc00f80e8801f001c00c400d81ba0084007400b800e1e44018800d0056002a018c005007200c4019802523e618ac2b480bd0bf61a2201cc791007200ec89f8095004900ee01c8007000209943c291f30182037c9738711162900e6012802b813217ec01340258002017200cc08f0009005e0f98289014500360068868802b006434589fd012d00160038001000a099405280210165002e0008264800b09b401591cd0ffe43644018025121a00a401e800b00121e4401c899100ce1a4c059806b0c56001404c804f0076011489f804d002e005201cc26d00564734402920d0ffe43644038875007a002c004879100f602cc0358005004201141c3815b28861b946798061002a0efc1e585e5227e17ec1d9402b800200f401280090f222fec7028bf700461a4c01580610ed6016420a8adf03e6010c564807b01ca176401c402b801200f47028693004600943c8802b000a0f2c4ca403d801600940048791008200f402b80511b72162420e8105131e262c4ae80d101c1015e16d828d00c20a2c036404d8b120772020c28d04da4734402889905b6002c01280090f22018420a873d2b8e262c4ca80690c9601444c886912151002e01280090f22002c16d828d00c210544c5804100a201a2020c00121461e4484f87730f1a265a005c001004a1e4485080cd001600ae03d899080170004012803f00121e4401580511f7a1074082898b00162572015c00121423804015806104da427c000803f000a03dc0a1402b80020e84032876b13290096000826d001200ac700803f239a201c8c88875009a4284012805700c2010402c405780ae0096000802b1c0209b48e6880723220134850803f0f2201ec8518567004a0182026c00100120b6c8518691051a0a2c0308d612005011e00082328057013416d800300560024146828b00c21054031829900da271434880472152146c804406d8e7a002420a803d1c06381c6e5857b0d221dcc12687bd10ee2422031c00100060134146815902ae00dc022404d8002000c026806302ae056401b806b0089018e02680578792001600280b2809b1e4403d8057011a00961e8804d0049015e3c8807b00ce08a4000879100f6019c4f3404d8002013439883db0452262c12387b500ea264a026c003005a00ac4c8898b0f5e2652016c001137900ae000805100f10096004802500ce1a4c06a9084804b275c11487b113d1008e0008e010e72381200dc34906aa018a00cc019012e1ec43d28bd48033025c5d58797175100364e5913f01290006003800100060454006808f12ba006c000808f001a000c08a801912c60024969802312c208fc6e58279200d008e000808f001a000c08a80090032258c969802312ee034c30186070bfa032422884a30a520cfc9f5402385ba0b7c169896112d625941bc806f00a50066000800900060454006808f00324b4c00d851100b20e841ed83d107920f5c4bd896b12d2259c371871906c20e2c437887110b223ec19187450e8e08fc34987ab12c225dc303897880330004047800d00064572000d2d3000e014402680010012006401e8025047e447414c802d004600ac05d4019800e014402680010012006411f8dcb200a22ac4038ff711a2008c06480bb01aa17840159009053211e4a9b4019800e01440268001001200647018dcb1bea09cc01180c901761784015829905ca212406a889f1a22381a015c051010a028404d807e80330064084802b000e01440268001001209e44558807100646448b682e500ae) (ReplayFast.packedGroup 2 0x38005034e023c0008005000e000c0d3810b022a002402d895c8013000400281a7000e000c08a810b09110016003800b00120004002805104ca01c470440098002001400580510012099403880352be604a2004c0050002014400490a48017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38496 : (runProg 6 (evenMask 217) (s38496,get4 s38496 0) p38496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 49] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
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
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  intro h4 h8 h14 h36 h38 h44 h68 h70 h85 h98 h102 h103 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u4 Z1827 4) 36) 44)
  have u40 := (R u44 (R u36 (R u4 Z1836 4) 36) 44)
  have u52 := (R u44 (R u36 (R u4 Z1838 4) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R Z7538 u35 35),(R u1 Z3 1)⟩,⟨Z894,(R Z4904 u14 14),Z894,Z894⟩,⟨(R u91 Z1590 91),(R Z6082 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2684 116),(R (R Z7010 u40 40) u70 70),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3618,(R (R Z7770 u35 35) u40 40),(R (R Z349 u69 69) u103 103)⟩,⟨Z1115,Z5049,Z1115,Z1115⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),Z6295,(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,⟨(R Z2853 u103 103),Z7126,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u4 Z570 4),Z3882,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1250,Z5324,Z1250,Z1250⟩,⟨(R u101 Z2310 101),(R Z6500 u35 35),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7259 u35 35),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z753,(R (R Z4752 u8 8) u14 14),Z753,Z753⟩,⟨(R u91 Z1429 91),Z5595,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2442 44),(R Z6896 u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3247,Z7399,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,(R Z7634 u35 35),(R u65 Z26 65)⟩,⟨Z934,Z4928,Z934,Z934⟩,⟨Z1629,(R Z6134 u35 35),Z1629,Z1629⟩,⟨(R u101 Z2732 101),Z7039,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z415 1),Z3752,(R Z7805 u40 40),(R u1 Z415 1)⟩,⟨Z1157,(R Z5081 u14 14),Z1157,Z1157⟩,⟨(R u44 Z2130 44),Z6329,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u116 Z2892 116),Z7162,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z639 u14 14),Z4095,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1324,Z5366,Z1324,Z1324⟩,⟨Z2356,Z6531,Z2356,Z2356⟩,⟨(R u121 Z3137 121),Z7290,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z773,(R Z4773 u8 8),Z773,Z773⟩,⟨Z1500,Z5737,Z1500,Z1500⟩,⟨Z2481,(R Z6920 u70 70),Z2481,Z2481⟩,⟨Z3272,Z7433,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3512,(R Z7665 u40 40),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z1003 4),Z4951,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1654,Z6164,Z1654,Z1654⟩,⟨(R Z2778 u38 38),Z7066,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z485 u14 14),Z3813,Z7848,(R Z485 u14 14)⟩,⟨(R u85 Z1188 85),(R Z5127 u14 14),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2220 u108 108),(R Z6372 u40 40),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2931 121),Z7190,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z701,Z4305,Z701,Z701⟩,⟨(R u91 Z1378 91),Z5414,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R Z6607 u40 40),Z2389,Z2389⟩,⟨Z3178,Z7332,Z3178,Z3178⟩⟩,⟨⟨Z808,(R Z4802 u8 8),Z808,Z808⟩,⟨Z1529,Z5832,Z1529,Z1529⟩,⟨Z2559,(R Z6944 u70 70),Z2559,Z2559⟩,⟨Z3292,(R Z7465 u40 40),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3574,(R Z7703 u35 35),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1083 85),Z5008,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6228,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2814,Z7092,Z2814,Z2814⟩⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,⟨Z1219,(R Z5189 u14 14),Z1219,Z1219⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6462 u40 40),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 Z2952 57),Z7213,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z727,(R Z4735 u8 8),Z727,Z727⟩,⟨(R u27 Z1395 27),Z5478,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,Z6670,Z2415,Z2415⟩,⟨Z3203,(R Z7368 u35 35),Z3203,Z3203⟩⟩,⟨⟨Z825,(R Z4873 u8 8),Z825,Z825⟩,⟨Z1549,(R Z6040 u70 70),Z1549,Z1549⟩,⟨Z2594,(R Z6979 u70 70),Z2594,Z2594⟩,⟨Z3311,Z7507,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R Z7544 u40 40),(R u1 Z9 1)⟩,⟨Z904,(R Z4908 u14 14),Z904,Z904⟩,⟨(R u91 Z1597 91),(R Z6096 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R Z7015 u40 40) u70 70),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z388,Z3663,(R (R Z7775 u35 35) u40 40),Z388⟩,⟨(R u85 Z1126 85),Z5053,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2063 u100 100) u102 102),Z6303,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨(R Z2858 u103 103),(R Z7140 u35 35),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u44 (R u4 Z580 4) 44),Z3892,(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5340,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),(R Z6504 u40 40),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7264 u35 35),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z758,(R (R Z4756 u8 8) u14 14),Z758,Z758⟩,⟨(R Z1468 u21 21),Z5606,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2451,(R Z6902 u70 70),Z2451,Z2451⟩,⟨Z3259,Z7405,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3446,Z7640,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u27 Z945 27),Z4934,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,(R Z6139 u40 40),Z1641,Z1641⟩,⟨(R u101 Z2740 101),Z7047,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3763,(R Z7810 u40 40),(R u65 Z443 65)⟩,⟨(R Z1170 u21 21),(R Z5087 u14 14),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u98 Z2160 98),Z6340,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u116 Z2896 116),Z7170,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z644,(R Z4147 u14 14),Z644,Z644⟩,⟨Z1345,Z5382,Z1345,Z1345⟩,⟨Z2368,(R (R Z6571 u35 35) u40 40),Z2368,Z2368⟩,⟨(R u121 Z3144 121),Z7296,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z783,(R Z4780 u8 8),Z783,Z783⟩,⟨Z1505,Z5748,Z1505,Z1505⟩,⟨Z2485,(R Z6927 u70 70),Z2485,Z2485⟩,⟨Z3276,Z7439,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,Z7676,(R u65 Z126 65)⟩,⟨(R u116 Z1019 116),Z4962,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1658,Z6174,Z1658,Z1658⟩,⟨Z2790,(R Z7074 u40 40),Z2790,Z2790⟩⟩,⟨⟨Z492,Z3818,Z492,Z492⟩,⟨Z1194,(R Z5146 u14 14),Z1194,Z1194⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6380,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z2937 121),Z7196,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z709,Z4359,Z709,Z709⟩,⟨(R u91 Z1382 91),Z5424,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2394,(R Z6611 u40 40),Z2394,Z2394⟩,⟨Z3187,Z7338,Z3187,Z3187⟩⟩,⟨⟨Z813,(R Z4812 u8 8),Z813,Z813⟩,⟨Z1534,Z5849,Z1534,Z1534⟩,⟨(R u116 Z2568 116),(R (R Z6950 u35 35) u70 70),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3299,Z7476,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z318,Z3579,(R Z7709 u40 40),Z318⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5022,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z6238,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2826,(R Z7109 u35 35),Z2826,Z2826⟩⟩,⟨⟨(R u91 Z544 91),Z3858,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1227 u8 8),Z5201,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6474,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2973 121),Z7232,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z732,(R Z4739 u8 8),Z732,Z732⟩,⟨(R u27 Z1399 27),Z5492,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2424,Z6704,Z2424,Z2424⟩,⟨Z3207,(R Z7374 u40 40),Z3207,Z3207⟩⟩,⟨⟨Z829,(R Z4885 u8 8),Z829,Z829⟩,⟨(R u27 Z1554 27),(R Z6048 u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2623 116),(R (R Z6984 u40 40) u70 70),(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3315,(R Z7513 u35 35),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,Z7555,(R u1 Z15 1)⟩,⟨Z909,(R Z4914 u14 14),Z909,Z909⟩,⟨Z1616,Z6102,Z1616,Z1616⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z7026 u70 70),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u70 70),Z3727,(R Z7786 u35 35),(R (R Z401 u68 68) u70 70)⟩,⟨Z1134,(R Z5065 u14 14),Z1134,Z1134⟩,⟨(R u121 Z2102 121),(R Z6317 u40 40),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2868,(R Z7146 u40 40),Z2868,Z2868⟩⟩,⟨⟨Z603,(R Z3987 u8 8),Z603,Z603⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5350,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,Z6514,Z2329,Z2329⟩,⟨(R u116 Z3093 116),(R Z7270 u40 40),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z763,(R (R Z4764 u8 8) u14 14),Z763,Z763⟩,⟨(R u85 Z1475 85),Z5637,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2464,(R (R Z6909 u40 40) u70 70),Z2464,Z2464⟩,⟨Z3264,Z7410,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3471,(R Z7654 u35 35),(R u1 Z41 1)⟩,⟨(R u91 Z973 91),Z4940,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1646,Z6147,Z1646,Z1646⟩,⟨Z2753,Z7052,Z2753,Z2753⟩⟩,⟨⟨Z459,Z3776,(R Z7817 u40 40),Z459⟩,⟨(R u85 Z1177 85),(R Z5091 u14 14),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2166 u108 108),Z6348,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2901,Z7174,Z2901,Z2901⟩⟩,⟨⟨Z660,(R Z4187 u14 14),Z660,Z660⟩,⟨Z1354,Z5389,Z1354,Z1354⟩,⟨(R Z2377 u102 102),(R Z6590 u35 35),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3158,Z7302,Z3158,Z3158⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4784 u8 8),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1513,Z5752,Z1513,Z1513⟩,⟨(R u57 Z2497 57),(R Z6932 u70 70),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3280,(R (R Z7453 u35 35) u40 40),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3550,Z7681,(R u4 Z149 4)⟩,⟨(R u116 Z1030 116),Z4975,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6186,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2802 u102 102),Z7080,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z501,Z3824,Z501,Z501⟩,⟨Z1203,(R Z5168 u14 14),Z1203,Z1203⟩,⟨(R u44 Z2229 44),Z6390,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2942 121),Z7201,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z718 u70 70),Z4539,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u91 Z1387 91),Z5443,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2402,(R Z6619 u40 40),Z2402,Z2402⟩,⟨Z3195,(R Z7344 u35 35),Z3195,Z3195⟩⟩,⟨⟨Z817,(R Z4845 u8 8),Z817,Z817⟩,⟨Z1540,Z5869,Z1540,Z1540⟩,⟨(R u116 Z2578 116),(R Z6956 u70 70),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3303,Z7481,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3596,Z7720,(R Z323 u8 8)⟩,⟨Z1107,Z5032,Z1107,Z1107⟩,⟨(R u37 Z1885 37),(R Z6263 u40 40),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2830,Z7115,Z2830,Z2830⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1235,Z5221,Z1235,Z1235⟩,⟨Z2276,Z6484,Z2276,Z2276⟩,⟨(R u121 Z2977 121),Z7237,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z738,(R Z4744 u8 8),Z738,Z738⟩,⟨(R u91 Z1421 91),Z5507,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2432 u103 103),(R Z6885 u70 70),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3211,Z7386,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z859 65),(R Z4890 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),(R (R Z6066 u35 35) u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R Z6990 u70 70),Z2639,Z2639⟩,⟨Z3339,Z7519,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,Z7560,(R u65 Z19 65)⟩,⟨Z930,(R Z4919 u14 14),Z930,Z930⟩,⟨Z1623,Z6111,Z1623,Z1623⟩,⟨(R u37 Z2706 37),(R Z7034 u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z405 u68 68) u70 70),Z3746,(R Z7794 u35 35),(R (R Z405 u68 68) u70 70)⟩,⟨Z1148,(R Z5073 u14 14),Z1148,Z1148⟩,⟨(R u44 Z2118 44),Z6325,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2888,(R Z7151 u40 40),Z2888,Z2888⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4035 u8 8),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1307,Z5360,Z1307,Z1307⟩,⟨(R (R Z2351 u14 14) u38 38),Z6524,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u57 Z3112 57),Z7282,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,(R Z4769 u8 8),Z768,Z768⟩,⟨Z1483,Z5731,Z1483,Z1483⟩,⟨Z2471,(R Z6915 u70 70),Z2471,Z2471⟩,⟨Z3268,Z7428,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3491,(R Z7659 u35 35),(R u98 (R u65 Z71 65) 98)⟩,⟨Z989,Z4945,Z989,Z989⟩,⟨Z1650,Z6151,Z1650,Z1650⟩,⟨Z2771,(R Z7059 u35 35),Z2771,Z2771⟩⟩,⟨⟨(R Z481 u14 14),Z3789,Z7840,(R Z481 u14 14)⟩,⟨Z1183,(R Z5111 u14 14),Z1183,Z1183⟩,⟨Z2211,(R Z6368 u35 35),Z2211,Z2211⟩,⟨Z2905,Z7183,Z2905,Z2905⟩⟩,⟨⟨(R Z669 u69 69),Z4271,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1358,Z5400,Z1358,Z1358⟩,⟨Z2382,(R Z6598 u35 35),Z2382,Z2382⟩,⟨Z3172,Z7308,Z3172,Z3172⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4796 u8 8),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R Z1524 u14 14),Z5799,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R u121 Z2525 121),(R (R Z6938 u40 40) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3284,(R Z7459 u35 35),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3566,(R (R Z7697 u35 35) u40 40),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1070 85),Z4991,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6204 u40 40),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2806,(R Z7086 u35 35),Z2806,Z2806⟩⟩,⟨⟨Z508,Z3830,Z508,Z508⟩,⟨Z1210,(R Z5176 u14 14),Z1210,Z1210⟩,⟨(R u44 Z2233 44),Z6450,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2946,(R Z7207 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R Z723 u70 70),Z4719,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u91 Z1391 91),Z5462,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2407,(R Z6626 u40 40),Z2407,Z2407⟩,⟨Z3199,(R (R Z7362 u35 35) u40 40),Z3199,Z3199⟩⟩,⟨⟨Z821,(R Z4856 u8 8),Z821,Z821⟩,⟨Z1545,(R Z6030 u70 70),Z1545,Z1545⟩,⟨(R u116 (R u98 Z2583 98) 116),(R (R Z6973 u35 35) u70 70),(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,⟨Z3307,Z7501,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z332,Z3613,Z7725,Z332⟩,⟨Z1111,Z5038,Z1111,Z1111⟩,⟨(R u37 Z1972 37),Z6282,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2836,(R Z7120 u40 40),Z2836,Z2836⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨Z1241,Z5315,Z1241,Z1241⟩,⟨(R u37 Z2285 37),Z6492,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),Z7245,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z747,(R Z4748 u8 8),Z747,Z747⟩,⟨(R u91 Z1425 91),Z5570,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2436 44),(R Z6890 u70 70),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3239,Z7391,Z3239,Z3239⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4900 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),(R (R Z6071 u40 40) u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2677 116),(R (R Z7004 u35 35) u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3353,(R Z7533 u35 35),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R Z7540 u40 40),(R u1 Z5 1)⟩,⟨Z896,(R Z4905 u14 14),Z896,Z896⟩,⟨(R u91 Z1591 91),(R Z6090 u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2686 116),(R (R Z7011 u40 40) u70 70),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3619,(R (R Z7771 u35 35) u40 40),(R (R Z350 u69 69) u103 103)⟩,⟨(R u85 Z1122 85),Z5050,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2059 u100 100) u102 102) u103 103),Z6296,(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R (R Z2059 u100 100) u102 102) u103 103)⟩,⟨(R Z2855 u103 103),Z7127,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u44 (R u4 Z574 4) 44),Z3883,(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,⟨Z1251,Z5325,Z1251,Z1251⟩,⟨(R u101 Z2311 101),(R Z6501 u40 40),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7260 u35 35),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z754,(R (R Z4753 u8 8) u14 14),Z754,Z754⟩,⟨(R u91 Z1430 91),Z5596,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2445,(R Z6898 u70 70),Z2445,Z2445⟩,⟨Z3251,Z7400,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,(R Z7635 u40 40),(R u65 Z31 65)⟩,⟨Z935,Z4929,Z935,Z935⟩,⟨Z1630,(R Z6136 u35 35),Z1630,Z1630⟩,⟨(R u101 Z2734 101),Z7041,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z434 65),Z3754,(R Z7806 u40 40),(R u65 Z434 65)⟩,⟨Z1158,(R Z5084 u14 14),Z1158,Z1158⟩,⟨(R u98 Z2148 98),Z6330,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2893,Z7164,Z2893,Z2893⟩⟩,⟨⟨(R Z640 u14 14),Z4107,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1329,Z5370,Z1329,Z1329⟩,⟨Z2358,Z6532,Z2358,Z2358⟩,⟨(R u121 Z3138 121),Z7292,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z774,(R Z4775 u8 8),Z774,Z774⟩,⟨Z1501,Z5741,Z1501,Z1501⟩,⟨(R Z2482 u108 108),(R (R Z6923 u35 35) u70 70),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3273,(R Z7435 u35 35),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R Z7666 u40 40),(R u1 Z99 1)⟩,⟨(R u4 Z1006 4),Z4957,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1655,Z6165,Z1655,Z1655⟩,⟨(R Z2779 u38 38),Z7067,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z488,Z3814,Z7852,Z488⟩,⟨(R u85 Z1189 85),(R Z5141 u14 14),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2221 u108 108),Z6377,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2932 121),Z7191,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z703,Z4319,Z703,Z703⟩,⟨(R u91 Z1379 91),Z5415,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2390,(R Z6608 u40 40),Z2390,Z2390⟩,⟨Z3180,(R Z7334 u35 35),Z3180,Z3180⟩⟩,⟨⟨Z810,(R Z4806 u8 8),Z810,Z810⟩,⟨Z1530,Z5845,Z1530,Z1530⟩,⟨(R (R Z2562 u34 34) u52 52),(R Z6945 u70 70),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3294,(R Z7466 u40 40),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3575,(R Z7704 u35 35),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5010,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6230,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2815,Z7093,Z2815,Z2815⟩⟩,⟨⟨(R u27 Z518 27),Z3839,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1222 u8 8),(R Z5190 u14 14),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6464 u40 40),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 Z2953 57),Z7227,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z728,(R Z4736 u8 8),Z728,Z728⟩,⟨(R u27 Z1396 27),Z5484,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,Z6678,Z2418,Z2418⟩,⟨Z3204,(R Z7369 u35 35),Z3204,Z3204⟩⟩,⟨⟨Z826,(R Z4876 u8 8),Z826,Z826⟩,⟨Z1550,(R Z6042 u70 70),Z1550,Z1550⟩,⟨(R Z2616 u52 52),(R Z6980 u70 70),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3312,Z7509,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R Z7545 u40 40),(R u1 Z10 1)⟩,⟨Z905,(R Z4910 u14 14),Z905,Z905⟩,⟨(R u91 Z1598 91),(R Z6098 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2695 116),(R Z7022 u70 70),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z389,Z3666,(R Z7782 u35 35),Z389⟩,⟨(R u85 Z1128 85),Z5054,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2093 121),Z6306,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2859,(R Z7142 u35 35),Z2859,Z2859⟩⟩,⟨⟨(R u44 (R u4 Z583 4) 44),(R Z3975 u8 8),(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5341,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),Z6510,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,(R Z7266 u40 40),Z3052,Z3052⟩⟩,⟨⟨Z759,(R (R Z4757 u8 8) u14 14),Z759,Z759⟩,⟨(R Z1469 u21 21),Z5634,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2454 44),(R Z6903 u70 70),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3260,Z7406,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3465,Z7641,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z954 27),Z4935,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1642,(R Z6140 u40 40),Z1642,Z1642⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7048,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,(R Z7811 u40 40),(R u65 Z447 65)⟩,⟨Z1173,(R Z5088 u14 14),Z1173,Z1173⟩,⟨(R u98 Z2161 98),Z6342,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u116 Z2897 116),Z7171,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z647,(R Z4167 u14 14),Z647,Z647⟩,⟨Z1347,Z5383,Z1347,Z1347⟩,⟨Z2371,(R (R Z6572 u35 35) u40 40),Z2371,Z2371⟩,⟨(R u121 Z3149 121),(R Z7298 u35 35),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z784,(R Z4781 u8 8),Z784,Z784⟩,⟨Z1507,Z5749,Z1507,Z1507⟩,⟨(R Z2486 u108 108),(R Z6929 u70 70),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3277,Z7441,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,Z7677,(R u65 Z127 65)⟩,⟨(R u116 Z1022 116),Z4963,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6177,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2794,Z7076,Z2794,Z2794⟩⟩,⟨⟨Z495,Z3820,Z495,Z495⟩,⟨Z1199,(R Z5147 u14 14),Z1199,Z1199⟩,⟨(R u44 Z2226 44),Z6381,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2939 121),Z7197,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z710,Z4463,Z710,Z710⟩,⟨(R u91 Z1383 91),Z5431,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2395,(R Z6612 u40 40),Z2395,Z2395⟩,⟨Z3188,Z7340,Z3188,Z3188⟩⟩,⟨⟨Z814,(R Z4826 u8 8),Z814,Z814⟩,⟨Z1535,Z5850,Z1535,Z1535⟩,⟨(R u116 (R u98 Z2570 98) 116),(R (R Z6951 u40 40) u70 70),(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,⟨Z3300,Z7477,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z320,Z3589,(R Z7710 u40 40),Z320⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5025,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1880 37),Z6246,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2827,(R Z7110 u40 40),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z546 91),Z3859,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1230,Z5206,Z1230,Z1230⟩,⟨(R u44 Z2242 44),Z6475,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2974 121),Z7233,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z733,(R Z4740 u8 8),Z733,Z733⟩,⟨(R u27 Z1400 27),Z5493,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,Z6706,Z2427,Z2427⟩,⟨Z3208,(R Z7375 u40 40),Z3208,Z3208⟩⟩,⟨⟨Z830,(R Z4886 u8 8),Z830,Z830⟩,⟨(R u27 Z1558 27),(R Z6054 u70 70),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2626 116),(R Z6986 u70 70),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3316,(R Z7514 u40 40),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,Z7556,(R u1 Z16 1)⟩,⟨Z910,(R Z4916 u14 14),Z910,Z910⟩,⟨Z1620,Z6103,Z1620,Z1620⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z7028 u70 70),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R (R Z402 u68 68) u70 70),Z3742,(R Z7788 u35 35),(R (R Z402 u68 68) u70 70)⟩,⟨Z1136,(R Z5066 u14 14),Z1136,Z1136⟩,⟨(R u121 Z2106 121),(R Z6318 u40 40),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2874,(R Z7147 u40 40),Z2874,Z2874⟩⟩,⟨⟨(R Z612 u68 68),(R Z3991 u8 8),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5351,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2332,Z6515,Z2332,Z2332⟩,⟨(R u116 Z3096 116),(R Z7271 u40 40),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z764,(R (R Z4765 u8 8) u14 14),Z764,Z764⟩,⟨Z1476,Z5656,Z1476,Z1476⟩,⟨Z2465,(R Z6911 u70 70),Z2465,Z2465⟩,⟨Z3265,Z7423,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3472,(R Z7655 u35 35),(R u1 Z43 1)⟩,⟨(R u91 Z979 91),Z4941,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1647,Z6148,Z1647,Z1647⟩,⟨Z2758,Z7053,Z2758,Z2758⟩⟩,⟨⟨Z469,Z3778,Z7834,Z469⟩,⟨(R u85 Z1178 85),(R Z5096 u14 14),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2170,Z6354,Z2170,Z2170⟩,⟨(R u116 Z2902 116),Z7176,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R Z665 u69 69),Z4239,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1355,Z5390,Z1355,Z1355⟩,⟨(R Z2379 u102 102),(R Z6592 u35 35),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3166,Z7304,Z3166,Z3166⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4787 u8 8),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1515,Z5789,Z1515,Z1515⟩,⟨Z2511,(R Z6934 u70 70),Z2511,Z2511⟩,⟨Z3281,(R Z7455 u35 35),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z151 4) 36),Z3551,Z7685,(R u36 (R u4 Z151 4) 36)⟩,⟨(R u116 Z1033 116),Z4979,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z6201 u40 40),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2803 u102 102),Z7081,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z503,Z3825,Z503,Z503⟩,⟨Z1205,(R Z5171 u14 14),Z1205,Z1205⟩,⟨(R u44 Z2230 44),Z6392,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2943 121),Z7203,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z719 u70 70),Z4547,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1388 91),Z5452,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2403,(R Z6620 u40 40),Z2403,Z2403⟩,⟨Z3196,(R Z7345 u40 40),Z3196,Z3196⟩⟩,⟨⟨Z818,(R Z4852 u8 8),Z818,Z818⟩,⟨Z1541,Z5870,Z1541,Z1541⟩,⟨(R u116 (R u98 Z2579 98) 116),(R Z6957 u70 70),(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,⟨Z3304,Z7482,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3602,Z7721,(R Z324 u8 8)⟩,⟨Z1108,Z5033,Z1108,Z1108⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6264 u40 40),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2831,Z7116,Z2831,Z2831⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1237,Z5266,Z1237,Z1237⟩,⟨(R u37 Z2278 37),Z6486,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2978 121),(R Z7239 u35 35),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z739,(R Z4745 u8 8),Z739,Z739⟩,⟨(R u91 Z1422 91),Z5508,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2433 u103 103),(R Z6886 u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3219,Z7387,Z3219,Z3219⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4896 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1566 27),(R (R Z6068 u35 35) u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2646,(R Z6991 u70 70),Z2646,Z2646⟩,⟨Z3341,Z7520,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7564,(R u65 Z21 65)⟩,⟨Z931,(R Z4920 u14 14),Z931,Z931⟩,⟨Z1625,Z6114,Z1625,Z1625⟩,⟨(R u37 Z2708 37),(R Z7035 u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z406,Z3747,(R Z7795 u35 35),Z406⟩,⟨Z1154,(R Z5075 u14 14),Z1154,Z1154⟩,⟨(R u44 Z2121 44),Z6326,(R u44 Z2121 44),(R u44 Z2121 44)⟩,⟨Z2889,Z7158,Z2889,Z2889⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4051 u14 14),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1318,Z5361,Z1318,Z1318⟩,⟨(R (R Z2353 u14 14) u38 38),Z6526,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u57 Z3118 57),Z7284,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,(R Z4770 u8 8),Z770,Z770⟩,⟨(R u85 Z1487 85),Z5734,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2475,(R Z6916 u70 70),Z2475,Z2475⟩,⟨Z3269,Z7429,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z88,Z3495,(R Z7661 u40 40),Z88⟩,⟨(R u4 Z992 4),Z4948,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1651,Z6158,Z1651,Z1651⟩,⟨(R Z2774 u38 38),(R Z7060 u40 40),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z482 u14 14),Z3792,Z7842,(R Z482 u14 14)⟩,⟨Z1184,(R Z5115 u14 14),Z1184,Z1184⟩,⟨Z2214,(R Z6369 u40 40),Z2214,Z2214⟩,⟨Z2909,Z7185,Z2909,Z2909⟩⟩,⟨⟨(R Z670 u69 69),Z4279,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1364 27),Z5401,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2383,(R Z6600 u35 35),Z2383,Z2383⟩,⟨Z3173,(R Z7311 u35 35),Z3173,Z3173⟩⟩,⟨⟨Z805,(R Z4798 u8 8),Z805,Z805⟩,⟨(R Z1525 u14 14),Z5811,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R Z2537 u97 97),(R Z6940 u70 70),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3285,(R Z7460 u35 35),Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3568,(R Z7699 u35 35),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1072 85),Z4997,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1811,Z6214,Z1811,Z1811⟩,⟨Z2808,(R Z7087 u40 40),Z2808,Z2808⟩⟩,⟨⟨Z509,Z3832,Z509,Z509⟩,⟨Z1212,(R Z5177 u14 14),Z1212,Z1212⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6452,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u57 Z2947 57),Z7209,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,Z4731,Z724,Z724⟩,⟨(R u91 Z1392 91),Z5463,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2409,Z6654,Z2409,Z2409⟩,⟨Z3200,(R Z7364 u35 35),Z3200,Z3200⟩⟩,⟨⟨Z822,(R Z4857 u8 8),Z822,Z822⟩,⟨Z1546,(R Z6032 u70 70),Z1546,Z1546⟩,⟨(R u98 Z2584 98),(R (R Z6974 u40 40) u70 70),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3308,(R Z7503 u35 35),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z334,Z3614,Z7726,Z334⟩,⟨Z1112,Z5039,Z1112,Z1112⟩,⟨(R u37 Z1973 37),Z6290,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2837,Z7122,Z2837,Z2837⟩⟩,⟨⟨Z565,Z3879,Z565,Z565⟩,⟨Z1243,Z5316,Z1243,Z1243⟩,⟨(R u37 Z2291 37),(R Z6497 u35 35),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2982 121),Z7246,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z750,(R Z4749 u8 8),Z750,Z750⟩,⟨(R u91 Z1426 91),Z5587,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,(R (R Z6892 u35 35) u70 70),Z2438,Z2438⟩,⟨Z3240,Z7395,Z3240,Z3240⟩⟩,⟨⟨Z883,(R Z4901 u8 8),Z883,Z883⟩,⟨(R u91 Z1584 91),(R (R Z6072 u40 40) u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2678 116),(R (R Z7006 u35 35) u70 70),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3355,(R Z7534 u35 35),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3376,(R Z7541 u40 40),(R u1 Z6 1)⟩,⟨Z898,(R Z4906 u14 14),Z898,Z898⟩,⟨(R u91 Z1592 91),(R Z6092 u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2688 116),(R (R Z7013 u40 40) u70 70),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3620,(R (R Z7773 u35 35) u40 40),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1123 85),Z5051,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R (R Z2060 u100 100) u102 102) u103 103),Z6301,(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R (R Z2060 u100 100) u102 102) u103 103)⟩,⟨(R Z2856 u103 103),(R (R Z7137 u35 35) u40 40),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u4 Z576 4),Z3886,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1252,Z5326,Z1252,Z1252⟩,⟨(R u101 Z2313 101),(R Z6502 u40 40),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7262 u35 35),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z755,(R (R Z4754 u8 8) u14 14),Z755,Z755⟩,⟨Z1446,Z5601,Z1446,Z1446⟩,⟨(R u44 Z2447 44),(R Z6899 u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3257,(R Z7402 u35 35),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3443,Z7637,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z938 27),Z4930,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1631,(R Z6137 u40 40),Z1631,Z1631⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7044 u35 35),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R Z7807 u40 40),(R u65 Z437 65)⟩,⟨Z1167,(R Z5085 u14 14),Z1167,Z1167⟩,⟨Z2150,Z6331,Z2150,Z2150⟩,⟨Z2894,Z7165,Z2894,Z2894⟩⟩,⟨⟨(R Z642 u14 14),(R Z4123 u14 14),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1330,Z5371,Z1330,Z1330⟩,⟨Z2362,(R (R Z6569 u35 35) u40 40),Z2362,Z2362⟩,⟨(R u121 Z3142 121),Z7293,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z775,(R Z4776 u8 8),Z775,Z775⟩,⟨Z1502,Z5745,Z1502,Z1502⟩,⟨(R Z2483 u108 108),(R (R Z6924 u40 40) u70 70),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3274,(R Z7436 u40 40),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3539,Z7673,(R u1 Z100 1)⟩,⟨(R Z1011 u52 52),Z4959,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1656,Z6166,Z1656,Z1656⟩,⟨Z2781,Z7068,Z2781,Z2781⟩⟩,⟨⟨Z489,Z3816,Z489,Z489⟩,⟨(R u85 Z1190 85),(R Z5144 u14 14),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2222,Z6378,Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R Z7193 u35 35),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z704,Z4327,Z704,Z704⟩,⟨(R u91 Z1380 91),Z5416,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2391,(R Z6609 u40 40),Z2391,Z2391⟩,⟨Z3181,(R Z7335 u40 40),Z3181,Z3181⟩⟩,⟨⟨Z811,(R Z4809 u8 8),Z811,Z811⟩,⟨Z1531,Z5847,Z1531,Z1531⟩,⟨(R Z2563 u52 52),(R Z6947 u70 70),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3295,(R Z7467 u40 40),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z3577,(R Z7706 u40 40),(R (R Z272 u14 14) u38 38)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5011,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6234,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2823,Z7094,Z2823,Z2823⟩⟩,⟨⟨(R u27 Z524 27),Z3841,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1224 u8 8),(R Z5191 u14 14),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2239 44),Z6470,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2954 57),(R Z7229 u35 35),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z729,(R Z4737 u8 8),Z729,Z729⟩,⟨(R u27 Z1397 27),Z5490,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2420,Z6682,Z2420,Z2420⟩,⟨Z3205,(R Z7371 u40 40),Z3205,Z3205⟩⟩,⟨⟨Z827,(R Z4882 u8 8),Z827,Z827⟩,⟨Z1551,(R Z6044 u70 70),Z1551,Z1551⟩,⟨(R (R Z2618 u35 35) u52 52),(R Z6981 u70 70),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3313,Z7510,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3384,Z7552,(R u1 Z11 1)⟩,⟨Z906,(R Z4912 u14 14),Z906,Z906⟩,⟨Z1606,(R Z6100 u70 70),Z1606,Z1606⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7024 u70 70),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z399,Z3668,(R Z7784 u35 35),Z399⟩,⟨(R u85 Z1130 85),Z5056,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2096 121),(R Z6314 u35 35),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2861,(R Z7143 u35 35),Z2861,Z2861⟩⟩,⟨⟨(R u44 (R u4 Z585 4) 44),(R (R Z3979 u8 8) u14 14),(R u44 (R u4 Z585 4) 44),(R u44 (R u4 Z585 4) 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5345,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),Z6512,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3074 u52 52),(R Z7267 u40 40),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z760,(R (R Z4760 u8 8) u14 14),Z760,Z760⟩,⟨(R Z1472 u21 21),Z5635,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R Z2459 u40 40),(R Z6905 u70 70),(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3262,Z7408,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3469,Z7642,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z967 91),Z4937,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,Z6145,Z1643,Z1643⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7050,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3774,(R Z7815 u40 40),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),(R Z5089 u14 14),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2162,Z6344,Z2162,Z2162⟩,⟨(R u116 Z2898 116),Z7172,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z654,(R Z4171 u14 14),Z654,Z654⟩,⟨Z1350,Z5385,Z1350,Z1350⟩,⟨Z2374,(R Z6578 u35 35),Z2374,Z2374⟩,⟨(R u121 Z3150 121),(R Z7299 u40 40),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z787,(R Z4782 u8 8),Z787,Z787⟩,⟨Z1509,Z5750,Z1509,Z1509⟩,⟨(R Z2487 u108 108),(R Z6930 u70 70),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3278,Z7442,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,Z7679,(R u65 Z129 65)⟩,⟨Z1026,Z4964,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6178,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2797,Z7077,Z2797,Z2797⟩⟩,⟨⟨Z498,Z3822,Z498,Z498⟩,⟨Z1201,(R Z5158 u14 14),Z1201,Z1201⟩,⟨(R u44 Z2227 44),Z6382,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2940 121),Z7199,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z713,Z4471,Z713,Z713⟩,⟨(R u91 Z1384 91),Z5432,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2398,(R Z6617 u40 40),Z2398,Z2398⟩,⟨Z3193,Z7341,Z3193,Z3193⟩⟩,⟨⟨Z815,(R Z4827 u8 8),Z815,Z815⟩,⟨Z1536,Z5851,Z1536,Z1536⟩,⟨(R u98 Z2573 98),(R Z6953 u70 70),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3301,Z7478,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3591,(R Z7711 u40 40),(R Z321 u8 8)⟩,⟨Z1095,Z5026,Z1095,Z1095⟩,⟨(R u37 Z1881 37),(R Z6258 u35 35),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2828,Z7112,Z2828,Z2828⟩⟩,⟨⟨(R u91 Z548 91),Z3860,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1233,Z5209,Z1233,Z1233⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6476,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 Z2975 121),Z7235,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z734,(R Z4742 u8 8),Z734,Z734⟩,⟨(R u27 Z1401 27),Z5504,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2429 u103 103),Z6710,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3209,(R Z7376 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z833 1),(R Z4887 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1559 27),(R Z6056 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2627 116),(R Z6987 u70 70),(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3317,Z7516,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,Z7558,(R u1 Z17 1)⟩,⟨Z920,(R Z4917 u14 14),Z920,Z920⟩,⟨Z1621,Z6106,Z1621,Z1621⟩,⟨Z2700,(R Z7029 u70 70),Z2700,Z2700⟩⟩,⟨⟨(R Z403 u70 70),Z3743,(R Z7789 u35 35),(R Z403 u70 70)⟩,⟨Z1139,(R Z5069 u14 14),Z1139,Z1139⟩,⟨(R Z2112 u97 97),(R Z6319 u40 40),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R (R Z2884 u40 40) u52 52),(R Z7149 u40 40),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4007 u8 8),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5352,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,Z6516,Z2341,Z2341⟩,⟨(R Z3101 u108 108),Z7278,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z765,(R (R Z4766 u8 8) u14 14),Z765,Z765⟩,⟨(R u85 Z1481 85),Z5661,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2469,(R Z6912 u70 70),Z2469,Z2469⟩,⟨Z3266,(R Z7425 u35 35),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3475,(R Z7657 u35 35),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z4943,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1648,Z6149,Z1648,Z1648⟩,⟨Z2764,Z7054,Z2764,Z2764⟩⟩,⟨⟨Z475,Z3780,Z7835,Z475⟩,⟨Z1180,(R Z5098 u14 14),Z1180,Z1180⟩,⟨Z2207,Z6356,Z2207,Z2207⟩,⟨(R u116 Z2903 116),(R Z7179 u35 35),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R Z666 u69 69),Z4261,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1356,Z5394,Z1356,Z1356⟩,⟨(R Z2380 u102 102),(R Z6594 u35 35),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3168,Z7305,Z3168,Z3168⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4791 u8 8),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1518,Z5793,Z1518,Z1518⟩,⟨(R u121 Z2516 121),(R Z6935 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3282,(R Z7456 u35 35),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3563,Z7686,(R u36 (R u4 Z161 4) 36)⟩,⟨(R Z1036 u68 68),Z4980,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z6202 u40 40),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2804 u102 102),Z7083,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z506,Z3826,Z506,Z506⟩,⟨Z1206,(R Z5174 u14 14),Z1206,Z1206⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6394,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2944 121),Z7204,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z721 u70 70),Z4671,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u91 Z1389 91),Z5457,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,(R Z6622 u40 40),Z2404,Z2404⟩,⟨Z3197,Z7348,Z3197,Z3197⟩⟩,⟨⟨Z819,(R Z4854 u8 8),Z819,Z819⟩,⟨Z1542,Z5871,Z1542,Z1542⟩,⟨(R u116 Z2580 116),(R Z6958 u70 70),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3305,Z7486,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z326,Z3603,Z7722,Z326⟩,⟨Z1109,Z5034,Z1109,Z1109⟩,⟨(R u101 Z1901 101),Z6270,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2832,Z7117,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,Z5297,Z1238,Z1238⟩,⟨(R u37 Z2281 37),Z6488,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2979 121),(R Z7240 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z742,(R Z4746 u8 8),Z742,Z742⟩,⟨(R u91 Z1423 91),Z5535,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2434 u103 103),(R Z6887 u70 70),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3233,Z7389,Z3233,Z3233⟩⟩,⟨⟨(R u65 Z866 65),(R Z4898 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1570 27),(R (R Z6069 u40 40) u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2674 116),(R (R (R Z7001 u35 35) u40 40) u70 70),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3351,Z7521,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z7565,(R u65 Z22 65)⟩,⟨Z932,Z4921,Z932,Z932⟩,⟨Z1626,Z6122,Z1626,Z1626⟩,⟨(R u37 Z2712 37),(R Z7036 u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u1 Z408 1),Z3749,(R Z7796 u35 35),(R u1 Z408 1)⟩,⟨Z1155,(R Z5076 u14 14),Z1155,Z1155⟩,⟨Z2124,Z6327,Z2124,Z2124⟩,⟨(R u116 Z2890 116),Z7160,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4063,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1319,Z5362,Z1319,Z1319⟩,⟨(R (R Z2354 u14 14) u38 38),Z6529,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3132 121),Z7285,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z771,(R Z4771 u8 8),Z771,Z771⟩,⟨(R u85 Z1493 85),Z5735,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2476,(R Z6917 u70 70),Z2476,Z2476⟩,⟨Z3270,Z7431,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3508,(R Z7662 u40 40),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z995 4),Z4949,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1652,Z6160,Z1652,Z1652⟩,⟨(R Z2776 u38 38),Z7062,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z483,Z3810,Z7846,Z483⟩,⟨(R u85 Z1186 85),(R Z5116 u14 14),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2217 u108 108),(R Z6370 u40 40),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2929 57),Z7186,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z698,Z4301,Z698,Z698⟩,⟨(R u27 Z1371 27),Z5402,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2385,(R Z6605 u40 40),Z2385,Z2385⟩,⟨Z3174,(R Z7312 u40 40),Z3174,Z3174⟩⟩,⟨⟨Z806,(R Z4800 u8 8),Z806,Z806⟩,⟨(R Z1526 u14 14),Z5819,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2541,(R Z6941 u70 70),Z2541,Z2541⟩,⟨Z3288,(R Z7462 u40 40),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3570,(R Z7700 u35 35),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1077 85),Z4998,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6222,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2810,Z7089,Z2810,Z2810⟩⟩,⟨⟨Z510,Z3833,Z510,Z510⟩,⟨Z1214,(R Z5186 u14 14),Z1214,Z1214⟩,⟨(R u44 Z2235 44),(R Z6458 u35 35),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2950 57),Z7210,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z725,(R (R Z4733 u8 8) u14 14),Z725,Z725⟩,⟨(R u91 Z1393 91),Z5474,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2411,Z6662,Z2411,Z2411⟩,⟨Z3201,(R Z7365 u35 35),Z3201,Z3201⟩⟩,⟨⟨Z823,(R Z4858 u8 8),Z823,Z823⟩,⟨Z1547,(R Z6034 u70 70),Z1547,Z1547⟩,⟨(R u98 Z2586 98),(R Z6976 u70 70),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3309,(R Z7504 u40 40),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3615,Z7731,(R Z347 u69 69)⟩,⟨Z1113,Z5040,Z1113,Z1113⟩,⟨(R u37 Z1974 37),Z6293,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2841,Z7123,Z2841,Z2841⟩⟩,⟨⟨(R u4 Z567 4),Z3880,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1248,Z5320,Z1248,Z1248⟩,⟨(R u101 Z2304 101),(R Z6498 u35 35),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7247,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z751,(R Z4750 u8 8),Z751,Z751⟩,⟨(R u91 Z1427 91),Z5591,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2439,(R (R Z6893 u40 40) u70 70),Z2439,Z2439⟩,⟨Z3245,Z7396,Z3245,Z3245⟩⟩,⟨⟨Z885,(R Z4902 u8 8),Z885,Z885⟩,⟨(R u91 Z1585 91),(R Z6078 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2680 116),(R (R Z7007 u35 35) u70 70),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3357,(R Z7536 u35 35),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R Z7543 u40 40),(R u1 Z7 1)⟩,⟨Z901,(R Z4907 u14 14),Z901,Z901⟩,⟨(R u91 Z1596 91),(R Z6094 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2691 116),(R (R Z7014 u40 40) u70 70),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z387,Z3661,(R (R Z7774 u35 35) u40 40),Z387⟩,⟨(R u85 Z1125 85),Z5052,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z2061 u102 102) u103 103),Z6302,(R (R Z2061 u102 102) u103 103),(R (R Z2061 u102 102) u103 103)⟩,⟨(R Z2857 u103 103),(R Z7139 u35 35),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u44 Z578 44),Z3890,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1253,Z5333,Z1253,Z1253⟩,⟨(R u101 Z2316 101),(R Z6503 u40 40),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7263 u35 35),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,(R (R Z4755 u8 8) u14 14),Z757,Z757⟩,⟨Z1447,Z5604,Z1447,Z1447⟩,⟨(R u44 Z2448 44),(R Z6900 u70 70),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3258,(R Z7403 u40 40),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3445,Z7638,Z35⟩,⟨(R u27 Z941 27),Z4933,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,(R Z6138 u40 40),Z1635,Z1635⟩,⟨(R u101 Z2738 101),(R Z7045 u40 40),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z441 65),Z3757,(R Z7809 u40 40),(R u65 Z441 65)⟩,⟨Z1168,(R Z5086 u14 14),Z1168,Z1168⟩,⟨(R u98 Z2152 98),Z6338,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2895,Z7166,Z2895,Z2895⟩⟩,⟨⟨(R Z643 u14 14),(R Z4131 u14 14),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1344,Z5372,Z1344,Z1344⟩,⟨Z2367,(R (R Z6570 u35 35) u40 40),Z2367,Z2367⟩,⟨(R u121 Z3143 121),Z7295,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z777,(R Z4777 u8 8),Z777,Z777⟩,⟨Z1504,Z5747,Z1504,Z1504⟩,⟨(R Z2484 u108 108),(R Z6926 u70 70),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3275,Z7438,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3543,Z7675,(R u65 Z125 65)⟩,⟨Z1016,Z4960,Z1016,Z1016⟩,⟨Z1657,Z6167,Z1657,Z1657⟩,⟨Z2784,(R Z7073 u35 35),Z2784,Z2784⟩⟩,⟨⟨Z491,Z3817,Z491,Z491⟩,⟨Z1193,(R Z5145 u14 14),Z1193,Z1193⟩,⟨(R u44 Z2224 44),Z6379,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2934 121),(R Z7194 u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z707,Z4355,Z707,Z707⟩,⟨(R u91 Z1381 91),Z5417,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R Z6610 u40 40),Z2392,Z2392⟩,⟨Z3183,Z7337,Z3183,Z3183⟩⟩,⟨⟨Z812,(R Z4811 u8 8),Z812,Z812⟩,⟨Z1533,Z5848,Z1533,Z1533⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z6948 u70 70),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3298,Z7474,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z300,Z3578,(R Z7707 u40 40),Z300⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5021,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1878 37),Z6236,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2824,Z7107,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z541 91),Z3854,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1225 u8 8),(R Z5192 u14 14),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6473,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u57 Z2955 57),(R Z7230 u40 40),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z731,(R Z4738 u8 8),Z731,Z731⟩,⟨(R u27 Z1398 27),Z5491,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,Z6702,Z2421,Z2421⟩,⟨Z3206,(R Z7372 u40 40),Z3206,Z3206⟩⟩,⟨⟨Z828,(R Z4883 u8 8),Z828,Z828⟩,⟨Z1552,(R Z6046 u70 70),Z1552,Z1552⟩,⟨(R u116 Z2621 116),(R (R Z6983 u35 35) u70 70),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3314,Z7511,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,Z7554,(R u1 Z12 1)⟩,⟨Z908,(R Z4913 u14 14),Z908,Z908⟩,⟨Z1614,Z6101,Z1614,Z1614⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7025 u70 70),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R (R Z400 u68 68) u70 70),Z3670,(R Z7785 u35 35),(R (R Z400 u68 68) u70 70)⟩,⟨Z1132,(R Z5058 u14 14),Z1132,Z1132⟩,⟨(R u121 Z2100 121),(R Z6316 u35 35),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2863,(R Z7144 u35 35),Z2863,Z2863⟩⟩,⟨⟨Z592,(R Z3983 u8 8),Z592,Z592⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5349,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2325,Z6513,Z2325,Z2325⟩,⟨(R u116 Z3089 116),(R Z7269 u40 40),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z761,(R (R Z4761 u8 8) u14 14),Z761,Z761⟩,⟨(R Z1473 u21 21),Z5636,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2463,(R (R Z6908 u35 35) u70 70),Z2463,Z2463⟩,⟨Z3263,Z7409,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3470,(R (R Z7652 u35 35) u40 40),(R u1 Z40 1)⟩,⟨(R u91 Z971 91),Z4939,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z6146,Z1644,Z1644⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7051,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z455,Z3775,(R Z7816 u40 40),Z455⟩,⟨(R u85 Z1176 85),(R Z5090 u14 14),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u98 Z2163 98),Z6346,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2900,Z7173,Z2900,Z2900⟩⟩,⟨⟨Z656,(R Z4175 u14 14),Z656,Z656⟩,⟨Z1352,Z5387,Z1352,Z1352⟩,⟨(R Z2376 u102 102),(R Z6580 u35 35),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3155,Z7301,Z3155,Z3155⟩⟩,⟨⟨Z796,(R Z4783 u8 8),Z796,Z796⟩,⟨Z1511,Z5751,Z1511,Z1511⟩,⟨(R u57 Z2490 57),(R Z6931 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3279,Z7443,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3548,Z7680,(R u65 Z130 65)⟩,⟨(R u116 Z1028 116),Z4972,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u98 Z1758 98),Z6179,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2800 u102 102),Z7079,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z499,Z3823,Z499,Z499⟩,⟨Z1202,(R Z5165 u14 14),Z1202,Z1202⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6383,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2941 121),Z7200,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z716,Z4531,Z716,Z716⟩,⟨(R u91 Z1385 91),Z5441,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,(R Z6618 u40 40),Z2401,Z2401⟩,⟨Z3194,Z7342,Z3194,Z3194⟩⟩,⟨⟨Z816,(R Z4838 u8 8),Z816,Z816⟩,⟨Z1537,Z5852,Z1537,Z1537⟩,⟨(R u98 Z2577 98),(R Z6954 u70 70),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3302,Z7480,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3593,Z7718,(R Z322 u8 8)⟩,⟨Z1106,Z5029,Z1106,Z1106⟩,⟨(R u37 Z1882 37),(R Z6262 u40 40),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2829,Z7113,Z2829,Z2829⟩⟩,⟨⟨(R u91 Z550 91),Z3861,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1234,Z5220,Z1234,Z1234⟩,⟨(R u44 Z2246 44),Z6482,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2976 121),Z7236,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z735,(R Z4743 u8 8),Z735,Z735⟩,⟨(R u27 Z1404 27),Z5506,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2430 u103 103),(R Z6884 u70 70),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3210,Z7385,Z3210,Z3210⟩⟩,⟨⟨(R u1 Z840 1),(R Z4888 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1560 27),(R Z6058 u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2630 116),(R Z6989 u70 70),(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3321,Z7517,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7559,(R u1 Z18 1)⟩,⟨Z921,(R Z4918 u14 14),Z921,Z921⟩,⟨Z1622,Z6110,Z1622,Z1622⟩,⟨(R u37 Z2703 37),(R Z7030 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z404 u68 68),Z3745,(R Z7790 u35 35),(R Z404 u68 68)⟩,⟨(R Z1147 u70 70),(R Z5072 u14 14),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2117,(R Z6320 u40 40),Z2117,Z2117⟩,⟨(R u116 Z2886 116),(R Z7150 u40 40),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4027 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5356,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2350 u38 38),Z6522,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3106 57),Z7281,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z766,(R (R Z4767 u8 8) u14 14),Z766,Z766⟩,⟨(R u85 Z1482 85),Z5691,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2470,(R Z6914 u70 70),Z2470,Z2470⟩,⟨Z3267,(R Z7426 u40 40),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3489,(R Z7658 u35 35),(R u98 (R u65 Z70 65) 98)⟩,⟨Z985,Z4944,Z985,Z985⟩,⟨Z1649,Z6150,Z1649,Z1649⟩,⟨Z2768,Z7056,Z2768,Z2768⟩⟩,⟨⟨(R Z480 u14 14),Z3786,Z7836,(R Z480 u14 14)⟩,⟨Z1182,(R Z5100 u14 14),Z1182,Z1182⟩,⟨Z2209,Z6358,Z2209,Z2209⟩,⟨(R u116 Z2904 116),(R Z7180 u40 40),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z668 u69 69),Z4263,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1357,Z5399,Z1357,Z1357⟩,⟨(R Z2381 u102 102),(R Z6596 u35 35),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3169,Z7306,Z3169,Z3169⟩⟩,⟨⟨(R Z802 u8 8),(R Z4792 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1521 u14 14),Z5798,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R u121 Z2519 121),(R (R Z6937 u35 35) u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3283,(R Z7458 u35 35),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3564,Z7687,(R (R u4 Z162 4) u8 8)⟩,⟨(R u85 Z1069 85),Z4984,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z6203 u40 40),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R Z2805 u102 102),Z7084,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z507,Z3828,Z507,Z507⟩,⟨Z1208,(R Z5175 u14 14),Z1208,Z1208⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6398,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2945 121),(R Z7206 u35 35),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4715,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1390 91),Z5461,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,(R Z6624 u40 40),Z2406,Z2406⟩,⟨Z3198,Z7350,Z3198,Z3198⟩⟩,⟨⟨Z820,(R Z4855 u8 8),Z820,Z820⟩,⟨Z1543,Z5872,Z1543,Z1543⟩,⟨(R u116 (R u98 Z2581 98) 116),(R Z6971 u70 70),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,⟨Z3306,Z7488,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z331,Z3604,Z7724,Z331⟩,⟨Z1110,Z5037,Z1110,Z1110⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6274,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2834,(R Z7119 u35 35),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z558 91),Z3874,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1239,Z5314,Z1239,Z1239⟩,⟨(R u37 Z2284 37),Z6490,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2980 121),Z7243,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z744,(R Z4747 u8 8),Z744,Z744⟩,⟨(R u91 Z1424 91),Z5569,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,(R Z6889 u70 70),Z2435,Z2435⟩,⟨Z3234,Z7390,Z3234,Z3234⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4899 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1572 27),(R (R Z6070 u40 40) u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2675 116),(R (R Z7003 u35 35) u70 70),(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3352,(R (R Z7531 u35 35) u40 40),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,Z7566,(R u65 Z25 65)⟩,⟨Z933,Z4922,Z933,Z933⟩,⟨Z1628,Z6124,Z1628,Z1628⟩,⟨(R u101 Z2729 101),Z7038,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z411 1),Z3750,(R Z7803 u40 40),(R u1 Z411 1)⟩,⟨Z1156,(R Z5077 u14 14),Z1156,Z1156⟩,⟨(R u44 Z2129 44),Z6328,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u116 Z2891 116),Z7161,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z618,Z4071,Z618,Z618⟩,⟨Z1321,Z5364,Z1321,Z1321⟩,⟨(R (R Z2355 u14 14) u38 38),Z6530,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z3136 121),Z7286,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z772,(R Z4772 u8 8),Z772,Z772⟩,⟨Z1496,Z5736,Z1496,Z1496⟩,⟨Z2477,(R Z6918 u70 70),Z2477,Z2477⟩,⟨Z3271,Z7432,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3510,(R Z7664 u40 40),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z1001 4),Z4950,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1653,Z6162,Z1653,Z1653⟩,⟨(R Z2777 u38 38),Z7065,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z484 u14 14),Z3811,Z7847,(R Z484 u14 14)⟩,⟨(R u85 Z1187 85),(R Z5120 u14 14),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2219 u108 108),(R Z6371 u40 40),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),Z7188,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z700,Z4303,Z700,Z700⟩,⟨(R u27 Z1377 27),Z5412,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,(R Z6606 u40 40),Z2388,Z2388⟩,⟨Z3175,Z7317,Z3175,Z3175⟩⟩,⟨⟨Z807,(R Z4801 u8 8),Z807,Z807⟩,⟨Z1528,Z5820,Z1528,Z1528⟩,⟨Z2548,(R Z6943 u70 70),Z2548,Z2548⟩,⟨Z3291,(R Z7463 u40 40),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3572,(R Z7702 u35 35),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u85 Z1079 85),Z5005,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6226,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2813,Z7090,Z2813,Z2813⟩⟩,⟨⟨Z511,Z3835,Z511,Z511⟩,⟨Z1216,(R Z5188 u14 14),Z1216,Z1216⟩,⟨(R u44 Z2236 44),(R Z6460 u35 35),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2951 57),Z7212,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z726,(R Z4734 u8 8),Z726,Z726⟩,⟨Z1394,Z5477,Z1394,Z1394⟩,⟨Z2414,Z6666,Z2414,Z2414⟩,⟨Z3202,(R Z7367 u35 35),Z3202,Z3202⟩⟩,⟨⟨Z824,(R Z4872 u8 8),Z824,Z824⟩,⟨Z1548,(R Z6038 u70 70),Z1548,Z1548⟩,⟨(R u98 Z2587 98),(R Z6977 u70 70),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3310,Z7506,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u103 103),Z3616,Z7732,(R (R Z348 u69 69) u103 103)⟩,⟨Z1114,Z5041,Z1114,Z1114⟩,⟨Z2057,Z6294,Z2057,Z2057⟩,⟨Z2847,Z7125,Z2847,Z2847⟩⟩,⟨⟨(R u44 Z569 44),Z3881,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1249,Z5323,Z1249,Z1249⟩,⟨(R u101 Z2307 101),(R Z6499 u35 35),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7257 u35 35) u40 40),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z752,(R (R Z4751 u8 8) u14 14),Z752,Z752⟩,⟨(R u91 Z1428 91),Z5594,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2441 44),(R Z6895 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3246,Z7397,Z3246,Z3246⟩⟩,⟨⟨Z887,(R Z4903 u8 8),Z887,Z887⟩,⟨(R u91 Z1586 91),(R Z6080 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2682 116),(R (R Z7008 u35 35) u70 70),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3372,(R Z7537 u35 35),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38496 ok38496)
