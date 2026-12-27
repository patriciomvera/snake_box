import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s23519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86870747275294) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 7896044216647034552344) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 8191291192222633558024) (lf 1794253) (lf 1794253)) (lf 1007733)) (node (node (lf 9740205152083657170950) (lf 1035935127282958366) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 434227) (lf 9298185919634883772444) (lf 434227) (lf 434227)) (node (lf 134704470204565) (lf 129752305074196) (lf 134704470204565) (lf 134704470204565)) (lf 8389500989)) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261234) (lf 9298122882434240004148) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 193522637193296) (lf 15838740588) (lf 193522637193296) (lf 193522637193296)) (lf 3260687)) (node (node (lf 846763051944411276) (lf 1080980471888609364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 13960110160) (lf 1597507) (lf 1597507)) (lf 1925227) (lf 3293509))) (node (node (node (lf 1335431) (lf 1026927927625547800) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 6862900449926877265948) (lf 11342766245) (lf 11342766245)) (node (lf 15906480325) (lf 7231817308207136849932) (lf 15906480325) (lf 15906480325)) (lf 8389599349)) (node (node (lf 13758734477) (lf 954870334661230632) (lf 13758734477) (lf 13758734477)) (node (lf 101716973625493) (lf 9150422816960100646942) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868569) (lf 7231970438291049119770) (lf 16711868569) (lf 16711868569)) (lf 1148555360443547838)) (node (node (lf 1261038683667202056) (lf 1144013270727770164) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 68723839311925) (lf 9372081006510169096264) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789605) (lf 8781650092559614853200) (lf 15369789605) (lf 15369789605)) (lf 3326235)) (node (node (lf 122606218076303) (lf 1080989267981631588) (lf 122606218076303) (lf 122606218076303)) (node (lf 7822338331541218279556) (lf 882808893070671932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129722662957) (lf 3342673))) (node (node (node (lf 2483200005) (lf 783712106397941788) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965354530) (lf 8855211860285916020764) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966989007) (lf 8707745985290935238668) (lf 14966989007) (lf 14966989007)) (lf 16443547861)) (node (node (lf 1712271) (lf 878304193461829676) (lf 1712271) (lf 1712271)) (node (lf 1466535) (lf 8486340035802906968104) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 7305793448880598712356) (lf 6376087579) (lf 6376087579)) (lf 70926889525313)) (node (node (lf 32437673615379) (lf 900825487919087680) (lf 32437673615379) (lf 32437673615379)) (node (lf 139101174472877) (lf 12013633548) (lf 139101174472877) (lf 139101174472877)) (lf 16040911075) (lf 3195179)) (node (node (lf 303139) (lf 1135043454868357240) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 6936606350433440595976) (lf 1646665) (lf 1646665)) (lf 9298240007367613317292) (lf 3539301))) (node (node (node (lf 2617368583) (lf 1080949681804935196) (lf 2617368583) (lf 2617368583)) (node (lf 103365704188044) (lf 9150395794262824747036) (lf 103365704188044) (lf 103365704188044)) (node (lf 5839167571) (lf 7305793436785970806798) (lf 5839167571) (lf 5839167571)) (lf 2056315)) (node (node (lf 46731190542357) (lf 1144021519279570988) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 9298059827641410191404) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 129755526299716) (lf 6376054815) (lf 6376054815)) (lf 3514795)) (node (node (lf 33537051025421) (lf 1144021520621748288) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575599) (lf 891797393312735258) (lf 12953575599) (lf 12953575599)) (lf 16712081637) (lf 3391803)) (node (node (lf 99517145063587) (lf 9150287705672744402968) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399365) (lf 8707601867903835865096) (lf 14027399365) (lf 14027399365)) (lf 9372026984762366017710) (lf 3391859)))) (node (node (node (node (lf 286727) (lf 878287699444989976) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 9297996766251510611992) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 8707863076682223829000) (lf 1794255) (lf 1794255)) (lf 811091)) (node (node (lf 7379454317793297612932) (lf 1135014319085289502) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1482931) (lf 6641584558137745408030) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248573974) (lf 8781650059574266019860) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1139548161054703804)) (node (node (lf 5838725143) (lf 864790093830291508) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 9298023806540972556346) (lf 1548349) (lf 1548349)) (node (lf 15772459235) (lf 882808889648119868) (lf 15772459235) (lf 15772459235)) (lf 3277077)) (node (node (lf 52228882915343) (lf 1135023667417153620) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 14899634270) (lf 1614019) (lf 1614019)) (lf 893035) (lf 3227975))) (node (node (node (lf 1597579) (lf 1116999920173121560) (lf 1597579) (lf 1597579)) (node (lf 11342749833) (lf 8486213928416270598172) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 6936714439023520940044) (lf 1695823) (lf 1695823)) (lf 8389566549)) (node (node (lf 43433863667727) (lf 1080956278874701864) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 9150611968144450551838) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711753881) (lf 8707755000186771390490) (lf 16711753881) (lf 16711753881)) (lf 8658083965)) (node (node (lf 10268893321) (lf 900827140340645946) (lf 10268893321) (lf 10268893321)) (node (lf 95509714816837451367415836) (lf 666607515064238088) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15906676933) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 1144039659006836836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 936856486645727300) (lf 1630279) (lf 1630279)) (lf 13429788191944845590572) (lf 3424599))) (node (node (node (lf 11074084997) (lf 878300893853155356) (lf 11074084997) (lf 11074084997)) (node (lf 7315234853) (lf 7379481341585722294300) (lf 7315234853) (lf 7315234853)) (node (lf 16040714439) (lf 81373390077966) (lf 16040714439) (lf 16040714439)) (lf 991351)) (node (node (lf 1712265) (lf 954857688331354156) (lf 1712265) (lf 1712265)) (node (lf 2023615) (lf 8412499018511429255212) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 8707800041680603316260) (lf 14698569883) (lf 14698569883)) (lf 8658034753)) (node (node (lf 10404369013426501156891) (lf 963877535526600768) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100905971869) (lf 16577052686) (lf 139100905971869) (lf 139100905971869)) (lf 15503777959) (lf 3391797)) (node (node (lf 1351717) (lf 1144052853146370172) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 8707493781512778776584) (lf 44535120437257) (lf 44535120437257)) (lf 61030076833839) (lf 3539303))) (node (node (node (lf 11208302727) (lf 1134992877333479452) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 8486340029205837201436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 7231817312605183361044) (lf 14430134419) (lf 14430134419)) (lf 16980599003)) (node (node (lf 83417800140907063963435012) (lf 864786795295408174) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526441) (lf 8412553062806469427246) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579599) (lf 122059079008326) (lf 140202699579599) (lf 140202699579599)) (lf 3211529)) (node (node (lf 1946329101) (lf 1035937878545055816) (lf 1946329101) (lf 1946329101)) (node (lf 12819325087) (lf 12013830180) (lf 12819325087) (lf 12819325087)) (lf 16711983273) (lf 3195197)) (node (node (lf 6641602578041397330052) (lf 8412426949922274918424) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495625) (lf 114358336749576) (lf 13490495625) (lf 13490495625)) (lf 9372022478413690945710) (lf 3408249)))) (node (node (node (node (lf 9518817198302440767492) (lf 878300893584719896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 9150611964845915668504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 6051198665889813790732) (lf 1925315) (lf 1925315)) (lf 2056439)) (node (node (lf 1155085) (lf 783718703467708456) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 6862999530218191224862) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 103364428267546) (lf 14430036119) (lf 14430036119)) (lf 139104597409980)) (node (node (lf 7895918115861830975622) (lf 1026927929504596020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 8486529196882861523002) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 8781713136357328388164) (lf 1876069) (lf 1876069)) (lf 3473689)) (node (node (lf 10671579279) (lf 1117010364661170262) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 15838666860) (lf 1613893) (lf 1613893)) (lf 16040943843) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 1144021517937393688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181033517) (lf 6641584557038233780252) (lf 7181033517) (lf 7181033517)) (node (lf 5436465167) (lf 107761535320076) (lf 5436465167) (lf 5436465167)) (lf 7852433461)) (node (node (lf 1216014783430770703) (lf 1134999474403246120) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 466967) (lf 8855211866882985787432) (lf 466967) (lf 466967)) (node (lf 1117010369560772760) (lf 108862657576996) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023808577)) (node (node (lf 1253525) (lf 1080966174479351866) (lf 1253525) (lf 1253525)) (node (lf 139101174472891) (lf 891787497708085256) (lf 139101174472891) (lf 139101174472891)) (lf 15369543845) (lf 3309861)) (node (node (lf 12953313433) (lf 1135033563021803622) (lf 12953313433) (lf 12953313433)) (node (lf 98531217785703672605851654) (lf 999907975236206643) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104396091565) (lf 3178845))) (node (node (node (lf 13221601413) (lf 878307490923020316) (lf 13221601413) (lf 13221601413)) (node (lf 33538124849165) (lf 8486285986010308657180) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040714383) (lf 103363622961166) (lf 16040714383) (lf 16040714383)) (lf 2089207)) (node (node (lf 1812127763) (lf 1035935128222482476) (lf 1812127763) (lf 1812127763)) (node (lf 3825639449) (lf 8412526040109193527340) (lf 3825639449) (lf 3825639449)) (node (lf 8389353501) (lf 114361826410556) (lf 8389353501) (lf 8389353501)) (lf 3227907)) (node (node (lf 6862900449933387776138) (lf 1035935129564659776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808194401632412) (lf 9933086740) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16711999717) (lf 3522869)) (node (node (lf 55528357437477) (lf 6420169582758764707864) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 666607520231620616) (lf 13490512069) (lf 13490512069)) (lf 132507192090855) (lf 3309933))) (node (node (node (lf 13355835527) (lf 878296495940796446) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 8486403079600620503068) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 90169885884436) (lf 7852433477) (lf 7852433477)) (lf 17114816699)) (node (node (lf 117110136316053) (lf 954858787842981934) (lf 117110136316053) (lf 117110136316053)) (node (lf 9150449853405299277976) (lf 9298194936729743179822) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144036915530088606) (lf 122059750096976) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3195149)) (node (node (lf 10537361557) (lf 1135017066589290568) (lf 10537361557) (lf 10537361557)) (node (lf 17114325151) (lf 12617932860) (lf 17114325151) (lf 17114325151)) (lf 16174882985) (lf 3375425)) (node (node (lf 8412526040113556504708) (lf 8486258962213521129496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745551) (lf 9127854088) (lf 745551) (lf 745551)) (lf 70926084202577) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 878307490654584856) (lf 1335429) (lf 1335429)) (node (lf 1333088032240467976) (lf 9298275989428408090648) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8634058124478226382986) (lf 7305577262904345001996) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1859763)) (node (node (lf 1206988891270258692) (lf 837761898996252712) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 93091568025198314593337364) (lf 9297969747952281223198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868629) (lf 122056126218266) (lf 16711868629) (lf 16711868629)) (lf 140204578693311)) (node (node (lf 1261021641035644936) (lf 1116991672963498036) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064438813) (lf 9298194943326812946490) (lf 33539064438813) (lf 33539064438813)) (node (lf 13134604257418382426180) (lf 936857582734803014) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195163)) (node (node (lf 14966579351) (lf 1144031962425442390) (lf 14966579351) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 1048627) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129722712165) (lf 3342667))) (node (node (node (lf 4630585349) (lf 756690508633669660) (lf 4630585349) (lf 4630585349)) (node (lf 7181131823) (lf 9150341751067296202780) (lf 7181131823) (lf 7181131823)) (node (lf 7449862223) (lf 129751768203276) (lf 7449862223) (lf 7449862223)) (lf 16712114357)) (node (node (lf 1171597) (lf 783720902490964012) (lf 1171597) (lf 1171597)) (node (lf 1564857) (lf 6862999535715749363752) (lf 1564857) (lf 1564857)) (node (lf 778331) (lf 130852890460196) (lf 778331) (lf 778331)) (lf 70926889590897)) (node (node (lf 1253513) (lf 1135009370007896122) (lf 1253513) (lf 1253513)) (node (lf 106115557138605) (lf 999873890375589896) (lf 106115557138605) (lf 106115557138605)) (lf 9003074083391570215076) (lf 3457321)) (node (node (lf 1581213) (lf 1135039056821846128) (lf 1581213) (lf 1581213)) (node (lf 7896134315035445444742) (lf 1071986465699643500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9298240007368016167084) (lf 3318163))) (node (node (node (lf 1105927) (lf 954870333855924252) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 7822230220953321111580) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 122055320911886) (lf 16174948559) (lf 16174948559)) (lf 13872528070710259515448)) (node (node (lf 10403111059) (lf 1116999921515298860) (lf 10403111059) (lf 10403111059)) (node (lf 8120705081) (lf 7379535393577343860780) (lf 8120705081) (lf 8120705081)) (node (lf 1567320846086340636) (lf 12617515068) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 1116999922857476160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 1112503467102568468) (lf 4228341807) (lf 4228341807)) (lf 16175128777) (lf 3473719)) (node (node (lf 88255274414891845003001860) (lf 7822122132363240767512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614601) (lf 8707556831907562078216) (lf 114912455614601) (lf 114912455614601)) (lf 140203907735759) (lf 3285391))) (node (node (node (lf 1122313) (lf 837756401438113822) (lf 1122313) (lf 1122313)) (node (lf 130853629116558) (lf 8486466129995403804700) (lf 130853629116558) (lf 130853629116558)) (node (lf 117112149942421) (lf 107762072190996) (lf 117112149942421) (lf 117112149942421)) (lf 8389615725)) (node (node (lf 7822230220957885309074) (lf 1080971124630487086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 94905178124558541550665754) (lf 8486340042399976734772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778321) (lf 129757271130206) (lf 778321) (lf 778321)) (lf 3326221)) (node (node (lf 10537312397) (lf 963886877818667092) (lf 10537312397) (lf 10537312397)) (node (lf 1441222253865320504) (lf 16577495108) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 1080990369708572840) (lf 3547567)) (node (node (lf 6912548903) (lf 7896017195049270280216) (lf 6912548903) (lf 6912548903)) (node (lf 876635) (lf 8707745983091911983112) (lf 876635) (lf 876635)) (lf 132507192107217) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 105562444947520) (lf 155653) (lf 155653)) (node (lf 11342766215) (lf 8412553050711841521688) (lf 11342766215) (lf 11342766215)) (node (lf 1925325) (lf 8707800026287440527368) (lf 1925325) (lf 1925325)) (lf 958563)) (node (node (lf 9740205152083657170948) (lf 1080971123556745246) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 483379) (lf 9150620974244193681436) (lf 483379) (lf 483379)) (node (lf 1098995421161226388) (lf 130851816718356) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139105067180221)) (node (node (lf 1677910035) (lf 1144021519413788718) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150620029082) (lf 9150620987438333214772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 15972958318) (lf 1859683) (lf 1859683)) (lf 3326223)) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 13959618640) (lf 565315) (lf 565315)) (lf 7449976939) (lf 3342661))) (node (node (node (lf 1597575) (lf 1035935126880305176) (lf 1597575) (lf 1597575)) (node (lf 11342766217) (lf 7822131141761518780444) (lf 11342766217) (lf 11342766217)) (node (lf 13758931085) (lf 7674539165976971395084) (lf 13758931085) (lf 13758931085)) (lf 8121131109)) (node (node (lf 7527046286980775231620) (lf 1026913083346157608) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915996881045) (lf 9297996769550045495326) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711852233) (lf 8707709964190497603610) (lf 16711852233) (lf 16711852233)) (lf 1148553160883421374)) (node (node (lf 10268893333) (lf 1144021519816441908) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311917) (lf 9150621006130030886998) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307497681093) (lf 8781713142954398154832) (lf 130307497681093) (lf 130307497681093)) (lf 3375389)) (node (node (lf 122608365592731) (lf 1117018061242564708) (lf 122608365592731) (lf 122608365592731)) (node (lf 8412634141899923931268) (lf 891816085010481203) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13429788193594314408036) (lf 3162451))) (node (node (node (lf 4630683653) (lf 783712101566103580) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8191246158425383026700) (lf 16040730831) (lf 16040730831)) (lf 16443547829)) (node (node (lf 1155209) (lf 864785695783780396) (lf 1155209) (lf 1155209)) (node (lf 1466519) (lf 9150422822457658785832) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 8191237164420267802660) (lf 14967070931) (lf 14967070931)) (lf 8658067521)) (node (node (lf 50031738740763) (lf 900827140743299136) (lf 50031738740763) (lf 50031738740763)) (node (lf 139101174472861) (lf 936847138179645452) (lf 139101174472861) (lf 139101174472861)) (lf 15504007367) (lf 3309867)) (node (node (lf 11208532131) (lf 1135043458626453624) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 7231754255613330292744) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 3359079))) (node (node (node (lf 4764852231) (lf 1080971123422527516) (lf 4764852231) (lf 4764852231)) (node (lf 129754989961380) (lf 9297969746852769595420) (lf 129754989961380) (lf 129754989961380)) (node (lf 102157552558725185994768402) (lf 6051225691885624573972) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8389615675)) (node (node (lf 29138736029701) (lf 810743599766863918) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416622761) (lf 9298113870836938735660) (lf 12416622761) (lf 12416622761)) (node (lf 8523603999) (lf 130855037943876) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 1946378253) (lf 1026930675532202056) (lf 1946378253) (lf 1946378253)) (node (lf 12953575583) (lf 936833390257528858) (lf 12953575583) (lf 12953575583)) (lf 16175112393) (lf 3440955)) (node (node (lf 99517413531813) (lf 9297861658262689251352) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 103363220307976) (lf 14027399365) (lf 14027399365)) (lf 8855513644349823500462) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 774702708119928856) (lf 286739) (lf 286739)) (node (lf 11745419399) (lf 9298113859841822457880) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 8781650052977196253192) (lf 1925327) (lf 1925327)) (lf 111830139851395718072385586)) (node (node (lf 1155211) (lf 1144021518340046878) (lf 1155211) (lf 1155211)) (node (lf 1532083) (lf 6862945487022662680606) (lf 1532083) (lf 1532083)) (node (lf 14967038163) (lf 90170288537626) (lf 14967038163) (lf 14967038163)) (lf 139105000128700)) (node (node (lf 14429642899) (lf 878307492533633076) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 8412616119798322495546) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789603) (lf 8191246189211708604484) (lf 15369789603) (lf 15369789603)) (lf 3375385)) (node (node (lf 10551960982613777399830) (lf 1144030862913814612) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 14899142750) (lf 1630403) (lf 1630403)) (lf 909419) (lf 3342663))) (node (node (node (lf 1335443) (lf 1134990678310223896) (lf 1335443) (lf 1335443)) (node (lf 12416524425) (lf 9150296715071022415900) (lf 12416524425) (lf 12416524425)) (node (lf 5436465223) (lf 7231862344203410636812) (lf 5436465223) (lf 5436465223)) (lf 8389566517)) (node (node (lf 1215997190170861574) (lf 1080971124227833896) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9002857885867424759972) (lf 9150620975343705309214) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136353804878024) (lf 8781587012478017601562) (lf 136353804878024) (lf 136353804878024)) (lf 70927023841345)) (node (node (lf 1253527) (lf 954870335869190202) (lf 1253527) (lf 1253527)) (node (lf 95509714830349899516968988) (lf 693629112828510216) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15906676901) (lf 3490079)) (node (node (lf 10671595673) (lf 1144039662764933220) (lf 10671595673) (lf 10671595673)) (node (lf 56630687899719) (lf 1112519962998456388) (lf 56630687899719) (lf 56630687899719)) (lf 13429788193594314358828) (lf 3473751))) (node (node (node (lf 13221568645) (lf 837755301926486044) (lf 13221568645) (lf 13221568645)) (node (lf 4094009357) (lf 7822203199355556839452) (lf 4094009357) (lf 4094009357)) (node (lf 13893165199) (lf 84671925010446) (lf 13893165199) (lf 13893165199)) (lf 974951)) (node (node (lf 114358739894408) (lf 954870334929666092) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653869361316282518) (lf 9297942734051098345516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 999889285820432420) (lf 16846119067) (lf 16846119067)) (lf 8657969217)) (node (node (lf 10404369013426366930962) (lf 1026926277485690944) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905906333) (lf 738671706172063764) (lf 139100905906333) (lf 139100905906333)) (lf 131407143526599) (lf 3424565)) (node (node (lf 55528088969251) (lf 1144052856904466556) (lf 55528088969251) (lf 55528088969251)) (node (lf 1477224663142154248) (lf 78074452492296) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 69826438291503) (lf 3178861))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 7674539170375017906196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980598971)) (node (node (lf 83418980732527781374738436) (lf 878307492130979886) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 9150422825756193669166) (lf 16711688377) (lf 16711688377)) (node (lf 140202699579551) (lf 129755660517446) (lf 140202699579551) (lf 140202699579551)) (lf 3227913)) (node (node (lf 4093878293) (lf 1080973874818842696) (lf 4093878293) (lf 4093878293)) (node (lf 17114325179) (lf 936838887815667748) (lf 17114325179) (lf 17114325179)) (lf 15369576617) (lf 3277117)) (node (node (lf 8412526040113757855906) (lf 9297870665461944008728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490495625) (lf 122054918258696) (lf 13490495625) (lf 13490495625)) (lf 1974385) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 837753102903230488) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 9298185917435860516888) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 81373255860236) (lf 1925339) (lf 1925339)) (lf 2056419)) (node (node (lf 147336437276676) (lf 878297596123529256) (lf 147336437276676) (lf 147336437276676)) (node (lf 33538661720085) (lf 8412526032412612132894) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631447) (lf 107762474844186) (lf 122609976631447) (lf 122609976631447)) (lf 2089087)) (node (node (lf 1253401) (lf 1035935128759353396) (lf 1253401) (lf 1253401)) (node (lf 33539064504365) (lf 9150611983537613340730) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930162520133) (lf 8191291226307494019142) (lf 59930162520133) (lf 59930162520133)) (lf 3490073)) (node (node (lf 12819095707) (lf 1117010368419266646) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 15972810803) (lf 55531042054213) (lf 55531042054213)) (lf 16846282987) (lf 3244363))) (node (node (node (lf 872488965) (lf 711654512359882780) (lf 872488965) (lf 872488965)) (node (lf 3959791651) (lf 6862945485923151052828) (lf 3959791651) (lf 3959791651)) (node (lf 6375989319) (lf 108861046964236) (lf 6375989319) (lf 6375989319)) (lf 16980582645)) (node (node (lf 9961593105864873598982) (lf 1135014319756378152) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 319511) (lf 6641611585233067819048) (lf 319511) (lf 319511)) (node (lf 136353804779672) (lf 114360215797796) (lf 136353804779672) (lf 136353804779672)) (lf 8658083953)) (node (node (lf 101715094446217) (lf 1080971125435793466) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399665309) (lf 891811141637423112) (lf 103916399665309) (lf 103916399665309)) (lf 134706081079493) (lf 3326245)) (node (node (lf 1581215) (lf 1144040758518464614) (lf 1581215) (lf 1581215)) (node (lf 98531217821732469624815622) (lf 1062958370958917683) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507057627309) (lf 3195229))) (node (node (node (lf 11074183301) (lf 900805696709787676) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723173) (lf 9150368772665060474908) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 107761669537806) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 10134659219) (lf 1080958477897957420) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 8855247897879028072492) (lf 8120639541) (lf 8120639541)) (node (lf 1024085) (lf 122058407919676) (lf 1024085) (lf 1024085)) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 1080969473014235200) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298010295745849426076) (lf 891794094777851924) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15504023753) (lf 3359031)) (node (node (lf 55528894308389) (lf 6641530511643681980440) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 84671522357256) (lf 13490512069) (lf 13490512069)) (lf 140203907735787) (lf 3342701))) (node (node (node (lf 13355901063) (lf 783713205909569566) (lf 13355901063) (lf 13355901063)) (node (lf 131404458745999) (lf 9298059818845317169180) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704818709) (lf 7231862348601457147924) (lf 5704818709) (lf 5704818709)) (lf 16846250171)) (node (node (lf 117110136348821) (lf 963865987097739310) (lf 117110136348821) (lf 117110136348821)) (node (lf 1531963) (lf 7084387492795500675124) (lf 1531963) (lf 1531963)) (node (lf 1144036915530023070) (lf 129756331606096) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3244301)) (node (node (lf 10537361549) (lf 1135017070347386952) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 12617441340) (lf 1581121) (lf 1581121)) (lf 16711753897) (lf 3408193)) (node (node (lf 8412526040113757855876) (lf 9150341748868272947224) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876623) (lf 7231970428395444469768) (lf 876623) (lf 876623)) (lf 70926084186193) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 900803497686532120) (lf 1597573) (lf 1597573)) (node (lf 10920724715757726105608) (lf 6198817663272125448220) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027432133) (lf 7674512144379207122956) (lf 14027432133) (lf 14027432133)) (lf 1728691)) (node (node (lf 10537246853) (lf 864783496760524840) (lf 10537246853) (lf 10537246853)) (node (lf 93091568007182266614972436) (lf 7379535385880762466334) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430150809) (lf 129752707727386) (lf 14430150809) (lf 14430150809)) (lf 140203773386943)) (node (node (lf 1261038683667218452) (lf 1116999922052169780) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570860077) (lf 9298276008120105762874) (lf 68723570860077) (lf 68723570860077)) (node (lf 13134604257418382426148) (lf 8707863110767084290118) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3244315)) (node (node (lf 12819095695) (lf 1144031966183538774) (lf 12819095695) (lf 12819095695)) (node (lf 11953940565910645915652) (lf 1466496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68726792478821) (lf 3178833))) (node (node (node (lf 1409392645) (lf 878294296783290396) (lf 1409392645) (lf 1409392645)) (node (lf 7181131811) (lf 9297915703657241051164) (lf 7181131811) (lf 7181131811)) (node (lf 6375989263) (lf 130851279847436) (lf 6375989263) (lf 6375989263)) (lf 16980549861)) (node (node (lf 14026924173) (lf 878297596391964716) (lf 14026924173) (lf 14026924173)) (node (lf 1515687) (lf 8486313014205142695976) (lf 1515687) (lf 1515687)) (node (lf 745555) (lf 11006902308) (lf 745555) (lf 745555)) (lf 8658067577)) (node (node (lf 1515673) (lf 1135014320964337722) (lf 1515673) (lf 1515673)) (node (lf 106115557138589) (lf 1062947927477813256) (lf 106115557138589) (lf 106115557138589)) (lf 1892455) (lf 3506473)) (node (node (lf 1581209) (lf 1135039060579942512) (lf 1581209) (lf 1581209)) (node (lf 8486430125394151096454) (lf 5682227753418909384712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8855504637150434525356) (lf 3514795))) (node (node (node (lf 1006706695) (lf 963856091493089308) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 7896017197248293535772) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948557) (lf 129751902421006) (lf 16174948557) (lf 16174948557)) (lf 1693419988264583224)) (node (node (lf 7748434236364146507923) (lf 1135001673426501676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825541145) (lf 8412553061706957799468) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 108864805060676) (lf 1826911) (lf 1826911)) (lf 3326211)) (node (node (lf 1286173) (lf 1135012668542779456) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 10335182874) (lf 4228341791) (lf 4228341791)) (lf 16175128745) (lf 3506487)) (node (node (lf 88255274414894044026257412) (lf 7895909108658213191704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646791) (lf 90169080578056) (lf 1646791) (lf 1646791)) (lf 140203907735727) (lf 3309935))) (node (node (node (lf 40134926082057) (lf 900806796221415454) (lf 40134926082057) (lf 40134926082057)) (node (lf 130854635823246) (lf 9298122869240100470812) (lf 130854635823246) (lf 130854635823246)) (node (lf 16443416773) (lf 108861583835156) (lf 16443416773) (lf 16443416773)) (lf 8658067565)) (node (node (lf 7822230218758660702340) (lf 1116988374428614702) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559963) (lf 9150422829054728552500) (lf 105016045559963) (lf 105016045559963)) (node (lf 1056863) (lf 130856782774366) (lf 1056863) (lf 1056863)) (lf 3162383)) (node (node (lf 12684861589) (lf 1026937276360065108) (lf 12684861589) (lf 12684861589)) (node (lf 12953575613) (lf 13288128563) (lf 12953575613) (lf 12953575613)) (lf 1117019166727536808) (lf 3178821)) (node (node (lf 6912532515) (lf 8412526029114077249560) (lf 6912532515) (lf 6912532515)) (node (lf 1486246157188972610) (lf 8191246156226359771144) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16175194321) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 702645114081869848) (lf 286725) (lf 286725)) (node (lf 15503532199) (lf 8486340027006813945880) (lf 15503532199) (lf 15503532199)) (node (lf 1679499) (lf 8781587002582412951560) (lf 1679499) (lf 1679499)) (lf 958547)) (node (node (lf 11342520455) (lf 1116999920575774750) (lf 11342520455) (lf 11342520455)) (node (lf 417827) (lf 9298194926834138529820) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 9933160468) (lf 1761367) (lf 1761367)) (lf 139104664527037)) (node (node (lf 2080579607) (lf 837768496066019380) (lf 2080579607) (lf 2080579607)) (node (lf 1126003273486450842) (lf 9298194940028278063156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040483) (lf 7305793462074738245692) (lf 6913040483) (lf 6913040483)) (lf 3195157)) (node (node (lf 17044242358287) (lf 1117009268907638868) (lf 17044242358287) (lf 17044242358287)) (node (lf 581699) (lf 16577593424) (lf 581699) (lf 581699)) (lf 7315742819) (lf 3162439))) (node (node (node (lf 1204363) (lf 1080971123154092056) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 7895918118056491204636) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480269) (lf 693631317019148300) (lf 15906480269) (lf 15906480269)) (lf 8121131093)) (node (node (lf 1171471) (lf 1026927928699289640) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 9298122870339612098590) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295834777) (lf 8781496940485470027802) (lf 14295834777) (lf 14295834777)) (lf 9408965512754617893054)) (node (node (lf 84122774184073) (lf 864793392365174842) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570810925) (lf 9150621013826612281444) (lf 68723570810925) (lf 68723570810925)) (lf 125909316706469) (lf 3359007)) (node (node (lf 122606218043535) (lf 1117018065000661092) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670170696942895236) (lf 891816092325429308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13429734148749317144620) (lf 3359063))) (node (node (node (lf 4630814725) (lf 878297595318222876) (lf 4630814725) (lf 4630814725)) (node (lf 4094009381) (lf 6641611578635998052380) (lf 4094009381) (lf 4094009381)) (node (lf 14027448463) (lf 8707754992490189996044) (lf 14027448463) (lf 14027448463)) (lf 16443416757)) (node (node (lf 14026907785) (lf 878307491996762156) (lf 14026907785) (lf 14026907785)) (node (lf 1564839) (lf 8486529186987256873000) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 7674737337554715590692) (lf 16846151899) (lf 16846151899)) (lf 8658034801)) (node (node (lf 50031738707987) (lf 954868683447631936) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996946589) (lf 9529876494) (lf 103915996946589) (lf 103915996946589)) (lf 16040911047) (lf 3326251)) (node (node (lf 15235063971) (lf 1144050654123114616) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 7305541231908302716936) (lf 40136939708425) (lf 40136939708425)) (lf 62129856929895) (lf 3408231))) (node (node (node (lf 9597689991) (lf 1116978478823964700) (lf 9597689991) (lf 9597689991)) (node (lf 129753983254668) (lf 7379535384781250838556) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430150867) (lf 84672327663636) (lf 14430150867) (lf 14430150867)) (lf 17114833147)) (node (node (lf 46732801155093) (lf 837765197531136046) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 8486313017503677579310) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 13154385988) (lf 140202699612375) (lf 140202699612375)) (lf 3383707)) (node (node (lf 4093878299) (lf 1026930679290298440) (lf 4093878299) (lf 4093878299)) (node (lf 17114341567) (lf 1112503467505221658) (lf 17114341567) (lf 17114341567)) (lf 16175112361) (lf 3506491)) (node (node (lf 95119098552453) (lf 6198817661073102192664) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455598217) (lf 107761266884616) (lf 114912455598217) (lf 114912455598217)) (lf 9372026984762365821102) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 878296495538143256) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 9298122867041077215256) (lf 15503581351) (lf 15503581351)) (node (lf 1695883) (lf 78074720927756) (lf 1695883) (lf 1695883)) (lf 2056437)) (node (node (lf 1171595) (lf 774711504212951080) (lf 1171595) (lf 1171595)) (node (lf 1466531) (lf 8486258965512056012830) (lf 1466531) (lf 1466531)) (node (lf 14967038151) (lf 6936714446720102334490) (lf 14967038151) (lf 14967038151)) (lf 139105000063164)) (node (node (lf 14429708439) (lf 900827139937992756) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026797) (lf 8486403096093294919738) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 8707800059272789360708) (lf 15504007331) (lf 15504007331)) (lf 3408153)) (node (node (lf 10551960982613777367054) (lf 1144030866671910996) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1728707) (lf 15838576691) (lf 1728707) (lf 1728707)) (lf 16040960235) (lf 3490121))) (node (node (node (lf 1597587) (lf 1135014318682636312) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 9297870667660967264284) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6376005711) (lf 7674584201973245181964) (lf 6376005711) (lf 6376005711)) (lf 7852564565)) (node (node (lf 1216014782356905990) (lf 1116985075893731368) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 9002857885867424759956) (lf 9298194927933650157598) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117661972889752) (lf 103365099356196) (lf 117661972889752) (lf 117661972889752)) (lf 70927023808625)) (node (node (lf 10268876937) (lf 1026927929907249210) (lf 10268876937) (lf 10268876937)) (node (lf 106115557187765) (lf 9127223304) (lf 106115557187765) (lf 106115557187765)) (lf 16443547845) (lf 3178789)) (node (node (lf 1302685) (lf 1117019160754192486) (lf 1302685) (lf 1302685)) (node (lf 56630687883271) (lf 936857586157355078) (lf 56630687883271) (lf 56630687883271)) (lf 139104396091621) (lf 3490135))) (node (node (node (lf 10000375941) (lf 878304192388087836) (lf 10000375941) (lf 10000375941)) (node (lf 7315365933) (lf 7895990175650529263644) (lf 7315365933) (lf 7315365933)) (node (lf 16040845519) (lf 90169483231246) (lf 16040845519) (lf 16040845519)) (lf 974935)) (node (node (lf 1204243) (lf 1026915282369413164) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 6862999537914772619308) (lf 1515577) (lf 1515577)) (node (lf 1024091) (lf 107764756545596) (lf 1024091) (lf 1024091)) (lf 3162371)) (node (node (lf 10404369013426501148690) (lf 1026927930309902400) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9298023808194401697964) (lf 9932529684) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9076870067985174806694) (lf 3473717)) (node (node (lf 55528357404707) (lf 5829873772398985314328) (lf 55528357404707) (lf 55528357404707)) (node (lf 1477224663142137864) (lf 81372987424776) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 110621361578709332567834702) (lf 3195245))) (node (node (node (lf 10134610055) (lf 1144000076588236828) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 9297996768450533867548) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 8781343814799604269076) (lf 1744981) (lf 1744981)) (lf 17114816747)) (node (node (lf 83418980840616371454885892) (lf 900815592314437678) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416524441) (lf 8486529190285791756334) (lf 12416524441) (lf 12416524441)) (node (lf 1144036915530088654) (lf 130855172161606) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3326217)) (node (node (lf 4093878285) (lf 1117002668079775816) (lf 4093878285) (lf 4093878285)) (node (lf 12819226783) (lf 1071955128611618852) (lf 12819226783) (lf 12819226783)) (lf 16712081609) (lf 3309885)) (node (node (lf 8412490009117514285188) (lf 6641584554839210524696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712329) (lf 129751499767816) (lf 1712329) (lf 1712329)) (lf 70926084202605) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 878304192119652376) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 9150620972045170425880) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794187) (lf 6936642381429482881036) (lf 1794187) (lf 1794187)) (lf 2056403)) (node (node (lf 147337511018500) (lf 810740301231980584) (lf 147337511018500) (lf 147337511018500)) (node (lf 93089501971846011145191444) (lf 8486313008707584557086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 108861986488346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023726687)) (node (node (lf 13745439023113) (lf 1080962875944468532) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064504349) (lf 9298185936127558189114) (lf 33539064504349) (lf 33539064504349)) (node (lf 64328745918533) (lf 8707800060372300988486) (lf 64328745918533) (lf 64328745918533)) (lf 3522841)) (node (node (lf 14966579355) (lf 1135024763170685014) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565910847266882) (lf 15973376110) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1126030764565946594) (lf 3260747))) (node (node (node (lf 1409359877) (lf 711654507528044572) (lf 1409359877) (lf 1409359877)) (node (lf 7181017123) (lf 8412471988117571960860) (lf 7181017123) (lf 7181017123)) (node (lf 7449731143) (lf 114358605185036) (lf 7449731143) (lf 7449731143)) (lf 16712114405)) (node (node (lf 11745353871) (lf 1144006673658003496) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123072213014) (lf 6862972514117985091624) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 136353670561944) (lf 122056797306916) (lf 136353670561944) (lf 136353670561944)) (lf 70927023743041)) (node (node (lf 10268876937) (lf 1116994971498381370) (lf 10268876937) (lf 10268876937)) (node (lf 139100906021045) (lf 936823494652878856) (lf 139100906021045) (lf 139100906021045)) (lf 130307497435301) (lf 3375401)) (node (node (lf 1286297) (lf 1144040762276560998) (lf 1286297) (lf 1286297)) (node (lf 98531217821735768159698950) (lf 1071971072536854608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104127590573) (lf 3277149))) (node (node (node (lf 13221666949) (lf 900827138327379996) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 9297942725255005323292) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965257) (lf 108861181181966) (lf 7583965257) (lf 7583965257)) (lf 2023639)) (node (node (lf 10403094675) (lf 1080971124496269356) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 9297969755648862617644) (lf 4362543145) (lf 4362543145)) (node (lf 696349) (lf 129754989428796) (lf 696349) (lf 696349)) (lf 3260675)) (node (node (lf 8043618172539944263818) (lf 1080971125838446656) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592315) (lf 936830091722645524) (lf 4362592315) (lf 4362592315)) (lf 15504023721) (lf 3408183)) (node (node (lf 55528894341157) (lf 6862891440528599253016) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 7305604282303086018568) (lf 14027399367) (lf 14027399367)) (lf 140203907735783) (lf 3162479))) (node (node (node (lf 13356032135) (lf 878297595452440606) (lf 13356032135) (lf 13356032135)) (node (lf 104465350049934) (lf 9150539909450900865052) (lf 104465350049934) (lf 104465350049934)) (node (lf 14295916741) (lf 7674584206371291693076) (lf 14295916741) (lf 14295916741)) (lf 9372081034554964132026)) (node (node (lf 6641530511650192507012) (lf 1026916381881040942) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094124059) (lf 7379535397975390371892) (lf 4094124059) (lf 4094124059)) (node (lf 1144036915261587614) (lf 130855843250256) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3260685)) (node (node (lf 12684861595) (lf 1144024265844047944) (lf 12684861595) (lf 12684861595)) (node (lf 1441187619047702584) (lf 16577429564) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1117024664420122824) (lf 3440961)) (node (node (lf 1368103) (lf 6862972505321892069400) (lf 1368103) (lf 1368103)) (node (lf 745539) (lf 7305793433487435923464) (lf 745539) (lf 745539)) (lf 1657395039200723052) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 900827138058944536) (lf 1138823) (lf 1138823)) (node (lf 1333096278779019272) (lf 6420178592157042720796) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 15906513101) (lf 84671790792716) (lf 15906513101) (lf 15906513101)) (lf 9224480056518695862450)) (node (node (lf 11610988677) (lf 878307491728326696) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447589) (lf 8412553054010376405022) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868617) (lf 130852219371546) (lf 16711868617) (lf 16711868617)) (lf 1148555360443678942)) (node (node (lf 10330428896601853558792) (lf 1135006071473012788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 9298113886230101524552) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676963) (lf 1062958372301406278) (lf 15906676963) (lf 15906676963)) (lf 3277083)) (node (node (lf 14966579343) (lf 1035953267949748324) (lf 14966579343) (lf 14966579343)) (node (lf 125908377247941) (lf 1048695) (lf 125908377247941) (lf 125908377247941)) (lf 59930565189677) (lf 3211601))) (node (node (node (lf 2483134469) (lf 774704907143184412) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966160048162) (lf 7822194192156302082076) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449731087) (lf 9396289548) (lf 7449731087) (lf 7449731087)) (lf 16980549845)) (node (node (lf 1171593) (lf 810742500255236140) (lf 1171593) (lf 1171593)) (node (lf 1515671) (lf 9150395800859894513704) (lf 1515671) (lf 1515671)) (node (lf 1007707) (lf 7231970443788607258660) (lf 1007707) (lf 1007707)) (lf 70926889590849)) (node (node (lf 1269787) (lf 1144016569262653498) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 1112518859460280328) (lf 139101174472885) (lf 139101174472885)) (lf 13208400242012121219110) (lf 3522857)) (node (node (lf 105563720745112) (lf 1144046256076603504) (lf 105563720745112) (lf 105563720745112)) (node (lf 8486466154191170060422) (lf 6051162634893771505672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9298240007368015970476) (lf 3539297))) (node (node (node (lf 4764803079) (lf 1026927927893983260) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 8412526031313100505116) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948553) (lf 130851414065166) (lf 16174948553) (lf 16174948553)) (lf 2040053)) (node (node (lf 1220629) (lf 1135014320024813612) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 9297996777246626889772) (lf 8120639529) (lf 8120639529)) (node (lf 8523604059) (lf 114362363281476) (lf 8523604059) (lf 8523604059)) (lf 3416479)) (node (node (lf 15944730714125) (lf 1135014321366990912) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 12013748250) (lf 4228243487) (lf 4228243487)) (lf 16711999657) (lf 3522871)) (node (node (lf 88255274414894044227608580) (lf 8412417942723020161048) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13490512009) (lf 7231862342004387381256) (lf 13490512009) (lf 13490512009)) (lf 140203773452463) (lf 3482023))) (node (node (node (lf 9740205143286557491204) (lf 954870333990141982) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664227982) (lf 8486529180390187106332) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295802005) (lf 114359142055956) (lf 14295802005) (lf 14295802005)) (lf 70926889492541)) (node (node (lf 7822230220957683957892) (lf 1116999921649516590) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 138001394393243) (lf 9297996781644673400884) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657821777) (lf 14899216478) (lf 8657821777) (lf 8657821777)) (lf 3211535)) (node (node (lf 12684861581) (lf 1035944471856726100) (lf 12684861581) (lf 12684861581)) (node (lf 12953559225) (lf 13289021510) (lf 12953559225) (lf 12953559225)) (lf 1117024664419893416) (lf 3195205)) (node (node (lf 6912598055) (lf 8486313005409049673752) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 8707754990291166740488) (lf 1695949) (lf 1695949)) (lf 16175177937) (lf 83572212391960))))) (node (node (node (node (node (lf 155655) (lf 702645109250031640) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 9150422813661565763608) (lf 11745419427) (lf 11745419427)) (node (lf 1695939) (lf 936823497874341896) (lf 1695939) (lf 1695939)) (lf 1007699)) (node (node (lf 13490266249) (lf 1134993976845107230) (lf 13490266249) (lf 13490266249)) (node (lf 417811) (lf 9298275991627431346204) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 8781587009179482718228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139105000128748)) (node (node (lf 5838675991) (lf 878304193998700596) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 9298276004821570879540) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 8707746011679214305340) (lf 15504023779) (lf 15504023779)) (lf 3227925)) (node (node (lf 34636696870927) (lf 1135023663659057236) (lf 34636696870927) (lf 34636696870927)) (node (lf 680003) (lf 14898937907) (lf 680003) (lf 680003)) (lf 8255283307) (lf 3211591))) (node (node (node (lf 1335435) (lf 1116976279800709144) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 8412426952121298173980) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027648652) (lf 90169349013516) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8121131061)) (node (node (lf 25840603750407) (lf 1035935127954047016) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702859460757) (lf 8486529181489698734110) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711852185) (lf 7305793443383040573466) (lf 16711852185) (lf 16711852185)) (lf 70927023841401)) (node (node (lf 10268893333) (lf 878307492936286266) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810909) (lf 9298276032309361573990) (lf 68723570810909) (lf 68723570810909)) (lf 16443613413) (lf 3408159)) (node (node (lf 122608365592719) (lf 1135032463510175844) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670172895966150788) (lf 936852081955274803) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13429788193594314407980) (lf 3408215))) (node (node (node (lf 10000343173) (lf 810733704162213916) (lf 10000343173) (lf 10000343173)) (node (lf 3020201997) (lf 6862972507520915324956) (lf 3020201997) (lf 3020201997)) (node (lf 14966972615) (lf 8707863078881247084556) (lf 14966972615) (lf 14966972615)) (lf 9298276040562678857908)) (node (node (lf 1712269) (lf 900827139401121836) (lf 1712269) (lf 1712269)) (node (lf 1564823) (lf 7379481350381815316524) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 8191291207615796346916) (lf 14967070875) (lf 14967070875)) (lf 70926621089857)) (node (node (lf 10404368998033204142098) (lf 954870336271843392) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100905971885) (lf 12013649934) (lf 139100905971885) (lf 139100905971885)) (lf 16040911015) (lf 3375413)) (node (node (lf 1017911383462019235) (lf 1144050657881211000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 44535120453641) (lf 8190984947447971807240) (lf 44535120453641) (lf 44535120453641)) (lf 62129856897071) (lf 3457383))) (node (node (node (lf 10134560903) (lf 1116999920441557020) (lf 10134560903) (lf 10134560903)) (node (lf 129754989961356) (lf 8412553052910864777244) (lf 129754989961356) (lf 129754989961356)) (node (lf 14698586323) (lf 6936669407425293664276) (lf 14698586323) (lf 14698586323)) (lf 16980599019)) (node (node (lf 46732801187861) (lf 878304193596047406) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 9297969756748374245422) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 114362497499206) (lf 140202699612319) (lf 140202699612319)) (lf 3178761)) (node (node (lf 33537050976269) (lf 1035937874786959432) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819325103) (lf 1071941381696372762) (lf 12819325103) (lf 12819325103)) (lf 16711983305) (lf 3178813)) (node (node (lf 125906229502117) (lf 6862900447727854010392) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 108860778528776) (lf 1646789) (lf 1646789)) (lf 9372026984762097385646) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 783709907374686232) (lf 548899) (lf 548899)) (node (lf 15503515783) (lf 8486529178191163850776) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 5682263784414951669772) (lf 1794243) (lf 1794243)) (lf 2007219)) (node (node (lf 1269899) (lf 878296496611885096) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 9150341752166807830558) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 7674584209669826576410) (lf 14967038103) (lf 14967038103)) (lf 1139548161054703804)) (node (node (lf 14429642887) (lf 954870335466537012) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 9150485882748046737466) (lf 35738222026781) (lf 35738222026781)) (node (lf 8634112179769926238370) (lf 8781587035567761784900) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424537)) (node (node (lf 10671579287) (lf 1026938372113596502) (lf 10671579287) (lf 10671579287)) (node (lf 1859779) (lf 15839158380) (lf 1859779) (lf 1859779)) (lf 15906726115) (lf 3162443))) (node (node (node (lf 1597603) (lf 1143997877564981272) (lf 1597603) (lf 1597603)) (node (lf 3959808045) (lf 6420223628153316507676) (lf 3959808045) (lf 3959808045)) (node (lf 7449747535) (lf 103363488743436) (lf 7449747535) (lf 7449747535)) (lf 7852564533)) (node (node (lf 1216014783430647814) (lf 1116999921246863400) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002839869819446395028) (lf 9298275992726942973982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136353804877976) (lf 107763145932836) (lf 136353804877976) (lf 136353804877976)) (lf 8658083961)) (node (node (lf 12416393365) (lf 1035935129162006586) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187757) (lf 12013600776) (lf 106115557187757) (lf 106115557187757)) (lf 16443547813) (lf 3227941)) (node (node (lf 1302681) (lf 1117019164512288870) (lf 1302681) (lf 1302681)) (node (lf 98530627489893313900199942) (lf 1112503470458011718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507057823917) (lf 3539287))) (node (node (node (lf 11074117765) (lf 864776899690758172) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 8412499009715336232988) (lf 7315234829) (lf 7315234829)) (node (lf 14966972559) (lf 7674584203072756809742) (lf 14966972559) (lf 14966972559)) (lf 2040055)) (node (node (lf 1812111379) (lf 1026927928967725100) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 7084360466799689891884) (lf 3825639465) (lf 3825639465)) (node (lf 6107602973) (lf 108864268189756) (lf 6107602973) (lf 6107602973)) (lf 3195139)) (node (node (lf 102815008792731) (lf 1035933476740448320) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401697948) (lf 12013699092) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16175128805) (lf 3506485)) (node (node (lf 29140078370853) (lf 6198808653873847435288) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 7674512142180183867400) (lf 114912455614661) (lf 114912455614661)) (lf 110620845065368920025317422) (lf 3244397))) (node (node (node (lf 11208351879) (lf 1144021518205829148) (lf 11208351879) (lf 11208351879)) (node (lf 7449468943) (lf 7822320292945868685340) (lf 7449468943) (lf 7449468943)) (node (lf 5704933445) (lf 693635715065659412) (lf 5704933445) (lf 5704933445)) (lf 17114816731)) (node (node (lf 99516339658901) (lf 900827139535339566) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622825) (lf 9150620984139798331438) (lf 16711622825) (lf 16711622825)) (node (lf 1004422578034032798) (lf 13288603718) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178765)) (node (node (lf 10478020865789331144716) (lf 1117002671837872200) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325167) (lf 12616958003) (lf 17114325167) (lf 17114325167)) (lf 16712081577) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 6862945483724127797272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646729) (lf 130851011411976) (lf 1646729) (lf 1646729)) (lf 62129856946257) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 864774700667502616) (lf 1204357) (lf 1204357)) (node (lf 1333096278779019300) (lf 9298194924635115274264) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1925259) (lf 7231790286609372577804) (lf 1925259) (lf 1925259)) (lf 2056371)) (node (node (lf 147337511141389) (lf 878300894658461736) (lf 147337511141389) (lf 147337511141389)) (node (lf 93091568025198314593337380) (lf 9150395795362336374814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150857) (lf 114359544709146) (lf 14430150857) (lf 14430150857)) (lf 140204578824415)) (node (node (lf 10330428896601853558792) (lf 1080971125033140276) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 9150620990736868098106) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162274341) (lf 8781587036667273412678) (lf 59930162274341) (lf 59930162274341)) (lf 3162395)) (node (node (lf 10671546511) (lf 1135024766928781398) (lf 10671546511) (lf 10671546511)) (node (lf 11953868501719538221060) (lf 15972884590) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1941613) (lf 3293515))) (node (node (node (lf 2483101701) (lf 878288799225069596) (lf 2483101701) (lf 2483101701)) (node (lf 3959808035) (lf 8486258964412544385052) (lf 3959808035) (lf 3959808035)) (node (lf 5302181903) (lf 122055186694156) (lf 5302181903) (lf 5302181903)) (lf 16712114389)) (node (node (lf 7600842271574514024582) (lf 1144021519011135528) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515699) (lf 9150368779262130241576) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 129753378816036) (lf 1794139) (lf 1794139)) (lf 8658083905)) (node (node (lf 12416393353) (lf 1116999922454822970) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021037) (lf 936847137911209992) (lf 139100906021037) (lf 139100906021037)) (lf 134705543946405) (lf 3408169)) (node (node (lf 12953297049) (lf 1117024662070427760) (lf 12953297049) (lf 12953297049)) (node (lf 8486466157489772093634) (lf 1071971068510322768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9298240007368016167116) (lf 3342685))) (node (node (node (lf 13221798021) (lf 954848892238331932) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723149) (lf 6862999529118679597084) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271052884099144) (lf 114358739402766) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2039929)) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 7084387488397454164012) (lf 4362543129) (lf 4362543129)) (node (lf 1024029) (lf 130854501072956) (lf 1024029) (lf 1024029)) (lf 3293443)) (node (node (lf 8043618171440365453450) (lf 1116998270033264704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592303) (lf 936847138716516372) (lf 4362592303) (lf 4362592303)) (lf 16712081639) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 7379400274593406222360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 7674539163777948139528) (lf 14027399367) (lf 14027399367)) (lf 132507192058031) (lf 3211631))) (node (node (node (lf 7305658333200028598407) (lf 878300893987373086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130854635823270) (lf 9298113862040845713436) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916693) (lf 103364025614356) (lf 14295916693) (lf 14295916693)) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 1035923581135798318) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228341787) (lf 8412553066105004310580) (lf 4228341787) (lf 4228341787)) (node (lf 9371950412022486253726) (lf 13959692368) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293453)) (node (node (lf 103914386186389) (lf 1144024269602144328) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441222253865320508) (lf 13154803780) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1117024664420122792) (lf 3522881)) (node (node (lf 3154452519) (lf 6862999526919656341528) (lf 3154452519) (lf 3154452519)) (node (lf 876611) (lf 7674728314962298044424) (lf 876611) (lf 876611)) (lf 16175194349) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 954870333587488792) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 6641539521041959993372) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432077) (lf 6936669403027247153164) (lf 14027432077) (lf 14027432077)) (lf 2007157)) (node (node (lf 11611119757) (lf 900827139132686376) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447573) (lf 8486340030305348829214) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430052505) (lf 10335813658) (lf 14430052505) (lf 14430052505)) (lf 1148555360443678910)) (node (node (lf 1261038683667218440) (lf 1135014320561684532) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35738221977645) (lf 9372026963314640552008) (lf 35738221977645) (lf 35738221977645)) (node (lf 15369789637) (lf 8707863116264642429008) (lf 15369789637) (lf 15369789637)) (lf 3293467)) (node (node (lf 14966841503) (lf 1080989264223535204) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 2023552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68727060930661) (lf 3244369))) (node (node (node (lf 4630618117) (lf 878296495806578716) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966965370924) (lf 8412490002516081475612) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027448519) (lf 7231970430594467725324) (lf 14027448519) (lf 14027448519)) (lf 16980549813)) (node (node (lf 14026924169) (lf 878300894926897196) (lf 14026924169) (lf 14026924169)) (node (lf 1564851) (lf 8412553059507934543912) (lf 1564851) (lf 1564851)) (node (lf 745499) (lf 8781496945983028166692) (lf 745499) (lf 745499)) (lf 8658067569)) (node (node (lf 32437673631771) (lf 1144021520219095098) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557073053) (lf 806225706555179020) (lf 106115557073053) (lf 106115557073053)) (lf 13208400242012120989734) (lf 3162411)) (node (node (lf 1335331) (lf 1144046259834699888) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 76974940848136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298226494919463764140) (lf 3391845))) (node (node (node (lf 1543626759) (lf 1035935127148740636) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 8486313007608072929308) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080978823360118984) (lf 9530507278) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2039993)) (node (node (lf 29139004497941) (lf 1144008872681259052) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 9298023798844391161900) (lf 8120639513) (lf 8120639513)) (node (lf 8523604055) (lf 122058944790596) (lf 8523604055) (lf 8523604055)) (lf 3482023)) (node (node (lf 1946378261) (lf 1144019867797536832) (lf 1946378261) (lf 1946378261)) (node (lf 12953575611) (lf 846761400327438362) (lf 12953575611) (lf 12953575611)) (lf 15503794345) (lf 3359035)) (node (node (lf 95119098552483) (lf 8486204919017992585240) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490512009) (lf 7674584199774221926408) (lf 13490512009) (lf 13490512009)) (lf 9372026984762366017742) (lf 3539313))) (node (node (node (lf 9740205152082650513412) (lf 963877533244899358) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 9150611967044938924060) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 122055723565076) (lf 16443416725) (lf 16443416725)) (lf 8658067517)) (node (node (lf 7822230220957885309060) (lf 1135002772938129454) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855787295844221082) (lf 9298023803242437673012) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1056849) (lf 130857722298476) (lf 1056849) (lf 1056849)) (lf 3244303)) (node (node (lf 103914386137229) (lf 1035944475614822484) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304824) (lf 13959299123) (lf 106115624304824) (lf 106115624304824)) (lf 1117024664285675688) (lf 3227973)) (node (node (lf 6912532487) (lf 9297969744653746339864) (lf 6912532487) (lf 6912532487)) (node (lf 1679555) (lf 891787501600555016) (lf 1679555) (lf 1679555)) (lf 132507124990160) (lf 85771235647516))))))
set_option maxRecDepth 524288 in
private def p23519 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c444c88b50d2219946ad85ad0d1606040f688a30c7e20e444a831903aa30a249ec2430d8a1aec35789bd166626a449c893d06ca26ca4d4c2430d8a1aec35789bd004e00540dc89a906ca26cc434831906fe0b840f48983039e30a6047808b185126ce32886910cca26ca4d4c243011e022c013801510da272418c86910b5a07b44d481d1185332340b18c289ab7009400a86650d1618f431f80fa937b105c20289bd13721a4433285bb0c761a2a4c8c34306962642697c11f19831b843f84c678bb609e2448c899115222d4328869f0bb608bc4484b33811e25161458944938b199434449b38bee1a7a4d1c08b137a268c46f49ad85120b8415649a38b62099a4cec5ad0d11266619e834713231b2446148e38bb608bc471498f8d7622c24c5c97d13071aec48e497d85ba19241408627039e25e632d829712eb23d43f4495b8d761b244ad496d8c261a1a0d4c3710351259e0b18c6692c718fc34549578fda1c3a4a2c35f05fd06a6047808d021a06a23d5c7ab0f8f1f743e3491991ee046a47dc70b023523de38688f58ff21d22479c6710d4123c6372875305691f0e3fd87c291af13fc63a48cd823622f615a8d430e1522e630b82ca84330b6c10c47118e721f7438848ad804a007424781990221209e00e80151af1205e2a382ca90170fbc6bb478d87862cca389c3ed08bd1b863708712835313ac0d4473b85161944338861c8dbf041c08f43cd9296074446142ab85120aaa157c289055d0a5616d81070433087439c86df0e22047a0f3cd6b1ae610542068d7507da17ec0f38219115a25b403d8827037606bc0da89571ab6219436186511382199434e84ef093613544c142198bf617f41f685610aae197400e840d0776101400a80290746086400e840d0776101400a802907460f3414a86b7079622d44d989a900f620bc25084a7133235ec4c542958116009c00a829503de07b439d8266852b022c1328295111a230c03d81bb10151cee0138015068e0cf40f6829511850f36202801500520e8c047808b004e259c4768963079a214c1e589750b9630ec67f8c9d19c6145c0ae81611972320c66b82a303dd1cde24c84ee879b06e44a086b712ea0f2e3328686843308640da81b9079a0f2c03d89710d8625021e6c82b0d86205a10cc219079a25c426b8852879b01ec1e6882b10d2129c26a8986879b09ec1e2867b19d509ee33d8ce0843322c426b883883cf35d42fd85fd07da022c01380151346079c32f85610cba09ec1338265039207bc19c834704320f2e44d86c311610866229801d002a1cdc0fb88b90112128425388bd04321cec370878d07961b0c4b843cb87960f3446683ab133a0e4c4be48cd931e0e4c4bc48bd92b6134c4a248b9811a2f2c1378bee8e6f23a436188fe84f7101400a80290746007420683bb004e07b439b88ed112223dc47a88b903a209ec04484a1094e23cc47883ab0726330239bc015004e07b439b829511191cde00a802703da101401483a3011a0a544668737189a09bc65c4737852a074c45e8289055e1cdc5f2851717d91cde00e801506a304d4044429581160d420f3c9a31aea17f41f68453011622b44d6896d0af623ec0fb81e711ae0a541a8cd830667091c1248c38852b23ec46b808f004e00540f48289052a08bc49a82ff1aca0c0c1af89c1138a1aac4ab429591ae23ec1a8886506660a521a8c28911ae23ec0ad873706a2255c196829486a3270404783730d560d444e286711a5d1cde47d8335052b08bc49a41e78116099c13283090392079c48c8281059e086c39b873b0dba1b843a4878d052e0a541e5862b0c620eac4e0898313220d2c24d886501be209a4d1cd750bfa155c2a78d7f134622b4013801503da235c0e88d838116360665b824f184d35fe0458027002a099c13281ef06720d1c4ab86c3138135f6132833903dd35ee1d5839319b535ae6b58d730bf635d66ba808d0116007400a80cb1af30fbc0444bf587562fd26bac08d011604e40654d73803a00546b98d751aef04e40444d75881a1014046808b08be032a6b9c08d01160fbc6b8c3ed019535be3e187fb0e6935b612785890b4d35ae04682788f4b1fec3d24be18cca1a7a13dc08b177a093c5f0427984f20b1413d4d6983860842384c7d90e11359e0c9818f02ae0a2c180861105951a46348860d0d193596145866b06091dc614582fe86af0d5c1bc82b51a861dc269fcd3f0f1d358e1b286a09ac312341dc47cf8f9e1dfe3f2877e9abf0b141bf44898c9a1222695c0511a5535763f6875687770e2c1dd4d5b938a1adc4ab4d5985da0812369c0950de61b4c3bf83989aaf1bd43dac7d90f6935561c185170731354e1c18517008a0e623a1c209040e178a36cc6d90e85354602283830732076c3c087318f721cc26a7c4c30c3935361b682ca8e831fdc3a04d4b815e34ce69987409a93131c20c4d478bfa16ea3d3c4870c161e9c3fc87e08f0b1fd43c24d45856a1d1c6a1c7fb0ea535062a283ba8e7f1cfc69fc7f50ddd34f603180ae9a771bbc69cc7f50df504a609482ca9a6f1fd438b4d358e3234ce3fb86fc9a631f443dc86f68e5f1bcc3f2872e88c3118424342058ca608141654d2f86d60c1a181c36b0ce20c0a696c451016d34ae21183a29a5319442ee8d27841a1532692c64b0c9a2c8a0f2c5050a79077e0ef81e50061) (ReplayFast.packedGroup 6 0xbe2014c4c10312051a001c415000610340478c9f011a317c014818919fa13bc482808b187a023c64f816301520f040468c5f0052062467e8385100100a6001808f193e022c61e808d082e09e401486fb06ae058c25f809310661bbc0bd87f5190a1c5c1bbc0cf028d0d5e20b8003011e327c5cd8cd905ea21e41b382fe845f017c04a41438fee1df2054c3790006023462f808f193e022c61e8415081a105c0c48cfd09e61d4405481b5045d02a6001840d082a023c64f808d18be105c0c48cfd09e61d440458c3d045e023c64f808d18be06240c28187037202a447288e9101e0bd416b83770eea1ddc3f687790e1e1ef422940a9811a317c0478c9f030a2e740458c3d173209b4054845505ea33640bd8c8500760d5c0498d3f02850d5e40183570ff9115640983571249050e0a188fe845f1ffc420884b015208e4117814307f634fc04b437986f2000c0468c5f011e327c20a84050116005400e840d04f200a40c48cfd09e61a6c44a827508be080467b80cb08aa02240da886086f3000c0468c5f173a023c64f8b99082a103443d8853030e06140c481b5037233f440d894109e60b5c1bc87750fda1d5c15a81f504da23b41b7827486af0b5c1ab46fb81161bec61e4801882a000c20684ef090a023462f808b187a10dc03183af0f0e1fdc37880930df700fc37d8ce4882f000c0468c5f011630f4400887304de340c014885b19ca00fc20b80c907ba33dc677843100c602b437e87f70de2238c04944178782023462f8417011610340658bf108ba0f54427485b811a317c439826f1a0620041f483c1011a317c20b808b081a032c5f8845d079e213e02d85e319de14ec21b89208df7022c61e803307d22fc2014c003011630f42028029002a21ec4278cf710b633941d0847d0df600ec642485b8052007420683c31a8233ba37dc08f193e022c61e84050052005437d484f880a103441cc5fb08bd1bee1d0816308fa321425f80cf01260a560a381a99a6e1bba030c093072e017e37c876f0f05000e0478c9f011630f40b18183011a317c5ce8b99036606b40d78805109e0b5c00187f70dfa017c21e84311a0633dc14a8909108206a4136885b020e0d5a02fc0ad0162018402f83568007023c64f808b187a1bc438c80930006237a14ac1af035a060c0468c5f082e00a400a801d081a09ac1b6827503ea0834100893d17e203240448cf7078210c405886fb0e061fd43b7879b0f16115c2f585df03520efc677838500c60ebc4718805052a20e249ec08d18be023c64f808b187a00cc02d80ab0dfa1fdc378893182c6024a490c3b1015a24563c487e50dfd242620b840d0bf61792482c48d19dd23fe11c83fa91c7023c64f808b02c630f246fc4bf028d140669d80ac88a7022c04681b5101e047c280807908a6032a3a5c7ed0e951dce07282988ebf1fec3af474982c631a228ec51d0c391b764ba829886eb1d2436e877306e9236e31788c981be230e48c8298916b1034202871291630a0444d483d85060d6c09f883c9137189c44d483d8c920b7c082883c9153123427748a3827206f244dc64905a625e244cc36f0bc5224631d899c911b0ba4417c36506fd1fae0128015079b04c407a41e7842e0ad46a187348303079c36481810fd620bc36289530cca022c0138015079a230c2d8826704ca1a1c4cc852f03dd20f60c582b51aba1ca2417c6af105d06060dd81808fd706040f381bb12b51d4e35d88688ea30dac3a946e38dc61d4214cc28105311a7632886650d391f76144833d05c218fc156468d8c921a3239cc7dd0e711d4e0478307851619c4183468d8fce196a18cc08b04ce022c01380150b5e07bc13041818632079c36286bb0d5e1a343a981811146237c1a089a28ea722c444688a906821b962d8869083031a341b281e70d760c64324808f05ba060446d88911056225447f81f70fd620f444c811f0e161b943a982b506b224e4145832f05fd2266047827f05020a0c4c1893906720bfa41ec08d011601e403d897108ba032a3f5c107020a26540d4888683031a340f386c50632023c0458027002a19943f588d306822ccc3488d5b0d16060449885b50c7e21840f7899f122a0c540e98c288fd71a341b286510cca1a7c0f386570fd612bc31e85f70d0d1fae34683650ca2199434f831903ce0234045801d002a1fac31e84970d0e02242fc80ca8fd71fac2fb86908fd726441a088c909aa20f2346c1e70d921abc36283190cae256c461895312be16c4332868d0d0e0d2c31e84af035206f218cc1e706321abc3f5882f8d92257a3f5c3190799140e3f687ea879b079c4ad8243011e1b14364895311360f34484897d06120c4c6b28924879b0b7433286510c92105420682890c7e1a1c2cb85ad079a252c311865b0fd21b743df851b0a06141430e894f0baa1a7c34e8371091613ba18cc1e7105e263c18c83091316228c196889891471aec35789c89133224435d8939112a08bc47f4895811a319a448c6c50d7626e2417c1e706320c241218027002a0d0c19e833103d22244417889912fa2412417c015004a03d445186af105e248406f81cf1129228e357886c913319441b286650d3e25f436288e312292256047808b18c6058c608489183ce0c6419886c50d5e22d41b2866511210c66121808f0116009c00a8b330d8a1aec35789bd127a)) (q (ReplayFast.packedGroup 6 0x187209bc4bf029504a609b81289aff1e143bd4d7b807e0f144b881d10731358e025847d1ac535e631e868a9aeb033c0af81468e031c7438080ac9ae702cc699823c9adf166c26c4d6b8a8a0eda6b3c77b097e1d626a4c44d1a91358e1f483a09ac312341db4d5d8dfa02ba6adc58903821b6c22a4d598b121e3a4dcc9b90731350e3c283ae8a4308f43a28454838b07142904d4182e2267a69fc26f047934f62f484f10a7634b624283b49a5712e422a4149897e0522693c169007602623f6c055074d14de0b887ec8a4b149429b861c9a4b11cc1cd412f80a604ba684c4bf11d1323629d86930b99267e06a8152931f00cc04949758b121d6243cc44910db15142f147fb80b602b2290c5210ff3150428747f780b609bc05747f580b602ba3f6c0d501ed1f961148088860319c41b5830080530624014800701591f8e2a283ba8fc3016c3778d39015d002605780090479066e023819a8fab023c6b346d3807e1b4a14ac03b05291efe215898e8f7710ac4ba47b98706267a099c04702651eb622688788efb192c3be4779888e35820f2c64b03c914fe325853e8a7b192c29e439787060e5a1cdc38307350e561c1839487330e0c1cc44878c9a121a230c64d08c1196632486588cb7192432d43b5870a0ed21d9c38507650ec61c283b0852f0a0414b429b85020a6a1d7c385075d1dbe145886c8e7b1de439e47158ef21c523aac7ed0ea91b6e3b786da8e8b1dbc3a247338ede1cca390c76f0e411c0e3b787028f1f1fdc3c746cf8fee1b3a3d1c7bb0f591e5e3fc87e08f2b1fe43df47618ff21d82392c7fb0e491db63dc876c8da31f9436847898fca1e22231c7f508c51d663fa87588d9b1fd436647938fea1f52305c7e30c15118e3d1846287f71e541fd47918f260fea3c7c79107f51d6e3cb83fa8eb31e3c1fd42b58eb60ad23abc75905691d563ab82b48dab1d5415a40118daa0042367c6cf00211b6e36d80108daf1b5c00846d18da20042366c6cd002131a621b8d3c98c7012c1d146fb87121bea3a9c08b0ea52f863288be089eb0e2427a4c298ca2358a0aac08f02a90546047815082af023c0ab4159811e05621dfc38b077d0ede1c583b69667023469640b7811a02da182c28b06091a9632886a48d3f194434f4153811e054a235c38d08d5028e04580a287430e241d046a38ca21a8a06dc28f01b50ab614482ac9393194c693454d8ca615321dec38b07790ee61c583b88a1f0e3c287439f87120e7a1d3c389074d0e961c483a487470e241d141c7851a071a24ac655092927063248d24937b0e24695429582ba033c14a8098825f0b2c09782a101e926e60a186e89367112420c49a9888e22a23edc7b90fb514b628f852d0c391dde2c4824f0eed1bc63fb86f09347014c0f641e780c60e1437486fd0f0e01f403f80ad015e0ebc083835d03ee079a4cfc03f04aa145c36946f18de226724ccc067133126761278094933301a416541e7900601f416d81e6932b14442d549919ade085a4c1c3c3007e260c22b498f8066263a376c76f0dd9263e4c189749317121408984ac93071e744bcc925012525d61e3845692e30174401495f87da12ca0f9c227059507ae0f9801903d508ae11582ca8ebb0ad43bc875c92b7290c0dc8ade8e331fdc38c4953805603ea4a7c4b50afe35642ba494b8afe15f4283854c9283012411481f2927b0e2420d83a092731ba4492c7f70de124861c480570745247633d8d0886070a2c181490992c21abc4ac49058cde1a8247fc53103dd23ce232861c8fc31f8430547cd804207b2395c7bb0e551c163e687f70f39020e3fb87048103020c000808091db03b4383c7e50e0d23a6067814a8f531fb43d448e5840209da180c28b0601238e20c88df8b26164430e48ad805a106243dc11301ed21e634d84f290e720dc0d9885090db19ac1804869871e18723b4c7f70ed1219614881dc90c30ba41bf47d988da13623b5c7d90ed51be63b786f890b7058404b47b38fee1eca427c3890846014429883a2905700cc415484b80660252415c3f30ffd206e32a865109ed204e20083fd101f195432884ec86ef05741bb4803806601fa38ec7d90e3920060e482648fff1ef404a47fd8d02095c0b685a71a62025a3e8c28f051a00c23decd310b4d1e660ce84ee80c300fc030419b8266088c1654133845604cc0444197832e066c165477d83f207923bbc03b013234c42d247758f721f423a9c423014513d602b83a489e313d420484f08ea3102c20984ee8e2f17642e984188e1f19441b588f28d43194435046fb80960fa41d240ef851203bc17282ac85ff0a2c17f44558f320fea229c1430f390de637c876f0f410bfe1b482fe8303022c0c0837908a605940b18c2e88a7023c045845286f306040dc800310d211541bc840d85d620ba0c0c1b900061034434875310ca1afc430856f0301103637d800306f60df420a81b30376023c206870f0ca2135427d84d7130e20ac4438939027e2d7464c88ad09de0b2c24c81f5107a2702387c6fb09ae103420a81b309e6023c4438939139204fc2718c988df7000c20a81b9036606ec00a840d004a1d4419684f301ea1bec434882b123a13ec06f8c7e8df7000c26b83788dd71f9437544558ea62192229cc9102da307220bc7f70f990de6354886c86af15bc25942f9850604fc17c40a98506) (q (ReplayFast.packedGroup 6 0xe2c1e887789d3701c471bc38b0ef137561688e3682430424230411982420ac408c454980ea1522039c0731ba93a6621183a09d2f00a43774e95887e110424a4e938fe6196a748c3c900b610c437786f31a721bac05780ad00fe3a0c082835d03ee3a3e16d88cc9d1b05840144e8b826a12d2742c3d51d093a2602e83c500f93a1e21a83ae92a7014c4a981f09d0b12342554e79813e099a6b5ce1f053526ce1c589b295bf11246b54add8cb61e543f448ad915a055a56bc05301f62b5601581ee959f10dc72947fb83121fea566c25101310e9e2928057074d0c86067803b1cf2052a188c31115be2b541858adc86230c4456b8317159d0c4618883211599226e1408315113526e601c89b91d070f2401c807c9d0300fc04a4e7f886202ba704ce090cb100a669b8d39087600a273ec05b00c62f126e0c03f1b8139ee08580309cf31c7437a80989ccb39946174cad84ae09546564e7799aa094465b46e380b602aa305c6e30c1539d6023804d019502ce0318437016539ce5408a5d062e299a520c43108ad28fe5208a3f0b3e290a6ffc6271bfd39c601f822f072d39be21584569cdb104c2048e6b8ca619442ef4e6980c6016c5f34e6780b601fa732c253184d398e02980f49cc3034c07a46d387061b4a20ac40f082a0b0c03b87d09cbf28b450f8317144139764cc80889cb71bbc04a4e598b0610bc3ac450180b6140272bc18309dd395603183b08f7b1ef404c4e5380c60eba6bac4c7032a13ba6adcd0901da0c5c26c47978d0213622c3c4bf1ae916162c4824088e300ec6ad418780ba0eba0c2c039070612fc3ce879b0f3e050c3c78d390dd60e5c2c28587015a01f403f847108de1e5c0c2818705b607dc36a4e5182c6393e01f80929c9b0e0c01f847302d2024c37786f30dea1d643bf87b51ade0e6a08ec29b11ee0472725c1f9043517062b081ec8b7316e420185c08c0b041c168811b0e161c343d288f5090e181414c4e49898e0552103c0310fa2081c1654d4d820a047a334c6170c2208346a646678cce19a420c4e47802600840f84e4587060f243694e438c4e196a720c36f0bb62f8271fc5d50d4538f638b869e9c77106c6314e39820a38de072811a9c6b1c9438547a18862115c3d080ae9c6719943504e318bfa383620e845e898306242608e0d0159388e37989250efe355471183989c5f00f4716c255012938ae12180989c53018c0564e2784de1bf46344e258a7a18242434e2380ba1ba43c3807d00fe0ec416d89908977017425c84ba9c430a5c10b8e1f8e721d326facdf5133d387620985ba825704ec09582ca9c3705c40ca899e9b7b131c6de4d95848e07046ca4e198da21bca70ac5291b0d356e0b48092832306442638e148f431c0c3d047d3819e12fc6ad47338e661f4a70bc6ed0f41075e0e081d69c2b113c2774417882e1692698c0330b4a34c404a437986f20252709c4bf0f1d36160ce8d8491c70e2c4714e11803e0222707c58d0bc9383638184549b17362c0a54db5886a36d2705c6ed00fd38263ae87f29c0f131420c4e05808a145c1cd487b80c610dc05647898f121e423d3c491077112f601c839710f601f225dc4bd097600e41e283af00fa041c3d3487b88da21ea3d3c39707320ebc1d884710a0a1e9a6cfcd9f0831366e1f58d9a9bbf0f9c6ef48e38892238a701c5890479373e0ab8dcf02a53806035838b07ba1de26f9c06b1be537fe16986589bfb09bc6344dfb87b61f8a6fcc0711b1f0e2c6c74df78ce20dac34f4df586d2055a6cccd4b1a7d14ce0218d988a47148c299861c9a6734fc6998c688a1b1c740084209841214340e34df387be1f8a115c223045510e621c875885cb0b941564df1872625326f7c27104e60b2a6f6c1a5034e0b2a6f5c44f083137a63748925131d379e1d083a30a3e360a6f2c3b1076610cc243406f80da01bc165499183f226443be4de38c72197c1554de180aa10846efc47d0741377601081ee9a93237c6a44ddb8bca153c2f44dd99a6602c26ebc18301590d4602383509bab01d41654dd3891611aa69dc0ad1a76024a6e8c58d1a93023c6a44dcf86d21dba6e6c05b00f937066e08092933b00fc4ce47e388921f8a6e5c6d90dad3726212825d009e028a6e3c05f1a4915262a483bc9b530e0c6d44d9b8842366a0f0c08f01aa03d40f080309b8b03d432280f69b870d841bf4dc180be0e626dfc0f501ee19141554dbd832a054a6ddc3b104d614ec2f14db9848e34fe2c581c11a7d2196236839310ca03e26dbc389084210626dac58b0f1d36ce21d87f49b5f10846d7486d8b1a11242fb886c9b6300ac0f64daf8a6a24824d1c9a30559245624283ae81ff0ec448a8c6881f303fc00b80f89b5b017401986ef0de61e14375877f076225c41cc83970c5b14140fc853d0c5a1f143ca851a9b570d9c3b74da982d211cc0304da78dfa1bfc49281430dd635ee6bd884a9b4b091c6d1c84b1b431bbc69c87f688cf119c6cfc4c50c393676492809880131bdc37786d91a7200226cdc52918c5366623983969b2b1b346ca4d978a520f9c4de4d958dde02626c9c0330fee34ec04c451d8a4e14726c8c36f0d3d363e1ed87788fef10f43fb47c787fa102c2dd47578f8e1d5a6c6c47d074d362e38e83fa9b130e0c02e83c50db61e0c1cb4d878b1a17dc2dd4d85889e13ca6c1c47508f6) (ReplayFast.packedGroup 6 0x66c5aa813716b52d5670d84f9170d2d4e33589629697006c01781e89673113c05b4205807e0f0c1028e6e82c3092c0b04b3584ae3ab208ec2d102392cc601e8d94898310ec2604b2d87ce379a595c0391b112ca61378dd895bf058c75949b9879226e2190c15d064126b61688e38829710dc729400f897e052a006c00f0019216e311865a88c7095c42d4415858210521c3c38708c5268e0218d2491db10dc72a47e38c4e3aba396c0551bbd1bfe1698e428923130c6e9445382be34221eec44f034e0dbc05b43bd867626b2155c33d1d950a1e0288e98838b16440e24285881616f2120c58b048109fe4d181ea840b114c1cc41e186c209f20c7c7cb0b5101860c780c900c1063e0c7819b91da2d320c7cb7f00c22cd409b8b7b04fe2d6c03583dd06a20e2c09a804701aa05c46e281e101ea04cc1558151033612440c78110833701ac099819b040a19541de42318da21bfa030c061172600fc1c18287050a2cb402d86d10dfe1fda0ecc3d5087e38c2030c1d9019201820ecc13711da018401f8383050e0a140ec8063086e1b343688e190dde1bfc04a8c691c52060c11883c1078a2cac5948d41080220e2118c28507060a1c366877b0db60e5c267823108a907660308443007e0e0c143828507da0764598805b0d9a1bbc04a8e31049e2eca0ecc06107da1f8c56f88ed088600fc1c1828704fe0a1400f801300b21b3470c872d02b6076403985fb0a8a2264201845e83b30a1414085fb0a8a197c2ba857d0a22084c176822705c6076407a8b4a95bf195456f419382e2064c76c835f0379018609b8b7f16722cd40308df316c101865bf8b35167223b40308df316a52cd601f8383050e0a1403183c30d9a38643bd84d5072d01865bf8061166a016403187e316f52cd6218803f07060a1c14286cd0da21bbc37f8b3501292ce65bf8b55026e23b45948b3916552d5601f8383050e0a1402d86cd1c321dec26a8ea696732dfc030803f07060a1c1428b550d9a2ce472d4b5580b2018c02d87e316612ce62188383050e0a1436886ff166b02bc05681831a8212dc1188790826f058c72881a9026d01860308b3502da058c0b483c1007e0e0c5aa8b39050e0a143bd86cd00c613e47858f0701aa0f745d18f0117612d560308b3502da058c0b4815b07822d545b18ba7025a011c06a8f0901ea11b41518e71048e2daa59ac3c1007e0e0c1438285166a1b343bd8b3989aa3a9259ac06300b60f6c59840618706018470c8e4f11da016c3778b35165234dc27c81371672386c59540619e0a0f041c180611c9e23b423686ef1a6e04dc7838f091e170f745a94f09808e04b429b4f0787ba2d8209bc287050604da782c38300c638661438285007e386472748999132177a781c77b073123b601f8287050211c423988ec9d6b014c75a4dc7807e371c23848ed82d223b43794e3b870601823a9c0510ea50f961f28e3a9d07017474142fb88560f1c750415182ea0bec0c981509e030654263817502a51ede3db86f908e13bfe29d8d2d09dd017e02f8d269dfb04a40444efb887609ac3fa4ef9891a0f6c56f4ef780e237ea434c38d10d120e622188389deb09742df4ef387ce213a382c7050f7535861f089bc991b111c2468d61191a13c2778c0710ef13bbe1f1853112413bb61c284b908661d626c6c0551b19386e2638e1a9dd310841f18ee89dd712e426c4ee98a520e8a773c529073d3b96299811a9ca70f147294ee3891a12b2770c43b01593b7e02680a29c17382c3c14edd8e02161a6d5c4b90871179e19b8daa8bc3179c20585e09db710940514d8b85ea162c6c54ed981aa054276bc48f09dd0b9631782988243138409040f18c8a03c41724ed5894e03d2769c10702353b4663281631825087603d821c8daf1cc436b4ecf83ee085a766c62b05313b2e1708ec98c7e0aaa3a5c74b05313b1e33180a89c5b0d1c348436786ce1792280c501131d1f4e02087d29bb310f46ec8d3e8e5f00fc716805f1c09076e39781da9d6712fc75981a9012d37a6019805b1bd201fa10cc07b0431367637e80331b393b161eb87e29d8722f408f4dbb85ce0ab23b5c4371b7505860b082f501320ca43b586f4935b191407989ac9d83093c04c498789aa135c4c34ebf8efe1e42068c0d1020a051a75ec07100611fee21d87fa9d73013c75c4ebb882217a275cc25901453ade2238d609d1f1fd40fb805b015a00cc03e810506ba3a3a077c63901dd341e1b2844f0d453106620824b1a0d1f3600987cc87b310fc1ec806b07751cfe1238db90e7e349a70bc3c70f76385c4b8471f848e02521fbc6fd07eb2494238400d87ea00341fb814b05ea1c7c36c824082970bd40b2814a81b303640c781529d6b0a8c0f44eb382c6051a70ec4011c393ac602583a49d5f0b4c14d4ead8d02160c3de4eab85060d6c3ae48ad86821a4217ec08f09960bf44564ea3886e3a8a4c5c6f30dd61bbc3c2805d086a01f44c583ae9243106c4904ea98a56109412e8d869b77018c69c87851b7602ba6aac589049a0bd41fd875b0e3a1b640a5800b0b0935460228d550f021b643ba8517038209242c48d510b0a16a414882f30cee0d4a382c7050b493a9e01c83c9072d3a9601f8396879f106c1e7839e9d471e1469c80631ca602b42428e569d4301741d845b98a5616e274fc0731d3b197c09584b28ef3)))) (q (q (ReplayFast.packedGroup 6 0x14c41f3857e9c470f9c2bc4b31819e2cc22d1c42107ce3b9a120c4bf05ea11543a2824082ef03540bb42dd8cf6168a10bc2dd042d385e1c4804b0fa12b3601e8acc985709241278c2a9c0722fc0e988ce8483070412041db82ce0a4c0ed80989bcf1dfc1cd49678caa12ba45cc16d12cd184630888b884170a8c029820a994705b40b18ca29a4b0d1407d420b87320e5c288846d1a49081e103820b05952f4627f8bd09bbf058c0144c07887e301a466c2db00b61fd405681f711993716319868a9b6303540b881569b5b0f6c77147d58faa054a6cfc3ed088238c22e2c5c51c511eae69c87850f551cf62c5873c922b245425648a9887e22a2466c10506ba23323d5cd690f5523b627f8cd88f5723b4567887b18d207f40f287ab024136561b285e48e7b00fc39e4d8985120a340f44c759b5231d26b4cc690b8e23b2603c3d708bd2ffe5ff8d19078a301a5ffc3c307922ffa097c171025d1e7e33e879e9acf2eb41e28b368f9f145c3e743b18762349a65bc1951351302e2c184fc976310ec3ac4b7b8cf61e7a5b1c9a9033e01ca5aac7b509b12cd60cf84ee9373359c29945a38b0617b42d149918cfa16aa2f0c6510bc120ae151882a825f0354097482b9bbe3ad23edc5ed0b061f6a3efc5171762354a3edc67d02ce1ef23cfc5ed1ad11e6e0b380988f2f1bdc3ba8d6c89a3134404c473d887a0026137800901291bc60b68b348da7060c4d4464782f60a8c6ef45dd8afe15f428385388b9b0a8c5aa423d8cba0aa423f8646837f05740494081810233cc3cd824f010206fc679879b007e0e0c04a86ef1dee37e467a8e0319e106fe0408cf30f36093c0408cf30f3606fc65987b9017a2d8a0dfc79b007e0254379877f0dd602046798ce70dde2e145c080910722023405e8b6317d208f467a8e23037e11440e28433003e004c0118cf1084e367c02f8c7c847b2dfc5c185dc837f1e6c0408cf319ce02f45b18be900ba00fc04a86f30dd61bdc36c8e2307e610cc6788e5504d608f402f81bf0b9918b609a87e48b9b173463e460b88e612e43cb45f586be0cc43b745dd8b0610d46f34477896a11dc24a45cd80a602443698b7b10050bc632f82f089fb05a433d87bc89bb0f144b8442f868206f21d8c6f30efe268a102c60b052d02063cd803f070602041e083c9078602f45f38bed00e2112c1dd8e371dee14ec5f58bef1816093c2c185ef012a1bdc37787db1cb213742e641a5853a0bc2040c79b017a02040d285ef0be636c468183b1049e08121d8c5f31dee3712102c03f012a17cc2f78e231dee33ba0d2c79b017a0204102824f034a39c4269882a840b1e6c05e8081040a093c77b8bef085e0692102c0bd0f3602043788be681030204214842f085610b467f85dd19d502065f68081040a33ac77b8d94840b02046ca808100ba00fc04885c3040a0ec41cc89b90ef61e0c3c286ed05f6061c4b8810705b607e427e8333042d13f639a873d0f861e943ef853d0bea182427e84868763170c31683b10de636b437581d112e118b63bd87830f0a1bb417d89711d060b6c0e8899087633a9401f84d5012508162e1805d007e025473886ef0de61e14375877f0732394c1d84081807e02441028cff085e115c0d2879d0f3e090c49281430dd6024c75283990a2232dc2368da902da32040408cd4840b170c1028d888bbb177467c4205885608147378e17034a07443164cb7866632da378c03f1cde1bc43ce4d959b2a33fa74cce6d10351e6e05c879a9cb705e407a479b8f3630d272ac44f033a02da5bdc21316f5367e09884911b3e11fc15480fa9ca713f4680479b81721e6a5d1c6550ca213c214fc29f05e11e6e3cd83c91ca51e6e61c8e530f3610a4217842b085a30ec6198c370bbb01c42ee479b974613e461b8e551876115c1c1879d0f36050c5d98533183a386c6094e558b8600e422b879d0f361e7c0a187850dd63bdc75383991c5230ca729c0bd177d390e0988e3982f60a8c07c4e2980ba0ec22eec48d033a13c41df85dd016d0ec601c83b100fd118632f82ca8763061c1d88e83020e118270cc64f09651f3e1cc87cf0b51380e2c18daa9bcf0e0c3c284bb0eb12d860bf82a316c2377e0158e629bb3160c21a87588d470d94351449188ee12426cfc8df1b3d374e2f78cfa9b8b10ac677467389161872182c673060936c62f98bf09b2b17c46804d899dee33aa316c05d085600e43ce879b0f3e050c3c286eb1d4e0e64750862d00fd124606b849088c311843d5877c981701c4217842d1b1e302a6b4c5830b4d355634b8674872b14441ca4d2581fa00ac0f84d098f861a32652c34503dd1f9602483ef0fc92ece25f8e5897631e043ba85aa8e831d04701470985120a340f742258e1203aa10fc225043e0b2a5d3c62b02392dee2888b7a974717cc61e435187de0d420bbc17702ad2dee0f681ef0546099a092c3ef1df9044609280d302212dae25f81651aa91cce2c481d70e6616a25b1cbe9078a339a599c273034e2cca5b0c2591d6907ce11081f296b7151c6b44b5581aa05dc7314b45809209924a9c0171b6110e6144828d03e10de60b681631949017e02f8532834b00fc1bc8456824f01b40d2848f01a6049c088428587fa0a120f5c435030d0206151895303d6044c1098080833712e42c58438826f0a3c145815680c301845a280c116fe) (q (ReplayFast.packedGroup 6 0x108c22681dc8853010c1f38ce481d3110422f4043808633f407480f189f233da074c0e9018e30f2021c0f1008604560638cf68087010c075c3c901d62fc2021c4db022a010c5f843f588821e4c69c83c519de3a6c71b8ef91c62301c62f80591a0634042f58583087a375c6464115818603c60748c3c808714cc3c186ed0ef634dc69c804307062e745cc80b918be399c02d8dcd086239fc056811505b60d740fb87550e52062c25f815f11d208e44dc40e9812236a41e080e917e20fd40648cf701d70f0c07540e9987a2e6c5cf8da91b8e0f141e4851119de33dc21f8e311a02145c65d80c118be102c67e80e91c6e123475b845f0026008403a85430ab6155c0f784ab096603c41528466881712e421d8e4c87eb33f41c3c4f904e7032467b41a784aa379a094c7ab0ddd01966cd804b07ce0e240018c631ac610641d085110a6232142148441089a113c65d85ff008201941098d011c0233bc1c28d030b06317c12481c104de1ccc266852080cb380402583e717362e7c092806502520aec72e849b09e1068e205841309e501960928e0119de019468184351b3634041f381a70816100c2098c631ac614c46428cbb09e60ae4162838517362e7c6f681a318be327c03187d2834f012c5cd8003173e069c2048205880207720d3c2c5024a38040328d9b00960f9c1c48003034e318c20c83a10a3e11042a685ff0afa12640cf84f0834f04940328d0307fa069c1b684f2834f3804677820518be069c59c42059b360814680412580ca340c7008cef1b3634040258b9b173e04941b8836f0d322ce45968c5f040b108c61e826f0641049670080651b36012c1f38b9b00062e7c34f866f0cda049413981298252252c32f8e5c824b0e242ff845908361062032ce0119de366c680804b07ce2e6c0018b9f089a076c0ee841b0846081467b8c3d0d2e1a6c21582950dde34e43c283870252049472e802100b2019432f8c5f18d209ac25a80ed073a360c2ea850e870f2e7c5cd8273857604e472e4205883633dc2118c3d084234042018401089a09cc6ed82051b1a1e1c1fa8c8484e7012c2268e0119de2e6c5cf826b0642317c032827304e2049405a822b091e13da190cc690dfa249414ac4711c5e32147378cba840b3804677842b089a0fbc2f285e90aae14ec05e813918be12cc0318d2c83bb0e247038b2c83b7100c7a040ed889a012c1f785e50bc61a5c34d853b0a8e15041da81291b06121425883a481d7380467740e98802106c20e8ce501d2327c0ca80c91eaa2fc402f83c5135233ba074c41b19ca10746808b9d1732093c06784bf08e605a401d840107fa349c6f38321052a1bbc37986f50a2a145c28981830e0e1ed427780eb01da1364242831705a219e41c382048017340425c803b012233643488f310d02349c37b86f30dea1dd439887070f6a182c26c8ce508da0f8449e839f1e76015c2888bf1197609a40ed829315c2002c0ee807b01d1132626584c90a593d5e0618c3c9dbf109412f8ede9eab093c6804ec985c63b226c0c1e31bc52bce192831b15e50cce1998d809ea70c34191831f15f937d66568c2e847b14bc11e4b5b84422d6a6dac3851b69377606a8df48c6318c46ee4e99889a3a62088c0670221079e21b81e69a7b113469e4865808a21926a1cd430ddd3d4633684189e9f1bbc7274f4d8a7617ec2f14f4b8876334a7a4c4790a590f461e8813108fa3b8a283c401098a0e8428383a29e8f0154098847d0a6d3d162708cd281ff17942ef826b0a7603fa7a1c3851bb1213e1f5884e9e83164c5964f3f84ba16ea79ec89904e93cee631804b0a220e842d4846d1e0d3ce61e2876a9e6f19ec66c41bf80aa06fa79ac3e310710f5e1eb88389e67093c0044f3184ae340273bcc9319be06246294ca5994a07b26c8c5db1b2125b631d896d0a7132b66568e769e5f3cac6704f2d85d2370a6f3c03f1bce0262795c255195d06fe1f081be9a6b06242c38d3510f501fe03f8f29919a37320dfc47d127906a601d8377035206fa283c5071b053c9e04080ca9ad300fc1c184bf1ad1290637e87870f3a29026b4c7590dde24c2520cd69148106860d084f29e4b04c47714f2382c6263a790c03301312ce60328b388fc7037c3f14e1f852e387c10d4ddd85a2039414d4251999a09446574c1f80a60a8c0f84c15982a057c60f458f8b1e143a3a0c7410df911a6127873c821701246ee808881b711a408580da9dc3016c77044678256067c23389a8889701c422583ba9e3f1c640a3409b8a56026a78ec17d1b9125e6144828f079905760ae89789e1f131c145828f1e1d026e146828904ba372404d81f09e3713fc5cd4e5b85120a3c0268e5a9e330a34144805303dd3c5e77b827510f13af6046828d051e0e2c75e4f1585a23b0a789c6ef00522e22788c3e71b5d3c3e0ca81589e1b091c5b44f0b884214a42db494184b614ac4a04f09922e0c2c4994f0787f21362782c08b071201443e84efd88fa0a1a773cd590df93b66125873c896315442584db98dee1b646dc4ecb924a050c3768d7a9d6b11b42d1478d87921e32759c5f70d3d3abe12f8eda9d5b093c3ff4e83802e0562321c6430c391dde28887768e0b160c3824e6f8a623632382c5ef0e09363602a847d07ce0e9229ac53508423632120c2450b1609026f3cde70de5396633d8d6c9ca7) (ReplayFast.packedGroup 6 0x1f60078cfd0882000c6728c3d001632145cd8b9f006a01f46778e01091a0f545f883b901061bbc0988ee3096611b471d83f50802197c5b1407d81a6317c61e80350006339401f8093001632140078cfd024e1244379877f0dd61bbc3c28441187a000c672803f17362e7c6cf83ed017e34045f8805d078a200c03e87b907320e5c1098113197614442368ad7095a262c15082a9090a340c6f788df1e9a0eca069c00f19fa000c67280830dde10dc22083830016321470d8c9f097e1d642c080d31a023d0c68185fb01923ce45f840d3801e367c67e4083987a00d40018e4f19c9010e0cc819f043d00d60078cfd001632140b18e1b193d000e61e800f19fa002c6428b9b00062e7c1c48055006a33bc1c2804318be10dc041844108360f8c7778ee9127a0e8c65d8d0108f2120401e82550a5a1314333841904ca160446f81c11a0609e469f826f0db2148456586f709a1020e01a8cef187a010c62f8cf701062fc46cd8d0107d6002c642812d001e33f470d8c9f00c610dc1c28b9b173e11f43968d8d052a0c8420186ef096a09ac3c28bb30ac203b46814083801632140078cfd1c36327c0b18063086e2e745cc80331e460f1c6f486ef0de634e437588cd00f9010e677800f19fa002c6428b9b173e113c0218cf7092211f42d1872d1b1a14b468084010a2214c465d8255017a06745f884f30e0a1a5c6814043801606fc64240358016321400783d119f9003e0788035001632140df8ce5001e33bc0648bf10072031c61e81310086340425c843b010624c44258c9f04ae095466c85cd1975020e1c186ef1a721d643fa85810b0609ac68185fb10f1010e00781d919dd003e25c800f187a031c02187870dfa33dc0418bf1001e3d5a041c00f187a10cc1e3818709c202e47708c5e8087002c642800f187a013421983850e32050c0218ce502f2031c05c8cf718be018c3c780c317e200e4753813108da14dc07b8c9f019a06240a6823b0d9d010e1f3800f187a002c642804300cb3bf467240438286003c61e8115001632140078c3d009a0ea426d81790262030c5f88ea708da03dc06b80d3092a12b2007c4f919ee002c64281bf19ca04c400786ef0dce1dec7278e5102da327c66c85cd197635ec0648bf0801f13e467b800b190a04c40df8ce51a721e14776800f006b030462f400f8b0210cc26d800b190a21ec6348183031209ac64f81931a82102448280c917e20f14750853b0b9217a4681400b801e30f40218ce50016012c5cd8b9f006a327c1f480bd18be032467b823508e21bbc3c2808319fa3804263819519de018c0328eb107460ff42108d751dae13cc2428499076a049429d822b0aea1eb42ff4065806a327c0418cfd032a010c6728b9b173e06440328509034619b46c14065808633940c8839d006a327c0418cfd032a131c032800a8323002c0418cfd006a327c0ca84c7008633941f4813900960e8425a83fd0ad204942794083870e002a01ac00b04e6002c0218ce5017a317c1f484bf001e30f401d823508e206a4377808319de0e140318190801f030c005c42917e2010c672800f0182317c02d803519de031c61e816908e21bbc69c8d37060612ac00583771dc2327c2638cfc801710a40608c5f17e2060c0418c9f06d633f477d8429008633940608c5f17e212ac258804319ca106c0608c5f0106327c265818306d633f420980c7187a301c2f5843f17362e7c2fc8d0100160f3c6c1854b077617a400f815112090f3e0218ce50eee0f3a255c41b180e10fc1c48b9b00062e7c20c84b10b2616442e88d8309560eea258c7f71a050dae26389a886070fc425b84b9015a1b4c67e403597e2010c672800f083610a40608c5f00b600d41c48b9b00062e7c1c28437018e30f423886ef1a7202b40c18191193e0c0c25b84b919fa1104279841908be19b471e8b2d06d63a0a181c429001e010c672841b070a031c61e84710dde0c0c23688390b46340c6ec8d00860710a4007804319ca030462f8385018e30f423886ef086e1d642c086f50f6a05a426c8677070a106c41c8d031bb234042fe8f0a832334dc25f80cf0961003e67b830317e21324677805d19ee0f1c2148235001e133462f80b9032230f424281691a86263a266c42919ee08d400784c717e2132467783c7099a30f40b4898f0dde24947518a41089a340a266c42917e2010c672838917362e7c2118287137a05cc23d84750a221d4c6a482431a061c142948d00899310a467b8235001e03c467e842d898e32da1fdc4c911c508d62158431085a33bc62f8e9b19f9003e64f842917e203c467e800f1d361334677400f81e233f40078c9f19ee10a45f8804319ca2e6c0018b9f18be08d467780cb137a1d4c288824307f6119c68143fb8e0a365c680400f993e33dc214800f19de08d462f8e9b060713e467e423588522fc402d84311dba020e0218ce517362e7c0c1818919fa38dc4d48eb70026141a007cc9f09ee327c5f88cf718be34d467e842b00ba0f1c1c280cf02be12fc214803500863394065809f035a0a1c0be846d19b2003c2428acf0f0e1ecc04187191ab5003e66c8c9f019e12fc2148bf1006a13c4181800f05ea1c6c38e8ad90da208d41fd44f799ee10ac5f884cd80ba0e1406784bf006a02e461e8f230dde34dc258c6cd0eb208ec22944ab802624f2233c05103b6))) (q (ReplayFast.packedGroup 6 0x212a28acb8f0b1209245bb8517007a025424dc6f70eea16a41ddc67b0005019624d8b8f00ca090c28a8b69049e09345a08029009e0eec2b28d888a2b126c5c7824900c9112e1f083a2882f1f8442540658a2a144c032844b082e02ec5a0444b8b162e5220bc0650a2602fc20b85130bd62cbc2fe8d31171d105e28984170bfa2e3a20bc0650a2602fc28980030a2217ac5978033082e14845b4851716ee106c1f183a300aa112a290cf19089713f45a74417965e144c03282c1056e084c2ad8571045a112c4908b7d16ee0f66019854b01290196289851500ca2e545a3849b07b22cbc20b85211b462d02290c511171e14845b485171ac22dda20bcb4707b22cbc02d8515172a126c5c78583087a17ac21c80af082e1bf21ecc515087214545ca849b171e160c5a3843d00ca144c2f585a316fa0f6429d854f0b9e150c1f287d716d22ddc28b85988b472e3c2c185a316ee17143e585a50a22145c2a18b688b8b0e14145828f1a72376405984b70306056425f8b5c8b47018c5c7843d07ca14446ae85998b06105a24dc5fd0a250e8624d83a08b2b07e470f4439972a09bc5a340658a2a01945ca43bb809e096421c40658a2a144c2ad85650ae217f42cc8eef0512168c21f83bb003a391c5bb838300ca09642be4065971e160c5a3843d0006144c28a86190c2e2dc422d879f0f961d6425b859500c9168e28a85130aca15c42cc82291dde0b0415f827d05820b0c03b828f168e2ddc5be8b2f0afa0f14137808b11de077c563459985820adc11683e5018a2e542becb4716ee1cf45a0454b927213722a4c5b10d4e25722a1c0490e11148602787088a2b17ec289cb810a1713fc00144eb87862df2086c4eb06e204343508615092914261ae810511e105160a285848a0f139448244f98bc61a7a27bcbbf02d22f32268c24f186108be01f822f073513361c683890905132e33a886887730ee43108a76899319bc6a744b19842057c60b44ab987a19ec61c4479821213840c587290e4e1ea43b084870c0e0be213bc47904ed12060af8c1c88f3135426b8b1c88cf028c199423b8476135c26a8ae288af0ffc20885be8863332c27f8cc685f30d6c17c442990a6215401843f5880e3aea1e8c36b01d10f3e21087ec877318943148a86876733445f983c71a090e7621285b6870f33440b5816518d50dde18e832086d70ff420084f286431aec66c4241848205a445c424184823052181c43d0b063cca172c64f0ca615ea154c52b0afd0a5633f891d19a909de53784d314e509ce1268c3e848309040b58165181d09060b388b88477290c2698a3c846b00e421d8de91b52024c37986eb0dde34e474741d78116119a0c3c1c10dae075a0aec5db04ed00a601480c9032100a60c880c10052333c0ae8234805308ec6178029199a06fc63b84710dde1e1469c83e117c60304628805b083600cc21b887b18d220e466b818719a63bb42e484e10769061e77783e1083611046cf845f19aa37d42f58c0b19b100a65f1823b185e03040148c91030e11c463b8e1b046908ee47680c719a1071e20e85fd0e2500a60198c5116e62dbc49881630dde1bcc0148d390dd6334c0ae8ccf078a10dc26e8da91e51061e0c386ef1a723144200841d19aa071c1e28ccf02ba334c770840b0306350463b4187811e1bbc62881c7030e131c11accd309f633620e3c6f30dd61bbc69c803316e62dbc6d48dcd1cce31dc4668e1b1e95061e1c183c5199e01940ae83d70b02334c6d58cd682bb0f5421f8b7516e238042468d7517c632440e3845f018e30bc01a8187006631dc0ae87d6830f17ac1ea8e37091a314421f8b7516e217ec718818719ae33540cf843d0b0632320e3c43f091a0f5471b8b7516e21004277819f030d06a669c8759015a12dc72b41a784ba07b20d1c77b0a6506464768cd081ff018c21b80fe830f152474f418590f61384567414d83c63b22094c31501be0b92093c46d02b638ea092c47d1d15045628b81a681e317e470640ed8cfe000a075c5f30005035e79b8cd48107142c0e3407d808a1f3a032c38b087e1062007c17f1dbd002e16282b90459000e041807d0782000c0078cfd00163214075806480fb01f4041ccf7018e000a03ec07d19ca000c211800b0e5a321203ec00300fa02e462f407d8006003c67e800b190a2e745cc8b9b173e386c0bc807d193e059425f8cd91dbe34040618bf101a617bc6818035089a020c677407d800601f40618bf080fb002c642800f19fa386c64f84bf173a2e645cd8b9f006a33bc03e8d0101a617bc681844d0105034e02d843108ae06143d0408388620e0c2f580830eb2160479c4083807210c41c186e70ef63a9c1cc8e290b321e2203ecb9f1736002c642800f19fa00e4001843102f200d46778e1b193e0e0c0268dc91db63b7c65d824319b2090417a8d03089a16342fb876b0dce1d9c3bd8e671d4e0e640e984d3065100d62468447026212441ed8d8f1b5a3adc259847f0a86197c30e8073098a2cd2001c00f19fa002c5ce8b99187a000c672803f00fa33dc01a80d719de38045f8898f01a6035c0418cee81af30f401a800f19fa01f467b800319ca03ac0058c850856386c64f80d718be02f45f8898f0f7e38ec6e08d690dde1bcc3c286eb0b8a3a8206bc42b007e24c471d8dc10252260a069ce9118bd020e0078df919f9) (q (ReplayFast.packedGroup 6 0x19e4504452f8502041437f852f0fce037c2848a468a87037c297c6ff1982046a264ca91154228844f38aa3064e18c2094c5c3025213245488aa1153a28844f3877d03a61f1447a87e2899307e432585c309922c4c57d8a0715d61df414081050a8513262e184c915ee1df43118d088993170c14084c90a5d150e1ae87568a5f07e432585c3140627d440a877d06ba1c5c3e484e50eba042450044c9850207e432586ff0fce1f0c284877d15d104a63258a8b13de2b0c55c8ab50c4e0a040fe85090d1902761b28eb306ca17bc206888d037206ec1bf82cd1b221a7c35084db063206cc18085c30c4a04a4333865100ca099c131809d115a07142648717005e21a429785a2899307240fc835b0506192c26d865109ca13242a1861f0a5e19cc342810511e21d1c14d829701be39ca342ca1313ba284433cc6bb064e3362339c9fb06b60a0c32581050eba0ad43e487af0e5614f40c58609027e121c52d454383f2192c3be87c91d560414084854313f1199e05085b304cd150e3be87c30fce1f1447a81d30c5e0a5c18a86ff13c104a61ad82830c96199c324854314722adc4f981fd020a3514094454386b60a0c3258673139e28bc08281fd0a8519ce18a80288ccf28c44f68abd0cce2aca324c6490051199e0fe883c8c930c5418b8a3b112228d2312c62514362a3c54489e50c530c5431846258c4a18a43248aa91456224426b8aae8c9319245138891064328b472f83208c930c5466c86bb0c6227a444889ea8c63189c06f86dd0dfd18a654b8a93143e22441bbc377153118963be87c50f8623d43f3862510b62a5a312c62f03a60a5c18a86ff1455186e34f85d50d42392426d8d910872186c5558a8d152a28a455381d31135186e30d8a37157627c456280df0252041448c461b8c32186c5928a0f15da182c53e461b86b60a0c30d8aef150628540fb8315027e04a40828b5f1a89186e0e9854b1136277a2a5c64906b60a0c082889b0a96294230ccae51606297c4fe860b83ee20f221cc60b15f2281458b8a691582041431380df0872046c35d870d163223d433288910536074c588460b86022a7a2f7c2e106720dfa106c5df041a17922e8c58d0bee177a2e7c4b5095a197433945c9892a3a5427945c58caa38622d4c03f0b121ffa1dbc6550ca60eda20ec41d1a8d0bbe073829885db0bb417784b2869b0d3418880288b4b349407b45a385c20ba40f7459984b6307a2bec6830d0a21a22a9c2471651152e0fb85438eba1fcc37f40a986b602a40c5872b0ec90f7e13782491a6501ae03583df0111148633182f88a2b0ba4100822c8a27110422d8418816b02d463344f58a620f9c27a44eb9e3e1bf224dc3e11b5d112e2fc85e4887f106c225443981be046c6608dfe87cb0d94482428f85ce18e413f8de2851b18c447b8dd484a71314276421b80f6045a101c6391b75053e0a782fe83bf18e417382ae821f043c73d4127867a0dfa078c62f03a635ac10d40eb8406077a062c58b086a115204dc583087a1152049c2470e7902166da878680fb144c03e80c9165d01f6075807d16d2024c5c7809b1682021406240eb81d62df421f8093171e01941e08e0c81d701f45b48093171e026c5a0808516ee0f14062cb7700fa2da46d48b4f00a603aa049c07d16d2024c0298b4f0026031c5a0808516ee36a41e083c516fa38dc5c480c108162d1a049c3ed010a2ddc0498b7d078a031c0758b40812702140638b4116ee00e4062840101263af45a3808516ee01f45b4860f051a186c1448b4f0906371c2058511171207bc75b855d1d09024e75e8b4712f2056c0d68171012622a47898b5c81d72ddc144828f1b522d3c0988979024e03ea062c43f00ca117a042c07d1dde2da203ec07d1e3603245c0407d8a260b040e482b7045a2cbc03e80650c320fb4042841d018a03ac60388390a99031620e806516ee301c30b82bf1b3e02ec3528b951712019430c82c116fa15341e285790b6a000c34a8b210d7e2c7a05dc44301e102160e4807d010a019405d84430e2502ee0e4807d010a0fb403e81c904ca02ec16082b7045a019430c860f058603142a680770af23c1429c40c580ca301a042c41f083a099203ec1c91e362e0403e8f0d093501f6042807d1e362e04032861705820afc06280bf1b3609d42be8b95088616342f28d9f0d4103160428b41007a01f478d8b81165e03145ca8da501822d1a075c3e30a5215e2062cf1b1702107403282c1057e38542c68d8716ee144404a86f30efe0e641e28f1716f9021603e8f1b1702107403282c1057e031459780bb010a09d4221858d1b0e178c2a98838810b2e5405d8b470872016c21e8d9880fb185c307828b05122e3c03e808516821d4c0dc817d16e21a3c1298310810b2e3c1f28b8100ca0a2412a803d012a1bdc3ba84eb010a074c0758ad2810b2e3c1f28b8104aa00f404a86f70eea13ac03e81c9010a03ac6b6408580ca0b0415b859f11a62ac411680851c2d13ae2c480eb0b4901f61f28b81171e072430c860f05820afc29c8b770a2e020413a8249159210e403e8b411c8a1ee45978df309d501f628b824905122b441458adb00fa0f240618b2e80fb1624124807d062e00a40be8d5087cb0f9424dc0c716810f965c780c1168e145420d83e3093614441f28b2f1b4a20e45ca449b819209242c48b2f0936) (ReplayFast.packedGroup 6 0x211c419885704ca04140e4828c83030d942f7809d06120cbc19f834101ae06cc158837d0376194403286a30d3e1854306866d030220144f185130bfe16cc12f841909d2113c06589991b3609e426989d883030d9434f866d0c1a185435185ef013a0c24197833f0682035c0d982b106fa1944032818114c6211c28985ff0b66097c20c84e9089e032c4cc8d9b09a6296413cc483022208ac1a8418186ca17bc04e833f06120cbc1a080d703660ac4351869f0c2a1834336827909920ee40c044c989b60c2452288410a2617fc2d9825f083213a42278a4d019618146cd80dd01ca120c525427986ca17bc04e8309065e0cfc1a080d703660ac444a827888730b445278a2f149229440e9807b0b290ee6317862b0c4e2a042b08a8683030d9434f866d0c1a185435185ef013a0c24197833f0682035c0d982b103020b4426d83090a2617fc2d9825f083213a422780cb00f2366c1dc811f1a9a041c51243b985a21c2c386871511ea1fcc3b982990dfe03742418a751446155c136c10506b20a0c39282cd031a29e4136864d0a110dde1688ecc86430d942f7809d06120cbc19f834101ae06cc1588d910cda09e2158c36503760dcc016801b01ea0ac4351869f0c1a198426684db06ba135443e881f027e0c821aec80910e62124435885905a226b407288f71d990ac60aa82830b8617542ed82b109aa217c40488731092211432581fd06b6041416888bd13590c6607380e110210ac6158888909ae20da158c01b005a03d4158885f1012212442288590c9607f416884cd0a9619043e481e510b90ac600d802d01ea04fc63282b109ae20b2158c0df09ae247a140cd451d99083e41d884903a62172094c62f03a6387a06bc1b3013a0d0419f832f06120d942f7812901ae0ac457d8937154229ac58d893505020b4408280df1d9a1d1c3a786e1022e01e418c86130cde19b413c8aeb059a2c5c2ea8e3f0a5e144c10785ff1caa097c06542798bb61a8c28985ff0b6637ac13c43199b221a7c57585d5162e0b3632582cc8563035c1b2809d06820cfc19783090bde0d742b0856f0ada0c6415982b1020a2a445458a2115362a7406f807b01e10c662b6856f0ac20ddc18c8a5686ef0ee421c83770c5e18ac58a443985a2299446d8b0a87730b4451988db157d0dde16881f900f6047c70f870d03a623d45338b1501be3b321aec5610ade15b42ab8ac1161a2be454f8a6916322c4403d81d301be04145d340d7813a0cbc0dd833f13aa0d0406b4129837604a2166c1fd0a1104a604e832f06ca17bc09482d305be27da13ec627119104a632b809d06820cfc19783650bde13240948a6d02bb1aec001412986ba035e26b8a08813b0d942f7837f081a22340dc81bb03660aec1668301013a199406b812904fa1324325837714ae29b44ea8a330502189c35d81f90cb21f9c284815d148d0dde1ae862513ed0d7608285430633135c57e427d94d6135c58d412981ae0274336866f0c1a18541b285ef111a06e418c81bb03660c041bf82cd057a1034094827d0d461764333835c84fb19bc0aa86650cda1a5c13e80c70a2600b400d886701ea090213ec64b0bfe165c2d7827d147228ac53f8a6113c207e40e985050c5e152c3e0851a84fb09f40c84321820a02a213ec31d062a2c1a094c0d706ca22342f7831906fe0aec04e866f0cda199430681b9037606cc16682bd081a0dcc21c86a304fa116c094427d89b60c041dc8459089e17fc13e85af06420ddc014831d062a27fa1bbc9cf13ba278c4e981d3062e22c2190c2830c960ddc190835b020a153c47887e70cb61bfc3118a5c8a9f07e40fe8a2e8a97041475543778a9620f431483768a970acc0fc81fd0a862aca1dcc4db0c961064016801b01ea13342a583b903f222cc41d854f112d152e41684d710110ee61dc888910e6153c43b43b9820a20f475583b91d2510e6336866f0c1a18542ec86670d2e0d7620c89b3005a006c24a80f5099a12ba06bc365111a17bc18c837f05760274309866f0cda14bc33281b9037606cc18082cd081a10e406b85d90cce182c20c40d786ca17bc206888d037206ec0d9837f059a0c6418082bb013a184c337866d0a5e10e406b86650d46136c2a585b30c161064274844f04fa18641ae861b1506285459180df0c09186654a86191575186e1ae8cd90c361aec50b461b86ba1aec3188a848c17217c4d789b11046244c2a7c31d0c61152e2ff845d0af514be2ea8e3f0a9a0e2c22384190a2604a62d985fe81af0d942f7888d037206ec0d9830106fe0b3420680d70a9e10e206bc5af013a1994336866f06ca17bc44681b9063206ec0d9837f059a0aec20680d70d4617fc2a780c1018e144c13e8269135e22044538823122607242a540d78baa199c38b885f13620c7406b409d86ca17bc44681b9037606cc180837f059a10343508d910d3e136c2ea809d0872186c28885af112204a42978a8309ae2c9a297c52f01ae0c7418b8a5e8a5f2a145568af10c16285a1aec315062e2a12094c649157502761b285ef111a06e418c81bb03660c046c8869f0cce1a841bf82cd081a192c04e81291122158c1ae8a8b13de2b0c55c8ab503fa14ba1aec64b03f213243108b0f15f6281c575807b050204141ae8ec28c4307e4325867315ea27dc57e807b020a188433ccd2f0cb519ce29789d50c4b))))) (q (q (q (ReplayFast.packedGroup 6 0x194404e837d1b22060419f85ef1cea032c07a8999022200ac1658155042100461b2809d002a0f9427281b309b60d0426380d703760c242f78027004a01e40618011014e0be407584d7141903ae09f835b08f1029e05380eb02d20ee409f8c2509fe308a075c0e3027e0ee2071cc6f09fe31aa053c0a701be181426b8aa4814f0b4406f835b027e04140c58e35022d00461b280150cde1a7c2ea8d9107ca136c27281b301ae0a0c0dd809d06820cfc18485ef04fa004452289d1143a29544218a51149a0b44082835b0cc602a43028d4d0282038c38587250f4a23c40c6848903f607fc1188c6880230d9400a866f0d3e17541f284db09ca06cc06b81bb013a0cfc2f780111452297c4ef82d104da04a2008c0d706b2027419f801507ca13941b2866f0d3e175413e84db03660a0c0dd8341061217bc0fe80eb023e278c4e9880713b618ac084814711e21b543aa82b50e8e1d8439487a31d9a0a5c0c68121038201040538ec702820894008414786ca06ec04e833f0bde274c00a83e509ca0b3c0aa89ce823f047c0a382db146205562b88356828f0b34094c70b1a99047e08282d1023d03ae51289cd143e041c78a4025804e01943288365013a0df400a840907ca1394337869f0baa03ac2e181b31b22060426d833f0682131c25b80d7050606ec18485ef048617ac065825f04b202840aa82f7025228944e68a29143e20d450e810703fa0b4411b8605004a033c07183ad0a1a051a094c2f704fa05040fa812914be2a144ef82d10c5609b40ae874715060a5c2b0856f14fa074c51b4129850607f409489d313b604240e1875d0f9214fc0f283ab13ba158c4eb4129830e04a45314187820a07f411b828305a20b342a587550e6a1d1c3e487af0e5214fc29e81e5031a0e143018609086e018c14c829701c6061c367821d0f0e121c1d741f584fa29144e88a51149a0b4408281f50a961f243d78e2483eb07d4116854e84fb192c3268a7882ab05540af8c7c82ab0554215838502be09f43dd8bd084fb1e746ac8c8082ab057c63d40eb80e60efa050c50b192d009e1b280150cde17ec34f40258c9a0ad43d18488802b005444a8320802b02741b285ef06120cbc19f834101ae06cc15880a1004e0df40dd80eb0302032c22d8459004a00540aa84d7110d00967a88e3c802b009400a80f483030d94328806500de176468340a184be031c05085fe82ab009c06b813f01d60d942f7809d06120cbc19f834103660ac40aa837d0376135426b8439030209f433080db020a04245058499141909f632880650d421a7c2e985d900de13bc0658499130e144a0c0c1b3013a0cfc1978155004e035c09f843909ae0d6c1b281bb06820c242f7818114322c1c08282d101be036c0c586010e961ca20c0c0270366027419f832f02aa035c26b80eb06fa0d940dd8341061217bc328806504fa27fc0c0860d0d3e17642fd806f019509f609f843909ae0d6c16f8105107a11e413e8b01084e2b9a21cc4fb18de05a461244278ca201940fa81fd05962c142478e3e81d7030c1b2809d019217bc184832f067e0d0406b81b3056206ec075418185a618a40c082f989ae27aa0c0c2d30c52194403284d50302148417c8a0b0cc21a8434f85d90bee142447984ee83031d8c28186fe81d70d941be80eb0ca201944cc833f0fca06042d982648773135c54c41818fca0d942f78181077217dc13243b986ca194403286a30d3e17fc30a866d1b3609e424184e90fd610620c0c3ef06ca12d4256856f104e1c5c71e86a30cda13a420c40eb8ca2019430686a10d3e17642fb8b451dae0ee206dc13f0151009e1b285ef013a0c24197833f0682035c0d982b106fa0a0c0dd865100ca06042ea85db0ba6176405080270c3e183435080db00de109c40289e313a2277c289871706b2192c0fe80cb0b662d1407589e107720b4c35d81011c11047e166870b023d109e16880650ca2176c2ec806f0c3e02842ea85c3050617dc2fd80eb019601e45a283b9020219e45418a531456192c0fe82cd0a961c2c3e489ad03ca29d43208a7e877308ac1f78e5c80df01bc05b40eb8bf617dc05085db0c6e15842b684c90e2e109c1d28eb10026395406540db8bb617542e18a1f13a6298c5228a5f03fa192c07582df0cba2982013c3650bde0274184832f067e0d0406b81b30562060405085db0baa170c0dd80270bee036c50f89d314c6291452f812982520b7c16d8a610ade28c2094c64b03fa03ae2a587c903ca29740ae856114c1036e2ed85d5037602741a0833f0612036c5428a5113be0b440ae8a830ac215bc2b68a7d146e29c40fb807b0251036e04e833f06820ee461486150bb617542e181b301ae06ec18488010506036c4e889cd06b207f407581c385a60b3c4f0856f139d03ae32582970e8e1f0c478853f020204241d4849513b5036e16882970e8e23d43e187e90cb6036c0fe82cd03ca28ac2b08a2681b7294c2b0856f0ada10e2013c3650bde0274184832f067e0d0406b81b30562060405085d90baa1944032869709de036c232861d0a1216bc2d9858f004e1c5a050c08b01421c5a06dc1b303021764277869706ca17bc04e8309065e0cfc1a080d7056205541be81bb0ca2019407c80db0bee17ec26487170142109c284861d09260b2c1328057038603ac47f4509838a0992264c08b100a) (q (ReplayFast.packedGroup 6 0x1ad435888f90ade23f20a7c0090386000c1c4814f05fe0ae4327837485ff0e24328837485730e2410e82b912aa258403285f70ab615f44a885cb17550ae61c4821d05721ac41d689b685730e241d689be84a30dc45f0414f8386000c0ae814f044f07d436489c283eb1b0c001414f8006027e4ae86bb12b100260e18003071200240a7809f077e057408b80b90165057620883ff0ade15a42db40b399c609bc629409f8006070c004814f013e109c3b7409f8012000c0e1814f07fe006c059809f035a028a04fcec9000616c40ae809f0d963c220aec389199902ce7648389016616c46668407005a103c0ac84110712027c0ae8c930aba0bd42f1892f11ce24cc2e38ce282bb0e2464982f5126e1b1c49940b3871202cc66681f5124e0c7c48340b3871202ca0a7c38904c2094411283b9118a236476486b111c20c04059c8c103ea3332004c411081e0ffc1c4838b0a5602cc18082b9029e17f420e815d0b6e090c3b78d6501820da46a08cdb1862314c6718c79086a162c01d8008829f14ac11382b9044208a42078023080e00b406580b7029e1f5417f42b988220ffc017801b04ba3bd45a981f08167089c29583ff005e006c21580b304ba028c0f8863f02f20ab2059c42b044e088411483e505720304208840f080e00b4059815908b2112c2f14459871233340fecc5319c6324c13782f511cd02ce208852b07fe16ec12182290712101c1c5818308b2178c66d8c3118a62f9467181fd04de36740594459880e112e2af8e3085730e240118407075e0ae40654439861633321f2c227044208a41f242b9857202da215c227044208a4295841107fe3bd42db83e580ca17f40658023080e02dc1c482b996f2065a0e1c411081e0ffc1c682b905d2070c1dc83e506fe370c16482bf06ca0d7c1ac86750a3a16dc2fe842b04523bd4065442b84c2109e061800a87cb0ae40e183b90712096c657802d0572070c1dc832f081e0cfc0ab825b04860e241c58cdb192607041f283bf19c6109c1ac8c52884f10d42c5806304de35cc473813f10890f961b0820104ea02f428a43bf88220ffc20385f70bc615542db43b988220ffc2de856508ad070e15c82e903860b141bf43ad80ca0d6e5bc857c858b0e241ba838916f1089620883ff0ade15a42dd41c385d2000c1c78023080e0e2c16482bf058a0d841b283630afa02dc1d68e0f0a9a08942da835b038608a41dc85731c62032a1dccd710ae90d6e15f82c90afa000c17482c506ca0d840118363080e02dc1d68225045a030c130422588220ffc2dd852b0ad20d6c11243ad871217dc2fe85b10ab60ee446888e1075a22ea1dcc2e906b608a40dc8dc901950d6e1c4822d0186094215cc389005e006c1ad82b90b6216b444788a503da0aac44b81d5195d0ae615c88b700061acc45543af9e362ea215cc2b906b60e24328836506fe0dd65bb857c85730d6c00182b905d622bc1ba86c511550dd62fb8be10d5e22da1adc00311660d6c35d88ae86b7000c1ad85f7116610441ff83890aae158417588a70b7e0dd46e1840d112622dc1d6c5cb19c50dd619f84d710750d6e45986bf11550d660118407036602da1abc36f11c90c9615d8d5e8643080427c431d8ca20be6332886885ef039463942f1911a06e41a9425184a230c2167c96f12e61a9c4bb4117822e23aa15ac56903d10ace4a1896f0d7a25ca158c00312c6378c14dc66504390a6620883ff071a16ec11286650a390a060ff89bb136e1af44aa427d84fa26ec36289c284fb1afc35d89b684db25cc35f896a84bf199411bc21d137e1ac44db42318d6e248a112c8e111aa1ab446c421d843a1ad436389c6843b25843568958843701ec41641ff83fe257435c895883ff1b1c36089c283fb103c1c4802d02b605b46e7818b82c632820a6c6450905027e04f892710a2062c18a814d121507ee6f8894683eb07d44628313121507d6186830b117d07960f288c1064a24ea0f2c313062e23720e1c41107fe14ac79f41a7805e006c29581a6834304ac178418d9aae13620c5c851124e0c744ae41879846057c60d41818be617c467f417582ea05be0ca8e4882bb1634221844a82ab05a43a441478f6e13620a0c0fb0b4a378a094c169090104861ba82ee823f0cf41708dc2822f240435e88fc8213131c22781a081d70b4431781d3053603c43a782b30dc2086a06bc2db10b5029e16880df0c560c9c461409d8d92000a013c3470299009616a81f903a618bc710401186ca17bc04e8309067e06ec0d9801507ca139426d801101ba00940138a25139a181450f4027813a0cfc00a83e509ca0d94337869f0baa009413e81bb0bde004407c80dd1b22136c06b828306820c241ad802713c6274c4e889df13b6051c0fe81090501009e01380a7148a03ac16f82db14c228c4251835681d7041413688fa814f0b441bb874704da1814526402794c6181453d402586ca17bc04e801101ba00541f284db068213940d980d706120094013835b027e041406d818b0c0e198c39489570f52121c08d82d11601009e1f284db09ca0d942f784d7153218145524025837602740d9834105f2004406e801507ca136c27280d7037602741a0830906b604fc012809102de1c8c3af87250a42062c0848a0c804b0d9400a866f0d3e17ec1b281bb036600541f284e50cde1a7c2ea801100ca) (ReplayFast.packedGroup 6 0x103c01682930366054a14cc079067e0d0443184d713750a4e431828d87120552140c003003600b407a80fd094e09f2139c6c511b109b61b08d94848b0fb407441d183a217cc2f68d0e83a334342f88d1080f301e413682450aae0bac32780650012104420784070022031c2ff85e91b860cbc1a0867503a109b6122800900f2099c0178561003615bc6be4245801201e42b6856f034e103c1c4801b004600b4112888f118e06e40d981bb107e054c406808900f62f0c093c16317a501e6004838919c2000c13681a700f20914093822587120872093c37b06fa069c00480030712006c01688d9107e1abc35d88e111ba38cc33281271e021a1c0aa863d01f901e613681a70012000c1c4807906b20d847968dc305c22d2c11b88d90d5e08942ed88e0844b1abc35d88e117c2237203cc32500f20d8413a407984da069c00480030712089446c88bb016617ec0d981bb019621c4406807905be041435786bb0cf2238446e861f1389069e1ff801b034d09b600482730d2209b213fc105051909b6136800284e7000c1a0826d8022086a122c389067e0d0c26888d90d76237211bcf2f18610896620824f04e508762688ce082ab0554258421b84361abc35d89ca8437270c35489c683fb135c43341d18cba21a20e7c9bb122e20944318883020a029a0d3c1b90145063631e8482829f0e3c1c585d71391027e09f8ca080130e24208821b07fe00242db85fd004f142c66e400984360e245bc8b77004e00241098003005e006c01186770afa333404f894d031a090c2d88955039e32bc0f781a70522258c618866502da053c19582030eda18b437b8f2117c9073e0e481d30562242a0c6c94d04260e24017801b03da23140e88cae813f086c0048213071200bc00d809f0b6207b465782ab02d7380c0e781d11221027e1c48b7716f215f466683ff0822086c0138009042616ec121809f06fe0d941af80b6813f0e2433b838b19b600bc00d82eb05c2168c2bb857f195e14ec0c6809f07da2f9463c8cdd05f605ac14987870ed20caa05bc389199a10442078023080e00b41bf8dc306c6179405b815903f9086e1c48b7916ee002410980030a5632bc10d857d0b5a16d466682450532159c10e88c68437086c00482130439086e1c4852b195e149c013800900060e3c1c6821b044a25cc11b85610b5e0b3c463873b039e24a4486831b05c20abc1238ccd001e30c211bc00304da089600185670ac609f210dc943044a159c14040278012084c0018373004e086c10e8225046e0a04360856712e508761c48407078208747188cdc843b0e241c58cdb078e087211bc2250502159c4b542258ac61584159421d831a2f9210dc3890006009c20883ff0b6e17f427f8cdc8403086c4b9415d8d86045e35b89ca804f000c1c4802702ba0a2431f820116f221a4332866b022e333418689370d6224fa08bc373043a045c46c85b1136d045e358811711c10806144838906b50576162838902ba33320c6c01b0046202a0aec009042602fc013867700060e24657809f18f20a4c364891a813f0e2400d802d026203d407d815b02f205c42368c3119262b3425f818c804f000c32786330cee00241098389005e008c32f802705120a442be8de3040614ac316827f034e090c6668be5186205b401980990dee1db419484fb05ea337c70d8c92804f18cc32780090426000c1c4801b005a009c05f809f09520fb407d83af0afa21a46668665046231e41498cae817f00bc00d852b03dd027e319864f00060e242038e31075e15f443482b90cca08c41c486b7087224fa013c6330c9e002410980030712006c01184070716129c2518e3101120ebc2be88690572199411886b7127e25dc18583b28013000c004809f004e057405f86330c9e00bc144857d10d2378c332852b04020a3c45b85b10d6a22aa100cd81044902fe327865f0c660e2420382370ade15cc2ae82250bce02fc5bb88690cca17446668389080e38c466e8ce30be23c2205fc201071215f412d82bf075e08b405f8274846f1b2c35b88ab1c8222da0aec027013e0024001815d1c82070e36486cb136d05760ae80270012070c2cb8003071e0e2c10e82370bee272417f83578d6e271a17fc2d90d6226ac4da86230a0a2b7428c423788220ffc2dd8117136d0576013809f0386000c2d68237013e00241c4838d0ca20dbc3328e3302ba1472013c09f0012070c001841107fe0e241c6889d004e089448486511c8219942dd8b770a390be6357896083ff0b7c42d40278386027c00185b112aa009c3598960804f070c04f889d004e242c2da894d0c5e00242cb838f07120e2c3288d2906de19944a88e330a0a14643ca87e90dfe2564319886902bb367c1d7409f8386000c17c815d013e000c0e182f902ba07fc1dc82ff022e271c35589c285ff002417c80030386057414085f706ad0be60e1800305fe2272004c1c30006002444e82f905ff1b0c45942f98006070c004889d05fe193c1c4863306d222ac35a88b716ee0be21b4c0030386002444e82ff0c9e0e2401780650b6216b42be888f051e333418f889685ff227436488ae857319ac6e2414f92b208744b0854912a9045e35e86b1139616c44df40098386000c004814f11d60ae40ae81168573000c15c89030ca21044203857d057e01945f088f90bc61b1c2ae88fc8573))) (q (ReplayFast.packedGroup 6 0x6c40db888502a6219c2908307126d029e08089c70716029c0828107110a04344c940a7816a256448d81b9014e219a080c0030d26040410d41558822103c164835f0995040600181010d521acc4dd41018ada158408089a70d260024207801b0046101c1c58973072626242ab856f094e12644d888b3011208044cb84ed09be0eac5fd41018d52000a05ac00306e6040434980b48203000c113800302aa15840804155800604040fa89cb0aae26c44d38009071e0e342b7856d116625cc1c989890c6e1cec49d81f90c960d5414184a7105a0b5c03d8499132e041c45e86de829b18dc17380f3055a06ac157414192ee26ac1c9898c823b233c1c988ca822f26841c98980813f0e241c6814c80f30c6448780df103d0026001809f001201e405ac15d016903be0e889610d662552004c17f0c66045c077815b001210441ff8389080e1a4434382fd052e31e208bc11702fe03bc0ad801b005a039a08bc0ef02b601e40048003081e0ffc1c4801b005a045c12f81570d220d1c051815505020a8c11b86b71189045e0a08003013e045c08e414180061b0c08ec09f00f2000c05ac9610d52257204fc0ef00f202d404f84d712b9039e76a80fc816b05fc004827a813f00241c4811d01de056c00d809f005a05fc05a84a701fa247c4c480e7052502d611280b4823b0eec67040b581de056c04f801b005a03d4416891f01be0a4a04fc17f01de056c001840f071e0e2400d838d004600b41c586390e76055c080856f0aae15b40ef809f0112055407b84990d8620b44cb8973116604744d8409f82fe00b4077815b081e0e341c786390e76055c00181010ada077c004838902820a5405a809e83bf03bc0bf8003094e1b0c158414187fe03bc0ad801b014605fc0ef82a3000600b408080790282128c05a81bc82031b0c15940b586e205fc17382890c9e000c01780230ade155c05a821105960404361882d12e622cc48081f70431077e0ef8eb9040506360f1890882ff01e40f88003031a05fc4ae41f180060634113409f871224ec04f8888831b07c40c6829b01de056c00483ff00360a3471680a2851b00b4077815b081e002412f815705190a6e00480ef02b601e400183ff0712006c348834705460a0405182370d622312140c2890c7e0c741ff838900360d1c15180a3046e23820c6c18d01de056c00d802d01fa18f403c800900061a1c33281e305f10636077807900120e241c6828112160b4c313869106121bfc3f488f505de06344a3428180060e241c686b1031a03bc004869105260a04077815b081e00b414b81571e021c3a14bc38902be324a149c38918f1027e187809e85032634073892284bf18fc33583350d1107c600180ef00f225640f186510cca070c03288690c7a13544c241d18d9607420f4c02f00360ad40f841e38d920d5a0e8c6b7137d073e36489a481df073c03c8009000600bc00d80ef044a25743488349069607440f481f10c7615942b48687053625520e8c079044a2574004869106960a4c46241ab805e006c2b0856f194903be11280ee82ff00240e8411d80f62fd2077c1cf00f20024001802f003603bc08e869106920d2c0bf81ab03e218ec2b2825f0d0d06ae00486910696000c1c481ab046e1b2446c41ab801205f4348417f823a073c0048691069600bc1a4830901de000c1c4801b03d225b40bf802f003607a4149417f91b222fc44782d90d621b1c313816b11c2235414b8e410e9a22ec39c8ece823b03bc113800281df073c140817f01de04741a28de2823b03bc00181e3123e002415c89a70c5e22cc0e9811d0006103c1c48407094213ec66181ab09dd04761c4838d105a0b1424c86370906265c06e81070946080408e42c5905a0e2400d802d1312050417b42b9871e0e2415c40ef80060b14017801b01de07bc00181e38d9615bc4dd40ef8392000c1a281e3040603bc45980dd105a0b5436589bb0ada155c10089b102321c44725417f850200241c4802f003623740bf82cf134e07b42b789bb0b423382167c003058b1584159c6cb137505fe14088dd039e00241c7838902fe0acc15cc6350a7105fe1c48de303be05fc11b42b38502269c46e81cf00120e2448f831f03aa0a4c65e42818502073a149c38902fa08da140c63300121a1c017869106961994001838900361b2c35b88e1137e33842b785c102fa30aa0e7c0790012000c42881cf10ce1b0c35b886b10de09ee31983ca844b002400181d1871209ea0e7c079013a214203cc1b900f102de35789b680f308940e7840f0366350400d802d037603d41708945105e0b841128079016d073e11280090d22073a054c863122e26fc4998883104a0c5409f810509c602a20e7c00300f209f41128203036606ec0e7802d081e06cc0a9800300f209f41758225001210441c484070526031c2068dc30bca0742112c07906e6000c184822506720cfc1a08281037609f414c835d09ae0ac626a8988853318dc26642938712055435f886a844b06e4158801b005a0f340d38009081e0e2401682250662055c1594225834e0a4c0048003044a0a62158c1a7052600242078389005a0cb419d815705620ace10e838902aa20fa158c33d034e000c151833305331afc46e429380f200242078389005a0a640d388d503720ac41968157046e0a8c14942b18376006c01680f5034e) (q (ReplayFast.packedGroup 6 0x15a4114822302ae000c07781b30556078405481810b761a0c13041818302079a08bc011056a04fa06fc011027e18cc04e801b00460e2c0dc81b50006045c2b48561011203bc06f831c822f000c0d681b50372004409f8633013a103c00d8023080e0e2c08b808901be0c74279814f03a21264078c0f103f5045e00180110c66027420784070ade03bc18e82bf1c6613bc24c8116827f02d4207802d037206cc0a981bb0022193c04e838f07120e340118407071605fc080886b11120d940ea82890c721cec49d813f03ca126413c899709de13840a741e582fe20b4435801b005a03dc4c480e101c507564358011003600b407a82990561045e0fd86cb022d053e0a783c307922fea0a7c1fd1a2505061c4801b071a00b4253821a81e31adc0a040118022000c05b80f10022040431d85ad0aca0a04001818d02331a44456833d169503c607881d500220ffc203845f000604040c6863d04be0d0c11240f1802209f40dd809d044e07a40ea81e50c7a00441c78389005e006c1c685c50906037400180b700ca18743358119105207fc2bd88af029e01ec16d88fd03ee03c448d829b03da0aaa0ffc3ff0036156c10c83f50bfe16c40dc80a306b2032a08cc0030d5e000c05b80dd106224fc16f81ff05061f9c3f886e1051a22dc03d8118851b20c4032855b136a08641fa89030bfe0b342be888b06c6218210cc01b005a047c10c40b7816e271c36289be844f0044113827d831a000a113c1bb03aa079431e838d0712120c0f2801b0046022411482ab005a08660dc80f483d300444d280030d5e26aa0e8c1e903a2222a0f4c4e309be21fa0f2c01102010756008814105661abc00140df8f1a359a008c01101be036a0e7c22b0afd03960e1800281bf039406f41b1871e0e3414b40df81be0acc082c07d0401039606f8011013a01f410081170d8a000a06fc2b90022036e13e80028023194403281cf06ca06ec001817f01ca086441689c30022247c17080df03d20dfc49d8661036606e4184888910d6041427d80da802306ec0bf8065043220b41c7838d0c4e1bfc3f488f500221cec320898906020c240d84011852200440bf88dd03ca0bc44be88b281cb073c0bf81bb0022027420883ff01ca16fc46e882d1386269c0ff83930fd2262447a8211123e07543f181b910d50846008817f11ba0d941ff801b05c20ef4322837f01460ccc15184cc81cb073c0dd801100ca027418e82010c3e18fc15985f50422089c1c982af055a233c37f82df01ca0c4c36e4227921e25ec46581d5062622c2108c92b072624b20e7c065039e086405a41cf839e0274032894d072608444a341cf80ca02740018227063a080431d81cf07261b244c242198c760c72108c20101690276146806504220a3c04e8219016902761088943013a25ba147c94312ee1adc001428d8422250c146896a84230b1410881bb051e25ac03e82c6851f019418e863d0c6612d2108c2c5071e00bc1c689770422019400186af12de193c2b782eb0ac218cc2ab861d0cd60b2419e86e5051d0b264948965113e0ffc017801b121a07bc0e982c906860d042be8467118d0b264b48977005e006c011802d0372370c21488ef07ea0c542e58cbe842325dc108896a858f0c7400186330d8a25ba162c17f12e50ad631982b4857318ec15ac07d06390ace4c2896f07262692157c81d07262082156c63b0c7e244214dc3470dc90a5e144863f0c390a563278966852719946e2428d8d96000a140c38f071216b429c41c383862564362895484f7248c079898c84bf17f434842579292137c4b04237803600b442c80f70481089619e838900360e3401683cd0905086e07a8482816f1acc05b42198c660c72108c6b30005080631e831c83fb0f1460041f1878a07c20fac82f020107c61e18be883d30e3c1c682890c85079e64b8cf518ae33c40c4887503c709bc62b41df99ba145c67940b5816a05fc4ae410182fe04044e541d189c2266a0dbc0391d1106c61688772818b0e14062412587d204920d5c2df1da5069e1918af2829b00ec0a64199807e0e620bfc677014d05ae1f884ba82bb00cc0f34155807613f20a6c2570fb5039e0b588a5112e075444740a7816a039c05384d710a1029e05a80e7014e000c35f89550ac225340048155029a05720aac0b5014e039c00186bf12aa05542b0894d0012129c4a383930952250a0aac90b00061afc4aa8561129a002440c815502bb251c1c9856d128505562b0894d07120e3431b84a3090615bc4a180dd113a03ae03d80ea81cf029c080840f071a101c1c580e7058e0afc1b2836306be05541bd893f111613cc31c84951246266c18b8f4481cf029c175837f003600b40ae817f067e17bc073833f014e0a6426b84d310b105fe05381a70ac2115c0bf833b02f607a4199829909a6232a0bfc0a70ac2115c0d3802f003615bc0f6833309ae20fa0aec0a705d60dfc0bf81a70006066420883ff0b7a0ccc0f4833b02b9066635f88d482ff029c175837f067e057600186bf09ae218a083c1991dad029e00186bb014d037e1af82e1065a0dfa053c101016a25644e38365014e0b841bf833b03f9029e48d80b512b2029c193815c814f02d44ac891b014e041c414837701be05760dc8866820f02d44ac81b703f9029e05a89590202271c1b2840f005a1d1c3af80a71052) (ReplayFast.packedGroup 6 0x12cc08587cd0016080c19c88a2823305b40144089826a0462034c22900920fbc09c87e51cba01a41be829d0341011611485f70552071429582e50092096c4a080450f9a254c70e82a50d06022430e84a1094e11aa090c12d0b99047e1f7862d026a016448a411182220b2a07fc69701fd00963238024823b1a5c6c2411988fa38e208bc2a302f6398c07c802b08da0e542cc410f88da12b200bc01715a90416275887a8203091c74040fd9dfe178a07dc6811e0e1ff2078c931193503be37784708153018c69c8785015e02a443d40eb9b06173a073c92502b903962a085910a1d037e2c484c081b705cc6de40d792c603e2069c0d9025d02fe22684c50b2601ea05bc44d1cda203a05ac0171c2102b62c6844d0922383c2f186970d36150428e861d0cba073a054c18304d634f2004c0090a25029e0048206813f0024087409d80123742043c0090fa101ee004841880630024018404584b616e200dc045003501e63808148801b00345b5402f8ca61782016c7871d961e2a012c52b0b31008e0c4843b02c634ea00dc5890382354c3c0877b0db21d640a286cc802b07c467383c917cd004627d800280170d1410140098012002c05a817f0036002c00889c3002a128c00583ff080e117c09f40158016006c31b82eb0c9e103c203806510d2040425181f50ce2005409f8e31037208441a940118016006c32b8011004615c425288b3105a158c4d380d70fde1fc439c86e10ab226c40fc8025013e125c06e81ab132d009600588b3134e247c0e982168047195c00580da8037002c0dc80a713121354435400b8016006c1f680108037008c01685610ade002c1f6809d0c6600941ff801b04be22b408c8343067a028c0a08333023900b600583ed07fe101c22f40238c6600941e5800301de000c016802500160ffc00d802308ba15bc2b0809d005e11b425384990532022406e807912c226ac41888b701d608c413d829b0546028c19988e080f3103c20384ed07161adc44e88191292095c03d8bfb0aae0eac4a8402f81e20272016c691004b002c20381c6801702a4005802500f2000a012c1b9001602a41ff801b005e028c012849d005a16c405b8002805b02a40178025093e006c1ff80a3005a002c01280a9093a06cc13e402d915a06f2012c0a90016009404381d0804b002c0548087004a02b4207800b080e13b4054802f018602e41e0802d02a602fc2f5856d0ab227045c38cf919322fac0698c58817f103c005840709da02a41e08411080e0e2c5c38b8b19f232645f58ce918b2034c07f8dd2804b103c005840709da00bc1ff801b014616c47578025017e35940e88cd31932059417a884c815b00bc00d80ad07fe028c2d8840f0016101c2768cf103a202fe00181b301dd02b6207800b080e13b401780b901860e041c58cf319e2339c62b8be903a210cc02e84b903063b9c056402f801602a4001802f037612a40c6402f8006002c054840f005e006c203802d010e13cc0a981bd017e02dc2b985670946127407b81d10fba07bc218820f01ce0d0412040bf8152045c0058087037a000c1e0802f003600b42b885631e4e032c2d8835903da047c07a80e709fe037a043c003036601e6077856d03190096207802d026e055c0a9866b03660394327863310d1002e03c80a9017e021c012800b07fe006c793817d014502fe0058665017e01e400180250ca219940d8800b169603ec1ff801b038603f41a1846681fb09cc46a40fb80161a440128e410ca219940d880a90ae2158c07380031696002c01684ff01f613ec7808cc681f70f0420783810036008c203802d071633246628c8f07de162427d8bdf198e017472a8c4f086e3a8c4dc86e70ef6235c0bd84bc80f3002c34840258016194433281b101520f04017801b00f215c42ac85630ada07bc13180fb081e005412183370cee194433281b10bd60194100830910d2187c0828025005a006c07e802f03de11cc0904025921e251c4bd80251141048664087df18e104164bf8913125e26bc4a8885f05a60d5409040fb869639e203cc00b0cca01e405fc6330d0d01e600588ad01c9002e054841107fe01e42af80870ad615c42b985bb020a06b405f8651000619942be81b10302002c17481c280171944005825d044200b400d80fb081e032c0cb87d5046d002e2088407045a002c1904197881e00b40e482210faa065c1208837101209fc42441ad8486084c1c582b705823c6c5d68b37045a09741ec8b42820b02a403c857108220ffc2b585bb0486021c1e0846d040239c415b82c11e362d0c12e822c80f30414054840f080e01e4254849f017e17dc34e825109dd02fe00181bb038501e615c80bf005a194433281b1003603ec20780e7035a3c6c2be8181041e01e401481651b9e31920d6c0bf0ca219940d880e70b6200b400d80fb081e0604107807916ae21a42be83870c66000c0a981b3038506062d8834b03720a4c07240bf8ca219940d880bf029f000c27f8cb2822f0fbc05440df98ea30b2054c117002218cc327807d10d20e2c04e80a917fe037c27d814e81bf004404e840f080e094c2798499036603bc2b080f081530044207801b0046101c09c80890ade000c07780a9036613ca054c0110036008c09c80890ade1044203855d0bbe02f406186330c9e01f4434866b0cc2103c1ff802d01be)))) (q (q (ReplayFast.packedGroup 6 0x4b402340898a2e2642018c17b0061002e0b3800b1b36000c27f808919ba339c00580bd001e33d40f18c5700c610dc0618c35015e1bf449280671c9d022600184ff19ba030c61a800b196602f4021cc57001e024c67a400b8376010c054884f0015019e0b1816902da325c63e812119a1002e00184ff008602a40448b8507d204e403e804b000617b467a81c503b61f94114853109ea019c7298c631b1a388c24c8d830cbe0ff40058669034d022602180030cf630d405480fb011231f43cb847081f7010c668824f02da025c37b86f50eea1ed40e480fa8153030c05441678006380408d40a9800613fc00180a902ce17b46f98cf48153339c02180bd18ae018c21b83e90272000c61a8cb304aa2e1403e804b1c5e1bdc37787751a722dec0578cf504d6076c08d844d0152178c34b854101d5059e6598c351c5e1bdc3ba8e590005045637b87750391010e28580c3000633cc66e808118ae30d40e58c7d00862e1403e816908e6045465981670bda33d41f78df300d2339c64b84370b1235a20b3c473049e05360b4867b1a4e055437a83f916a9010e00181cb18fa33cc66e8c35049e334401686f50f6a1bcc3bf814d19ea059c33e8b8500fa063402f8473076213641e08e050a2212dc659804304ce04ca0e5c1cb02f604b466e8c3519e6093c0c280311965072e66e808118ae000c67981cb0bda33d46f98ce7086e30d4679824f19a2063470d800d192d072e0018cf319a219f461a824f0b523372023c2a3002d00c674086f30efe1bdc39880470f7238141e0846d006106d61fc81b4830b04e43f2801f0309072623684d3132a1bea0e3c37d06f60b2a0e1c385086e2daa080c16902c6040463e40f7854e03da0c5c16d031506ee2858cf2810f31846828ca71d1a1bbc231406b845201aa03bc2c3058201dc04341b9843a212a04fc4b50966119404f41b582d2371c2398d6e835b1bbc37a8bb10f6a166c77540d39bba034a0d5c7850769069e2f180dd102d065e24c8574830b04b409741818c7e19ac19a868a82d7142c0c6416589160582088c305022105862278798823b131408e41038b26040a0a9c2950b9d05161c189b8826b08842ae8144808711340218ed70f5a087a099c0490f9a35da091c1191865005e00b8e62813f027c24a40f584da03d208dc4fb09fe33c2039c0730f4e0b2a088c30106ce1dc2081c4c51aa903de23f80f881eb083413a85e481bb0dc41b685e481af035c18881a715fe0c4c58440d786e63d4c18840d1833e1a6c278404d809a05e476d40b580ea051204ec1730ea5003e285800f19ce3bdc2fb84490b1a151444c886d04ea01d46fd40838a460f3a03cc1631d2e3942022c50b19cd00c607b8865042602d2012c053054605ec0918e60801f003c7548024801f142c04e8025008a0ea4007808319e1003e219850b008a2fa402e809d004a003c668804d0bee0ea405c817918ae00c403c8c96810710942c6808b089a01ec2fb8e6b017e1244007804d017204c40bc84150a3a0e746bc80d6806304c406a816501ea0af415d865f05c601dc0188083041215da012c02502fd01162858025018630d2016c03b0f350096022850b0b862fa40888cdd013a00946598247005a0f14019805d070a3a041ec8e710de6085423786eb0efe06dc0cc81cb0da2040c0998ee4804b014c06e83c500ba142c5c18b7f02620094668816d1c9e38ec6e086ef0de611b42378d370f0a1bac3bf853712e206dc0b58c9705b6034408d81338e161f0c3d2877d1bc904462948d8d0139042e5ac8b570c3902b612d812f0056307a022c50b1b36337401f807d013a04d41f780ad196614ac114804502163344001829109f619fc0b08cf10203386c64b40ad8a16366c66e81c90202142c05e8c5707de2e1403e809d0bee1bbc69c8c6904d6044403380ad031904462858c571a7221ec0c180631b36337401f8b8500fa011c2fb858d06a204441118cf10046054c64b41119a7221ec0c18c6904d6018c21b87850bee163422685e31c1e1dac29d85470d360f041da8133090a04420b2c0d502e236fa0a9cd410062102410481448293067c3d6409d829217dc2c6850b070a061421b815302fa05a423886ef0dea34e43da8c6919ba05942108f0b192e027433b818119e1054e0c28063086e052428583a9007e01f463e816908e236a46e38d3b0dde0f0400a8511030634e4634826b02a606360088cf082a704e42fb858d089a3a6470781ab035a16ec0a985b6830b05242fb858d0a1605f40b484710dea1ed462b808d08a206340c28cdc831b142c62b814902fa0ea46d480bd0029060625c8180830b3c2c6db8677096e060675a84d882930634285819702fe05f40c085f70b1a142c0f8853302921dec2268d390f0a061467841b1878a05220d6c44d00f61eb476b822b104d06ae22685f708020dac3d684ef1dae1a5c245822b0a3a15e40d0c57f0a8e11820cbc0c302fd0636285817f0172315a0c0cd9719b905fe2858c3482fb142c63e41659a6e12fc22982390eb101e60b282f5031201e20abc1791b91045e098811682a71a6c332850709ce054c1498d79095d054e1a5842e8063023c06a803082931dac0d141459e7a178a053c0391c160e62037c0a700dd050609885cc827f19742bf412f854605ec7314069845204e403480b502a1002e11481390fca) (q (ReplayFast.packedGroup 6 0x31c06485fb07da22d422f84010806014c05280b500ee034c06e40df8036031c61880df015e05ec00d80c9018e055a0aec0391866309c1e28f390a2e3c0a0abc0a5016a2efc2cb82651866309c1e28d5081bf02bc00d8131025e007c2e680c9018e3b1473e8383186e037c60e40d39cd6034c6d883010419006e0b5817f001e06ec00d80af1c3604c472d80310293064405081c30089006e013800f0376052405781311cb6002c70d803101da016c1c180a1008a053c00a843700350526057813102f2396c75c802516c21004409814903e5029e2888213014d044e1c18d2a821f121408740af815e03fe00783ed017502be07f80af18f103fe07f8113015e009c77c847102a71bbc1008cda822702bc0088cde81ff02bc01380e1818e30c2057c0af1902044c0a980af035a17ec063815d03320f140fe81b101fe03840ab41999df233aa09fc1c503e604fc30e415d9df2068c6224153815e32040d680af0226031c0a985fb014a0fb441c84031b520f140ae80b51a35057623886ef1a7236a41e28db304d613ec43c8d1c82a7044c2fd8443015e06b40528c47097202d40f78c44822702bc0dd40ff889a0f1407f40af834202bc0cc81ad1df2054c63d8113086e08040fe877b1d4a133c0ae4153878a31ea089c44d00723be410183ed0bf6107c59f8c19078a080403981b10ef6044c6a9839702a630420d0c0af02f9054e23681c502a502be10485fb035a08140cc805b04060fb42018009034611cc2388dc702d21cbc37786f50a221ed469c80b71df211341c1807d1962000c33d84d907e20fe405781a904d6123c2f181f3034108161048199018e06b405281a3040908260cc81ad089a3be40228207878a14cc3bd87850296121421b805b070616240d441a3878a08040d141b1889a0f140db80ff0dcd06660d88c7f035a05ac0d88207087612e40aec4430bf60fb441c8403070602945a68b51016a31ec1e28f390f720574377877b0f1e212c2ce8198840f05ac0d880c7182506c60d681b1040e05ac0528da9078a02d467441b1840e05ac0d685fb088602941f680c71072100c05a81b11885081e205816b018e02940b581ad088617ec25c81ef040b02d461941ef878a07bc0d141ad83f62f940fd81ad17d908062fd81f987da03f20d6c1fb03f22f9c0f681ad040207ec04884f703fb17ec122840103fa3d3a0d6c20103f602441c18bcd17d613dc0d642038bf60912100c1ed03ff031c0fd8bbe83fb110c75183c101f906b62398dc708e212e40d640fd888603a4200840301f907ee064800a81fb018c21b8d390f0a21ec634818304d603f20fcc1f9014a02d20fccdf301d907de5ea8adf178900f60bc803904b2082c3c186ed1b9a00f473341f58b9a06bc4cf41f188363cd20f7c437070a1d642c0876a83db002c07641a78b123ab207fcea308263ce205ac5fb07ae100c05a40dd986630740e18028816b110c2a280b51d8901ee12d882a80131a6c2018401080a110c00480dd06d501ce2c980fe80ab2fe459d8b3d08360f8c02a80bf087e3d2449e402d888201ea002c02d1969000621e826f0606093c002800100e5055e3bd8ea4809b10f4052804d02ae090c0ea8d4b03bd00f6089803c805f00bc0d340578caa015a00dc249003505962618164817702ec00741e98bf2003a075c3e701d5034e0b880d283cf05b40c841e1870610f42c181e083cb0fdc3fb41e384de105a0f0cebf1c09077e69f814e8217142c08541d58a16078a0c3c50b030d074e2858bb683a3142c69141cf8a162d920e5c50b176907262858c02836b142c68a419f8a16347a0c7c50b19e906362858b82830b142c5bf41678a1630020aac50b17ed05362858c868273142c5e741338a16343a096c50b1a4104a62858c04824b142c67841218a1632aa08fc50b17ad04562858d168203142c5d740fb8a163462076c50b17d1030e2858bde8153142c62b408981da00a2043ccb100520224001407b898e01ea01ac58912ea063a018c447006200d203acda5195d01060e082491a7e01046e540738e8202ba035c0871a15015e02b83a70a4a125c1d1406987ce14b41cf406782523b42025c163191501260088cfa808f3694638400d97822eec0068bc8803b0f4c2238779091a0edc03a801d033e3a74039401d888e1de424689a9002600743a88204807b084c415403187b60eda006c24d001900b601e8db90e3d002e061817f0a1600c40248531005a08a40238d9b001617ac6798c7d0b12093c0aa80028093142c0b5803107d6366c025800b0bd632cc679803d04aa040404c86f70dea1dd43da83bb0b56169c28883f90fb20e92023c17b008d010e4ba86ef1d8100b601680310016366c2ff402d801600c4061800f0006010c28580290062002c2f58cf318fa30d4127802d022a0532021cd8d0ac20492018c0bd004e030c285803101f630d40248043196501261f7825b015100c628583ef19e630d462b8b85001603ec0328139006232cc024806700d606140348e4f19ce31f464b86f5086e35a43da81b4806304e467981df04aa0ec40188c7c81f7142c61a80fb18ae00a40078ed919e903ee285800b005230d4679824f007e17ac0b686810de202643de8cf50dee1bbc37a83f307f237cc3ba87850f6a136467380030b5611b42398089072631f408f8cb2815308a42958132808f) (ReplayFast.packedGroup 6 0x320a024c41b07c203a2005c063001600ee012818e805b045409681cb0039001e00381328017018c00580250091002e1f684411c6205a4025803b0016024477783331b2500ae20d80e900ca00740158441011e35d4263802d0916123c2e4866d08362cb46fb8e82809700ec02a8025014a02cc025403b88820fb471883ed004a0154035803b19c633fc676841b01d217ac0378eef193a000c65c808f005a19ec12a85810ffd01be0b4803b097e006a035c07d003a338a02ac05500c707940054055804a002c2398da9078a33b42168d9f193a33fc00184bf0cf60152025c00b087a0fdc3fa400b801603240258053804a2fba025c04b0016014c24d873f17b5012e0258be480ab05a40a3400b8016012c0aa80531e22002c02980c3001e1cfc094405383da009402980c917dd014e02980c917d9014e064804b17ca05a401d8eef17b6095404c86f70eea2dec001404b83f6014c025838300aa2fac0cd80ee80ab367c0f6405383f62fb4234804b809603240f6404b8722001c5f74043897e026437c80c4806b05a40b180e2805f02340374025800e07c4012402b8b8a06bc5d14025817605ac0bf808b000e108c05f80510016009405283e71df21cb414389bd00ee11d423d851f03ae042c0e781011746033c0af84bf03060412012c0a5004a024400580ca804b001c012844d1e1e0654263881b03ae05fa012c02502fe001c1f38007050e11d423d8007137a108c0228449076e01f404783fa804b003c0dd800702fe027412183e7137a14440928437070a12e41dd803480370e1402140178e06044a003c0a501ea02d4003400d97d601e45e94007800e17ec01380070bf6005c006803f000e07a42f581b501f619ec0d34017800e17ec006800703d202bc00b8e1b003606340c281bb03da02843dc80e71ca1006e0058014802f002c00a800703d20034005818d030a04940f68003003608d403981e6800f03fc0068091015e029407a844307da005c10188b50802002409880c91c36001c144828b056e0b04307861700ee1a1c029822d0bba00941bf826901ae33545d0806317490096098817b069e03e40d98736800f03d400b8203001a032400488b5016e02bc00380dd195a00ac0a980248057001c07a8017001a02bc05b82030012037470d80c9026200ac6758091024632b474086f70eea024413486910006022404386cb12b500ae0fe80631945001e07a8017001a02bc06488b5014a034c0038153012202bc0128f2b03720152012c0af109603c402a4007814a034c70d8025000e00ac675400787da386c05280d3004a04c40bd80f70886080c20081070122032420180b709223a043778d39000e0f440de8697038e187434387430a8e143c288822f04ca11b411d402b84aa32c2003c131030606cc003826b0bca00bc086865f05da0a7a003c0ab0dc6001c0fb402583fa07e43778e81013e0954025401781ea0fb441c8401015e005c0b881370049005e07a83ed1072100c0648017088600340358ca319c200ac727406b81ea005c00680af014a093c06c818b012e1bbc69c810300d5036612780c902623a04377813500c7093c74086ef0f0a34e434883ed1072100c2218091086e018c79c8c69024e09ac2f185e504ce044429d83b5090a257c2568551081a28fc079834c804b0fb441c8403080204c422180d90326037c6d8401780fa03d41f680af02621714064800d002e03f40128ce11e5603c43778d390206329c6ef8d0a8207029473b887a81e338bc4258bdc804b024410e80af025e007c012817b17ca212c3778d390206336a00bc0f507da20e420180af0192110c00680fd002e027c015c6ef1a7200ac69c8f3910f62f640c48c08813f00fc078402b97fa32a43fd8d1a802f02bc00680f501fa0fb441c84030192110c0528017013e00ac3778135992a377c674402b9cd200aa04fc0af0262003421b806300561bbc3798d390f0a3ce43bf8c6904d6178c29d83b5090a12b42368e0517b500ae01f8e2f1916008c65a4017807e0fb441c8403116a04c40bd844300a60a8c721812f08da00ac04f899d0de61dfc1cd8511026a005a081c87b18d2060c13581bd16b6071a07ec3ed1072100c2008131088603540a880d902ee037e06f870f0419010e21b804281eb003405dc00b014a0244065401b8376005400d4073815e00340058e4308da01cc27d819e80e7093c00a8e7080371ee40a7400d81763be400d80bb1b3e006c2fd801b018e30c400d80c71872006c05d800d0406100c06380f508860572006c01b017601cc0578e1b0192031c0064073803617ec00d80c71862006c0638c33015e04c400d83ed0176040c01c817b01ee110c1e280fd00e61dec343839708da09da081c1ff003503d605780530176006c06480a51b3e3be42fd8203116a02dc004807701a603760e284911c361dc4348823d02061872006cef91b3e2f1421b800c81a7014c0648ef90bf622d403b82030012100c05b81c507da1244221813102f603dc0128e430c3a07cc34b825301ea0f442ef85e50932069433440bb81a6006c06383ed017630e2069c01b01c2006c05280b50036031c06980dd088617ec1f6845f0806057206cc17101b1037e1f685c50596197c23b895e81bb006c06380df01a639941c180c9178e2ef45e0843b0972145c340803481a702bc06f801b0886))) (q (ReplayFast.packedGroup 6 0x3e050818f008a005425f808503d5002603e80170d2e06745d1800f003605940044017833a2e8c007801b1b0a13142618009802e0022007c0c1001e00f200ec035030d006e060800f0102009c0ce8ba3023a059403e852d00350036006817e803706740b2811d00fa2e8c5998e5504e204ac00d844f07ce2cb407583a508020dac2a084ef1b22065a00dcba3003214b407280ea802f01b4009801f033a2e8c227813b002e01f401740178d3603441b5849f0741002601080130a5a076c3fc80ea800f000c27d80170cf6032401c803300120074064803907da20e477c801b078a001a004c00309f6005c1f6803100fa00ac01d88390bf6002400d8029080236a43dc8e3b1b82041c016802508da14440f98491129e04fc2bc865f0a8e184201dc0030cf6032401c8033003b00ec00e403d8102009a015c003005613ec09284fb088a005a015c44f08820012008c011002d00a6064824f007205b4014884b0dee058c0b4815b080200f401581f5005900f636c816302d200b4015840102ee0bcc2c281c10049006e20d801a807717b40d340018002316a01cc001179500c60008b48805b0004624402b8002312a012c0011899008e0008c0c803b000462e401b8002314a00bc00118b1001e0008c54800b02a4000c001018e001a000c0050022000461b400782d60016000801702fe005c0028383003a10f40fd80ed00b600e4003804d02fa11cc00d80a1097e033c0af858b1b1611540c887210e8a1b6c78e84530466077a00dc1fb01da10b40b980db008a37240668b2b0382053a003c1fb002e03b400e8005014a06ec2c18007009e008c0508e1b085a05cc0b7817d008a005417982070a660ff43c080a30db2075400d4023803a005c0dd858303f610f40028383097e384c04d87910eb21f5c390877f0f62008c0be847302be268c0a2858709b20f0400a81830b3e3232011c017037600140fd80ed027a001c03e8031002a00f40a44007803a005c0dd8583000a07ec076805b087a01f41c1814f0046028425f81e10f2211cc3bf817d000e354a011c14f0706386c06d817d019a010200ec0170075006e121823e802f031c22080050002005c01c801b087a367c1f68c390b06007461983c50046307470d8d75182612142998d7f0295008e1c18001097e384c0a287910f0e304c3bf8acf0262043c1cb401d800230e42c1800500fa10f41c1842d006230740338c13097e11cc3ac87b10956136200dc001004a30ea00bc00101922efa002c001002e03240638bbf004a001400b801b018e0004064804900ca007473e80231876367c01b81bf000210f46098c33183a30e400180cf070a12fc2c1809b0eb61b6c3ba82dd039a2dea011c005002e031c0008eef184d006e1f081950055005e002800102fe3bcc00b807d003a011200bc01700760f7c0a74017802e365c0dd4017800205fa002c02701c2000600081fb000a367c05d400b88fa020a003c0310029000600081bb000e002c67081bf1901001e00b807d000d005e0058c80800f07ec5f68b8d172207ec0028e1b0062326c0318cea8003000401281fb17de005c0058c83000e06fc6714017802e002c641800703b207ec002800707aa3adc246813109661544792846d006215745dc8f190e5e2db200bc00b190633b40fd80051c362e4c5cb80631939001e00b8007004a07ec0948b930396074c005814d000a386c09080630062045200bc1fb000a0094005814d025200cc5c981d309b600b470d843700aa12fc4988163124a01cc1e08de100360742006c24f03750016011800102d600fc0df8005001a008c67c801719c100fe002800b007e3202002c16b001a008c0058005037e126c02340058046014c025807500d601840b68cd302820012030cb8b02d601d40258061001a008c21e8e4f0a0224940c180731a820f040374075801a008c005801718fd01ce019805b00161ba437e807e80d7014c00680170045012e025800d0046005c64c40538096324c0068023087a078c005805300d6050463c406b801a01d40114053849600a2025c00d0066008c6d08930801b002c006813902ce008c0298189023e3d1c0aa80931db2012c0614053800207242c5826f001604e421e80b10aa61c0c061853502260552006c00d17ce00fc0ec8bec807f0004011400d801a2fb40118385087a160c5f584b90f1e389a006c06b00e61bf4492814300a6393c740815b048604c401f83ed0bfa383420487c7050a14441cd846d01f206046d8800c80a7014c5f240739bfa008a035c00b1799014e00581bf1799005e21e858b002e1fda011c0250046002c6414023804a008c0c7404b82820642011c02500463274012804b00d601cc671805300ee33fc7178cb880ef12e421d86ef19fe0e0c4ba405380a60094025806b19c6050403b81191c9d01de06a81710262398c150814103261bbc69c8ee103060dfc0de407383b20094676805300b601ac011804b004a2e4c0398ce3078a01dc5b382350262056c1bc80ad014e01ea03bc3c517262e5c11a8141023101ce6718c9d1972369c770818302e20fb44cf806f881238c2035c02519f5008e02980250066016c0118cfa80c700cc49886f30dd61bbc69c800b086e06dc46684dc8097014c012803300b6002c0258023191206fc096404b8016012c02ac121037e31b2025c00b1e8e) (q (ReplayFast.packedGroup 4 0x2f40768033001a003c0228027002a002c02f817d1c3602840b18042801700240078045086a0e140068027017a005401e800b1bee092c0c8858b048e05d40a780a1097e05143c8817d0efe045a007c00900160674007400d8012113c00580130cda02342628db7017202f4076800d02fe00cc04a86f70eea06ec0018b7b031d004e0048ef1001602e40b280bd01da194403e869f07ba007c009802100b2006400b8b2d080210840b084850a5a0f9c6c683a51b06143c29d8045003a00340bf8f210dde1e141da8435031d00662018b2c801f01c41ee869f098a26a2005c0091b0a13140ce800b0bfe0dac05c84f1091a12142098109017a03b40c78045014205fc02e84350066003c03e819d1746059428e844f011a077403480191b06163c29d801b1261002e004819d09e212342428d85098a12dc209810906d62e8c0b280bd01da01f4227808d0006063c02280a100ba00940a780370052009c00581bb1e861f2c0ee8b7b00a209540bf400b801202f403e8165033a2e8c1b58d85082613142788485091a042405080ed008a0174012814f006e00a401383850172002c0bf801d166205f2014c045031e020400a80b91d0e05fc3c3851d02c6249471585ba804b12142628057001f003c013401b83561bba00bc19d098e04240ac8f010601) (ReplayFast.packedGroup 1 0x3000a000408d400581820044000c0011b3e0012000c009000a002c0048005000e0002005c0c7004500160028009818202e40bf8009031e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23519 : (runProg 6 (evenMask 217) (s23519,get4 s23519 0) p23519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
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
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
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
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h46 h48 h52 h72 h80 h85 h88 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3907,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),Z4994,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),Z6858,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z166 u8 8),Z4236,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5181,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2163,(R (R Z7235 u24 24) u88 88),Z2163,Z2163⟩,(R u46 Z3178 46)⟩,⟨⟨Z512,Z4416,Z512,Z512⟩,⟨(R Z1495 u85 85),Z5630,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u48 (R (R Z2460 u16 16) u44 44) 48),(R (R (R Z7686 u24 24) u88 88) u128 128),(R u48 (R (R Z2460 u16 16) u44 44) 48),(R u48 (R (R Z2460 u16 16) u44 44) 48)⟩,Z3386⟩,⟨⟨(R Z722 u110 110),Z4608,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1659,(R (R Z6462 u24 24) u88 88),Z1659,Z1659⟩,Z2700,Z3639⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1019 116),Z5061,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1937 101),Z6922,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 Z289 72),Z4280,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1347,Z5255,Z1347,Z1347⟩,⟨(R u108 Z2259 108),Z7343,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4466,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1513,Z5788,Z1513,Z1513⟩,⟨(R u116 Z2571 116),Z7810,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3449⟩,⟨⟨Z765,Z4680,Z765,Z765⟩,⟨Z1760,Z6494,Z1760,Z1760⟩,Z2766,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5098,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1986 101),Z6998,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4324,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1384 91),Z5358,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z7522,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3279⟩,⟨⟨Z630,Z4514,Z630,Z630⟩,⟨Z1541,(R (R Z6054 u24 24) u88 88),Z1541,Z1541⟩,(R u116 Z2621 116),Z3519⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4722,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1818,Z6720,Z1818,Z1818⟩,Z2805,Z3783⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4174,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5124,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z7128,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3105⟩,⟨⟨Z472,Z4368,Z472,Z472⟩,⟨(R u91 Z1421 91),Z5471,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u48 Z2389 48),(R (R Z7649 u24 24) u88 88),(R u48 Z2389 48),(R u48 Z2389 48)⟩,Z3337⟩,⟨⟨Z679,Z4552,Z679,Z679⟩,⟨(R u91 Z1584 91),Z6257,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2684 116),Z3591⟩,⟨⟨Z911,Z4918,Z911,Z911⟩,⟨(R u108 Z1855 108),Z6803,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2854,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4052,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),Z5000,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),Z6875,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z191,Z4248,Z191,Z191⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5195,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2195 u44 44),Z7285,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u27 Z531 27),Z4426,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1500,Z5661,Z1500,Z1500⟩,⟨(R u121 Z2519 121),(R Z7696 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3417⟩,⟨⟨Z739,Z4616,Z739,Z739⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6474 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u37 (R u21 Z2710 21) 37),Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4112,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1031 116),Z5068,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1958,Z6948,Z1958,Z1958⟩,(R u57 Z2952 57)⟩,⟨⟨Z320,Z4298,Z320,Z320⟩,⟨Z1353,Z5300,Z1353,Z1353⟩,⟨(R u108 Z2269 108),Z7367,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u48 Z3267 48)⟩,⟨⟨(R u80 Z596 80),Z4476,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1525,Z5961,Z1525,Z1525⟩,(R u116 Z2579 116),Z3463⟩,⟨⟨Z776,Z4690,Z776,Z776⟩,⟨Z1765,Z6538,Z1765,Z1765⟩,(R Z2778 u38 38),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1102 21),Z5105,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1996 101),(R (R Z7041 u24 24) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4334,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1389 91),Z5425,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z7543,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u48 Z3283 48)⟩,⟨⟨(R Z642 u5 5),Z4524,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1545,(R (R Z6124 u24 24) u88 88),Z1545,Z1545⟩,(R u116 Z2630 116),Z3564⟩,⟨⟨Z883,Z4730,Z883,Z883⟩,⟨Z1831,Z6728,Z1831,Z1831⟩,Z2819,Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4182,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),Z5133,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2106 121),Z7178,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3137 121)⟩,⟨⟨Z480,Z4378,Z480,Z480⟩,⟨(R u91 Z1425 91),Z5526,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2425,(R (R Z7655 u24 24) u88 88),Z2425,Z2425⟩,Z3352⟩,⟨⟨(R u46 Z689 46),Z4572,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u91 Z1591 91),(R (R Z6354 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2688 116),Z3599⟩,⟨⟨Z930,Z4931,Z930,Z930⟩,⟨(R u108 Z1859 108),(R (R Z6821 u24 24) u88 88),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2858,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4072,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z985,Z5044,Z985,Z985⟩,⟨(R u101 Z1899 101),Z6903,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z247,Z4258,Z247,Z247⟩,⟨Z1307,Z5235,Z1307,Z1307⟩,⟨(R u108 Z2205 108),(R (R Z7332 u24 24) u88 88),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z560,Z4448,Z560,Z560⟩,⟨Z1504,Z5693,Z1504,Z1504⟩,⟨Z2541,Z7766,Z2541,Z2541⟩,Z3436⟩,⟨⟨(R u80 Z752 80),Z4638,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1712,(R (R Z6483 u24 24) u88 88),Z1712,Z1712⟩,(R u101 Z2738 101),Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4120,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1046 21),Z5075,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1962 37),(R (R Z6972 u24 24) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4306,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1365 27),Z5323,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2273 108),(R (R Z7503 u24 24) u88 88),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3271⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4498,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1530,Z5993,Z1530,Z1530⟩,(R u116 Z2583 116),Z3495⟩,⟨⟨(R u80 Z809 80),Z4704,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1788,Z6581,Z1788,Z1788⟩,Z2794,Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,Z5110,Z1112,Z1112⟩,⟨(R u101 Z2000 101),(R (R Z7107 u24 24) u88 88),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u1 Z417 1),Z4352,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1397 27),Z5437,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 Z2339 46),(R (R Z7635 u24 24) u88 88),(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3321⟩,⟨⟨Z665,Z4536,Z665,Z665⟩,⟨Z1550,(R (R Z6187 u24 24) u88 88),Z1550,Z1550⟩,(R u116 Z2675 116),Z3570⟩,⟨⟨Z896,Z4907,Z896,Z896⟩,⟨(R u108 Z1846 108),(R Z6763 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2833,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4196,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5152,Z1193,Z1193⟩,⟨(R u46 Z2134 46),(R (R Z7203 u24 24) u88 88),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u121 Z3144 121)⟩,⟨⟨Z501,Z4386,Z501,Z501⟩,⟨Z1446,Z5579,Z1446,Z1446⟩,⟨(R Z2431 u112 112),(R (R Z7662 u24 24) u88 88),(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3373⟩,⟨⟨(R u80 Z698 80),Z4582,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1598 91),(R (R Z6450 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2692 116),Z3614⟩,⟨⟨Z934,Z4947,Z934,Z934⟩,⟨(R u37 Z1879 37),(R (R (R Z6828 u24 24) u88 88) u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2867,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4080,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z5054,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨(R u101 Z1904 101),Z6908,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4266,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1330,Z5245,Z1330,Z1330⟩,⟨(R u108 Z2252 108),(R (R Z7338 u24 24) u88 88),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3253⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4458,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1508,Z5700,Z1508,Z1508⟩,⟨(R Z2562 u52 52),(R Z7775 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3443⟩,⟨⟨(R u80 Z757 80),Z4646,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1735 u38 38),(R (R (R Z6489 u24 24) u88 88) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2754,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1057 21),Z5085,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1972 37),(R (R Z6979 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4314,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1379 91),Z5340,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7510 u24 24) u88 88),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3275⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4506,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1537,Z6009,Z1537,Z1537⟩,Z2592,Z3512⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4714,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1813,Z6702,Z1813,Z1813⟩,Z2801,Z3756⟩⟩,⟨⟨⟨Z88,Z4156,Z88,Z88⟩,⟨Z1138,Z5118,Z1138,Z1138⟩,⟨(R u72 Z2047 72),(R (R Z7113 u24 24) u88 88),(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u65 Z443 65),Z4360,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1401 27),Z5444,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R (R Z7642 u24 24) u88 88) u128 128),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3326⟩,⟨⟨Z670,Z4544,Z670,Z670⟩,⟨(R u27 Z1564 27),Z6204,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2679 116),Z3577⟩,⟨⟨Z907,Z4912,Z907,Z907⟩,⟨Z1851,Z6776,Z1851,Z1851⟩,Z2840,Z3823⟩⟩,⟨⟨⟨Z141,Z4206,Z141,Z141⟩,⟨(R (R Z1197 u85 85) u88 88),Z5167,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2152,(R (R Z7228 u24 24) u88 88),Z2152,Z2152⟩,(R u46 Z3166 46)⟩,⟨⟨Z508,Z4408,Z508,Z508⟩,⟨Z1470,Z5593,Z1470,Z1470⟩,⟨(R u48 (R u46 Z2437 46) 48),(R (R Z7679 u24 24) u88 88),(R u48 (R u46 Z2437 46) 48),(R u48 (R u46 Z2437 46) 48)⟩,Z3380⟩,⟨⟨(R u80 Z708 80),Z4590,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z6456 u24 24) u88 88),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u116 Z2696 116),Z3620⟩,⟨⟨(R u27 Z945 27),Z4983,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1885 37),Z6845,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2888,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z970 91),Z4996,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),Z6860,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z167 u8 8),Z4240,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5184,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2168 u110 110),(R (R Z7236 u24 24) u88 88),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3193⟩,⟨⟨(R u27 Z515 27),Z4420,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1496,Z5644,Z1496,Z1496⟩,⟨Z2488,(R (R (R Z7687 u24 24) u88 88) u128 128),Z2488,Z2488⟩,Z3390⟩,⟨⟨Z724,Z4610,Z724,Z724⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6463 u24 24) u88 88),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2703 37),Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1025 116),Z5064,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1938 101),Z6924,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z298,Z4290,Z298,Z298⟩,⟨Z1350,Z5256,Z1350,Z1350⟩,⟨(R u108 Z2263 108),Z7350,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u80 Z592 80),Z4468,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1515,Z5829,Z1515,Z1515⟩,⟨Z2573,Z7815,Z2573,Z2573⟩,Z3451⟩,⟨⟨Z766,Z4682,Z766,Z766⟩,⟨Z1761,Z6497,Z1761,Z1761⟩,(R Z2774 u38 38),Z3697⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5100,Z1095,Z1095⟩,⟨(R u101 Z1987 101),Z7004,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4326,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1385 91),Z5360,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),Z7526,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u48 Z3280 48)⟩,⟨⟨Z634,Z4516,Z634,Z634⟩,⟨Z1542,Z6070,Z1542,Z1542⟩,(R u116 Z2623 116),Z3524⟩,⟨⟨(R u65 Z859 65),Z4724,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1819,Z6721,Z1819,Z1819⟩,Z2806,Z3784⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4176,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5125,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2086,Z7174,Z2086,Z2086⟩,(R u57 Z3112 57)⟩,⟨⟨Z473,Z4370,Z473,Z473⟩,⟨(R u91 Z1422 91),Z5479,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u48 Z2392 48),(R (R Z7650 u24 24) u88 88),(R u48 Z2392 48),(R u48 Z2392 48)⟩,Z3339⟩,⟨⟨(R u46 Z680 46),Z4566,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1585 91),Z6261,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2685 116),Z3593⟩,⟨⟨Z920,Z4919,Z920,Z920⟩,⟨(R u116 Z1856 116),(R (R Z6818 u24 24) u88 88),(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2855,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4062,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z979 91),Z5027,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),Z6876,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4252,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5196,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2197 108),(R (R Z7308 u24 24) u88 88),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u91 Z554 91),Z4428,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1501,Z5666,Z1501,Z1501⟩,⟨(R u121 Z2523 121),Z7736,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3432⟩,⟨⟨(R Z747 u16 16),Z4618,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6475 u24 24) u88 88),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u37 (R u21 Z2716 21) 37),Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1035 116),Z5070,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1959 37),Z6949,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4300,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1355,Z5304,Z1355,Z1355⟩,⟨(R (R u108 Z2270 108) u112 112),Z7375,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3268⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4480,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1526,Z5965,Z1526,Z1526⟩,(R u116 Z2580 116),Z3465⟩,⟨⟨(R u80 Z804 80),Z4692,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1773,Z6564,Z1773,Z1773⟩,(R Z2779 u38 38),Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1103 21),Z5106,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1997 101),(R (R Z7056 u24 24) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4336,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1393 91),Z5429,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R Z7560 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u48 Z3284 48)⟩,⟨⟨(R Z643 u5 5),Z4530,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1546,Z6177,Z1546,Z1546⟩,Z2632,Z3566⟩,⟨⟨Z887,Z4732,Z887,Z887⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6736 u24 24) u88 88),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z2824,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4184,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z5135,Z1148,Z1148⟩,⟨Z2112,Z7180,Z2112,Z2112⟩,(R u121 Z3138 121)⟩,⟨⟨Z481,Z4380,Z481,Z481⟩,⟨(R u91 Z1427 91),Z5529,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,(R (R Z7657 u24 24) u88 88),Z2427,Z2427⟩,Z3353⟩,⟨⟨(R u46 Z690 46),Z4576,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u91 Z1592 91),Z6369,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2689 116),Z3602⟩,⟨⟨Z931,Z4935,Z931,Z931⟩,⟨(R u116 Z1860 116),(R (R Z6824 u24 24) u88 88),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2859,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5045,Z989,Z989⟩,⟨(R u101 Z1901 101),(R (R Z6905 u24 24) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4260,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1324,Z5241,Z1324,Z1324⟩,⟨Z2209,(R (R Z7333 u24 24) u88 88),Z2209,Z2209⟩,Z3211⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨Z1505,Z5695,Z1505,Z1505⟩,⟨Z2547,Z7771,Z2547,Z2547⟩,Z3437⟩,⟨⟨(R u80 Z753 80),Z4640,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1726,(R (R Z6485 u24 24) u88 88),Z1726,Z1726⟩,(R u101 Z2740 101),Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4122,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1047 21),Z5076,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1969 37),(R (R Z6973 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z326 u5 5),Z4308,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1374 27),Z5327,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R u108 Z2274 108) u112 112),(R (R Z7504 u24 24) u88 88),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R u48 Z3272 48)⟩,⟨⟨Z605,Z4500,Z605,Z605⟩,⟨Z1532,Z5994,Z1532,Z1532⟩,Z2584,Z3496⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4706,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1789,Z6589,Z1789,Z1789⟩,Z2795,Z3743⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4150,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,Z5112,Z1113,Z1113⟩,⟨Z2011,(R (R Z7108 u24 24) u88 88),Z2011,Z2011⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z434 65),Z4354,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1398 27),Z5439,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u48 (R u46 Z2341 46) 48),(R (R Z7638 u24 24) u88 88),(R u48 (R u46 Z2341 46) 48),(R u48 (R u46 Z2341 46) 48)⟩,Z3322⟩,⟨⟨Z666,Z4538,Z666,Z666⟩,⟨Z1551,Z6197,Z1551,Z1551⟩,(R u116 Z2676 116),Z3572⟩,⟨⟨Z898,Z4908,Z898,Z898⟩,⟨(R u116 Z1847 116),(R (R Z6767 u24 24) u88 88),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2834,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4198,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,Z5155,Z1194,Z1194⟩,⟨(R u46 Z2135 46),Z7205,(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R u121 Z3149 121)⟩,⟨⟨Z504,Z4390,Z504,Z504⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨(R Z2432 u112 112),(R (R Z7664 u24 24) u88 88),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3375⟩,⟨⟨(R u80 Z699 80),Z4584,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1606,(R (R Z6451 u24 24) u88 88),Z1606,Z1606⟩,(R u116 Z2693 116),Z3615⟩,⟨⟨Z935,Z4949,Z935,Z935⟩,⟨(R u37 Z1880 37),Z6829,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2873,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1013 u52 52),Z5057,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1932 101),Z6909,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u72 Z284 72),Z4270,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1331,Z5248,Z1331,Z1331⟩,⟨(R u108 Z2253 108),(R (R Z7340 u24 24) u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3257⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4460,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1509,Z5705,Z1509,Z1509⟩,⟨(R Z2563 u52 52),Z7788,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3445⟩,⟨⟨(R u80 Z758 80),Z4648,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1737 u38 38),(R (R (R Z6490 u24 24) u88 88) u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2758,Z3689⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4128,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 Z1060 21),Z5086,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u37 Z1973 37),(R (R Z6980 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u72 Z383 72),Z4316,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1380 91),Z5347,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R (R Z7511 u24 24) u88 88) u128 128),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R u48 Z3276 48)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4508,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1538,Z6018,Z1538,Z1538⟩,Z2594,Z3514⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4716,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1814,Z6715,Z1814,Z1814⟩,Z2802,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4158,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,Z5119,Z1139,Z1139⟩,⟨(R u72 Z2053 72),(R (R Z7115 u24 24) u88 88),(R u72 Z2053 72),(R u72 Z2053 72)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z455,Z4362,Z455,Z455⟩,⟨(R u27 Z1402 27),Z5448,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R (R Z7643 u24 24) u88 88),Z2382,Z2382⟩,Z3327⟩,⟨⟨Z671,Z4546,Z671,Z671⟩,⟨(R u27 Z1565 27),(R (R Z6245 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2680 116),Z3578⟩,⟨⟨Z908,Z4913,Z908,Z908⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z6794 u24 24) u88 88),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2841,Z3824⟩⟩,⟨⟨⟨Z161,Z4214,Z161,Z161⟩,⟨(R (R Z1198 u85 85) u88 88),Z5170,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u108 Z2157 108),(R (R Z7229 u24 24) u88 88),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u46 Z3172 46)⟩,⟨⟨Z509,Z4410,Z509,Z509⟩,⟨Z1476,Z5595,Z1476,Z1476⟩,⟨(R u48 (R u46 Z2438 46) 48),(R (R Z7680 u24 24) u88 88),(R u48 (R u46 Z2438 46) 48),(R u48 (R u46 Z2438 46) 48)⟩,Z3382⟩,⟨⟨(R u80 Z709 80),Z4600,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1635 80),(R (R Z6457 u24 24) u88 88),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u116 Z2697 116),Z3632⟩,⟨⟨(R u27 Z951 27),Z4985,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6851,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u116 Z2891 116),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4050,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z971 91),Z4997,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1893 101),Z6861,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u72 Z173 72),Z4244,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5185,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2170,(R (R (R Z7237 u24 24) u88 88) u128 128),Z2170,Z2170⟩,Z3202⟩,⟨⟨(R u27 Z518 27),Z4422,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1498 u85 85),Z5645,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2490 57),Z7688,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3413⟩,⟨⟨Z735,Z4612,Z735,Z735⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6464 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u37 Z2706 37),Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z5065,Z1029,Z1029⟩,⟨(R u101 Z1941 101),(R Z6931 u128 128),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z300,Z4292,Z300,Z300⟩,⟨Z1351,Z5290,Z1351,Z1351⟩,⟨(R u108 Z2264 108),Z7351,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3263⟩,⟨⟨Z593,Z4470,Z593,Z593⟩,⟨Z1518,Z5854,Z1518,Z1518⟩,Z2577,Z3460⟩,⟨⟨Z768,Z4684,Z768,Z768⟩,⟨Z1762,Z6498,Z1762,Z1762⟩,(R Z2776 u38 38),Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1100 21),Z5102,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1988 101),Z7006,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u72 Z392 72),Z4328,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1387 91),Z5403,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),Z7531,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u48 Z3281 48)⟩,⟨⟨Z637,Z4518,Z637,Z637⟩,⟨Z1543,(R (R Z6121 u24 24) u88 88),Z1543,Z1543⟩,(R u116 Z2626 116),Z3525⟩,⟨⟨(R u65 Z866 65),Z4726,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1822,Z6722,Z1822,Z1822⟩,Z2807,Z3786⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4178,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5128,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),(R (R Z7176 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3132 121)⟩,⟨⟨Z475,Z4374,Z475,Z475⟩,⟨(R u91 Z1423 91),Z5516,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2420,(R (R (R Z7651 u24 24) u88 88) u128 128),Z2420,Z2420⟩,Z3341⟩,⟨⟨(R u46 Z681 46),Z4568,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1586 91),Z6264,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2686 116),Z3595⟩,⟨⟨Z921,Z4921,Z921,Z921⟩,⟨Z1857,(R (R Z6819 u24 24) u88 88),Z1857,Z1857⟩,Z2856,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4064,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),Z5034,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1897 101),(R (R Z6889 u24 24) u88 88),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4254,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5203,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2201 108),Z7309,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u91 Z557 91),Z4432,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1502,Z5667,Z1502,Z1502⟩,⟨(R u121 Z2529 121),Z7745,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3433⟩,⟨⟨(R Z749 u16 16),Z4620,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6481 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2729 101),Z3658⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),Z5071,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1960 37),Z6951,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4302,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1356,Z5305,Z1356,Z1356⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z7501 u24 24) u88 88),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3269⟩,⟨⟨(R u80 Z602 80),Z4492,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1527,(R (R Z5981 u24 24) u88 88),Z1527,Z1527⟩,(R u116 Z2581 116),Z3488⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4698,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1785,Z6570,Z1785,Z1785⟩,Z2790,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4144,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1104 21),Z5107,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1998 101),(R (R Z7083 u24 24) u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z406,Z4346,Z406,Z406⟩,⟨Z1394,Z5431,Z1394,Z1394⟩,⟨(R u48 (R u46 Z2332 46) 48),(R (R Z7633 u24 24) u88 88),(R u48 (R u46 Z2332 46) 48),(R u48 (R u46 Z2332 46) 48)⟩,Z3317⟩,⟨⟨(R Z644 u5 5),Z4532,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1548,(R (R Z6185 u24 24) u88 88),Z1548,Z1548⟩,Z2646,Z3568⟩,⟨⟨Z890,Z4904,Z890,Z890⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6752 u24 24) u88 88),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z2827,Z3811⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4186,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1160 21),Z5136,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2117,Z7186,Z2117,Z2117⟩,(R u121 Z3142 121)⟩,⟨⟨Z484,Z4382,Z484,Z484⟩,⟨(R u91 Z1428 91),Z5572,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2429 u112 112),(R (R Z7658 u24 24) u88 88),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3359⟩,⟨⟨(R u46 Z691 46),Z4578,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1596 91),Z6394,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2690 116),Z3603⟩,⟨⟨Z932,Z4939,Z932,Z932⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6826 u24 24) u88 88),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z2861,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4076,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,Z5048,Z1003,Z1003⟩,⟨(R u101 Z1902 101),Z6906,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4262,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1328,Z5242,Z1328,Z1328⟩,⟨Z2222,(R (R Z7334 u24 24) u88 88),Z2222,Z2222⟩,Z3219⟩,⟨⟨Z567,Z4454,Z567,Z567⟩,⟨Z1506,Z5696,Z1506,Z1506⟩,⟨Z2558,Z7773,Z2558,Z2558⟩,Z3439⟩,⟨⟨(R u80 Z754 80),Z4642,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1733 u38 38),(R (R Z6486 u24 24) u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R Z2748 u85 85),Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4123,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1049 21),Z5082,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 Z1970 37),(R (R Z6974 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u72 Z334 72),Z4310,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1377 27),Z5328,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R Z7507 u24 24) u88 88),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3273⟩,⟨⟨(R u108 Z606 108),Z4502,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1533,Z5997,Z1533,Z1533⟩,Z2586,Z3508⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4708,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1791,Z6622,Z1791,Z1791⟩,Z2797,Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4152,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5113,Z1114,Z1114⟩,⟨(R u48 Z2028 48),(R (R Z7109 u24 24) u88 88),(R u48 Z2028 48),(R u48 Z2028 48)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z437 65),Z4356,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1399 27),Z5441,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u48 (R u46 Z2342 46) 48),(R (R Z7640 u24 24) u88 88),(R u48 (R u46 Z2342 46) 48),(R u48 (R u46 Z2342 46) 48)⟩,Z3323⟩,⟨⟨Z668,Z4540,Z668,Z668⟩,⟨(R u27 Z1554 27),Z6201,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2677 116),Z3574⟩,⟨⟨Z901,Z4909,Z901,Z901⟩,⟨(R u108 Z1849 108),Z6770,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2837,Z3818⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4200,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5162,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2145 108),Z7207,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3155⟩,⟨⟨Z506,Z4398,Z506,Z506⟩,⟨(R u21 Z1455 21),Z5588,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2433 u112 112),(R (R Z7665 u24 24) u88 88),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3376⟩,⟨⟨(R u80 Z700 80),Z4586,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6452 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u116 Z2694 116),Z3616⟩,⟨⟨Z936,Z4967,Z936,Z936⟩,⟨(R u37 Z1882 37),Z6839,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z2881 u24 24) u52 52),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4084,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z5059,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨(R u101 Z1934 101),(R (R Z6920 u24 24) u88 88),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u72 Z285 72),Z4272,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1344,Z5252,Z1344,Z1344⟩,⟨(R u108 Z2257 108),(R (R Z7341 u24 24) u88 88),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z589 u44 44),Z4462,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,Z5759,Z1510,Z1510⟩,⟨(R u116 Z2568 116),(R Z7795 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3446⟩,⟨⟨(R u80 Z759 80),Z4674,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1755,(R (R (R Z6491 u24 24) u88 88) u128 128),Z1755,Z1755⟩,Z2760,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4130,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5093,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1974 37),(R (R (R Z6981 u24 24) u88 88) u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4318,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1381 91),Z5349,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7512,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3277⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨Z1539,Z6020,Z1539,Z1539⟩,(R Z2616 u52 52),Z3515⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4718,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1815,Z6717,Z1815,Z1815⟩,Z2803,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4168,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,Z5121,Z1140,Z1140⟩,⟨(R u72 Z2056 72),(R (R Z7116 u24 24) u88 88),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z459,Z4364,Z459,Z459⟩,⟨(R u27 Z1403 27),Z5452,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u48 Z2385 48),(R (R Z7644 u24 24) u88 88),(R u48 Z2385 48),(R u48 Z2385 48)⟩,Z3331⟩,⟨⟨Z676,Z4548,Z676,Z676⟩,⟨(R u27 Z1570 27),(R (R Z6246 u24 24) u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2682 116),Z3579⟩,⟨⟨Z909,Z4915,Z909,Z909⟩,⟨(R u108 Z1853 108),Z6796,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2850,Z3830⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4220,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1199 u88 88),Z5178,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2158 108),(R (R Z7230 u24 24) u88 88),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3173⟩,⟨⟨Z510,Z4412,Z510,Z510⟩,⟨Z1483,Z5596,Z1483,Z1483⟩,⟨(R u48 Z2443 48),(R (R (R Z7681 u24 24) u88 88) u128 128),(R u48 Z2443 48),(R u48 Z2443 48)⟩,Z3384⟩,⟨⟨(R u80 Z711 80),Z4602,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u80 Z1644 80),(R (R Z6458 u24 24) u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u116 Z2698 116),Z3633⟩,⟨⟨(R u27 Z954 27),Z4986,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z6853,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u116 Z2897 116),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4051,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),Z4999,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),(R Z6862 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u72 Z186 72),Z4246,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5190,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),Z7270,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u27 Z522 27),Z4424,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1499 u85 85),Z5650,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2516 121),Z7694,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3415⟩,⟨⟨Z738,Z4614,Z738,Z738⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6473 u24 24) u88 88),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u37 Z2708 37),Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4110,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1030 116),Z5067,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1957 u110 110),(R (R Z6947 u24 24) u88 88),(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u57 Z2950 57)⟩,⟨⟨Z317,Z4296,Z317,Z317⟩,⟨Z1352,Z5298,Z1352,Z1352⟩,⟨(R u108 Z2265 108),Z7353,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3265⟩,⟨⟨(R u108 Z595 108),Z4472,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1519,Z5866,Z1519,Z1519⟩,(R u116 Z2578 116),Z3462⟩,⟨⟨Z770,Z4688,Z770,Z770⟩,⟨Z1763,Z6501,Z1763,Z1763⟩,(R Z2777 u38 38),Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1101 21),Z5103,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1995 101),Z7028,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2998⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4332,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1388 91),Z5421,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z7541,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3282⟩,⟨⟨(R Z640 u5 5),Z4520,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1544,(R (R Z6122 u24 24) u88 88),Z1544,Z1544⟩,(R u116 Z2627 116),Z3563⟩,⟨⟨(R Z878 u85 85),Z4728,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1825,Z6726,Z1825,Z1825⟩,Z2813,Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4180,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5132,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z7177,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3136 121)⟩,⟨⟨Z478,Z4376,Z478,Z478⟩,⟨(R u91 Z1424 91),Z5519,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2424,(R (R Z7652 u24 24) u88 88),Z2424,Z2424⟩,Z3351⟩,⟨⟨Z688,Z4570,Z688,Z688⟩,⟨(R u91 Z1590 91),Z6287,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2687 116),Z3598⟩,⟨⟨Z927,Z4925,Z927,Z927⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z6820 u24 24) u88 88),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2857,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4066,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z982 91),Z5042,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z6901,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4256,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5205,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2203 108),Z7312,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u91 Z558 91),Z4436,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1503,Z5669,Z1503,Z1503⟩,⟨Z2537,Z7746,Z2537,Z2537⟩,Z3434⟩,⟨⟨(R u80 Z751 80),Z4626,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6482 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u101 Z2732 101),Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4118,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1044 21),Z5074,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1961 37),(R (R Z6971 u24 24) u88 88),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4304,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1357,Z5310,Z1357,Z1357⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z7502 u24 24) u88 88),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u48 Z3270 48)⟩,⟨⟨(R u80 Z603 80),Z4496,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1528,(R (R Z5982 u24 24) u88 88),Z1528,Z1528⟩,(R u116 Z2582 116),Z3491⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4700,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1787,Z6572,Z1787,Z1787⟩,Z2792,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1105 21),Z5109,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1999 101),Z7087,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u1 Z411 1),Z4348,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1396 27),Z5432,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2336 46),(R (R Z7634 u24 24) u88 88),(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3319⟩,⟨⟨Z647,Z4534,Z647,Z647⟩,⟨Z1549,(R (R Z6186 u24 24) u88 88),Z1549,Z1549⟩,(R u116 Z2674 116),Z3569⟩,⟨⟨Z894,Z4905,Z894,Z894⟩,⟨Z1845,Z6756,Z1845,Z1845⟩,Z2829,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4188,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1164 21),Z5148,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u46 Z2122 46),(R Z7187 u128 128),(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 Z3143 121)⟩,⟨⟨Z497,Z4384,Z497,Z497⟩,⟨(R u91 Z1429 91),Z5578,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2430 u112 112),(R (R (R Z7659 u24 24) u88 88) u128 128),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3372⟩,⟨⟨(R Z692 u16 16),Z4580,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u91 Z1597 91),(R (R Z6449 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2691 116),Z3613⟩,⟨⟨Z933,Z4940,Z933,Z933⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6827 u24 24) u88 88),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2862,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z5049,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1903 101),Z6907,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4264,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1329,Z5244,Z1329,Z1329⟩,⟨(R u108 Z2251 108),(R (R Z7335 u24 24) u88 88),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3251⟩,⟨⟨(R Z586 u16 16),Z4456,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1507,Z5699,Z1507,Z1507⟩,⟨Z2560,Z7774,Z2560,Z2560⟩,Z3441⟩,⟨⟨(R u80 Z755 80),Z4644,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1734 u38 38),(R (R Z6487 u24 24) u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2753,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1053 21),Z5083,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1971 37),(R (R Z6977 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z352,Z4312,Z352,Z352⟩,⟨(R u91 Z1378 91),Z5337,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2276,(R (R Z7509 u24 24) u88 88),Z2276,Z2276⟩,(R u48 Z3274 48)⟩,⟨⟨(R u80 Z608 80),Z4504,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1535,Z5998,Z1535,Z1535⟩,Z2587,Z3509⟩,⟨⟨(R u80 Z815 80),Z4712,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1812,Z6623,Z1812,Z1812⟩,Z2800,Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4154,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1115,Z5115,Z1115,Z1115⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7110 u24 24) u88 88),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3052⟩,⟨⟨(R u65 Z441 65),Z4358,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1400 27),Z5443,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u48 (R u46 Z2345 46) 48),(R (R Z7641 u24 24) u88 88),(R u48 (R u46 Z2345 46) 48),(R u48 (R u46 Z2345 46) 48)⟩,Z3325⟩,⟨⟨Z669,Z4542,Z669,Z669⟩,⟨(R u27 Z1558 27),Z6202,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2678 116),Z3575⟩,⟨⟨Z906,Z4911,Z906,Z906⟩,⟨(R u116 Z1850 116),Z6771,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2839,Z3820⟩⟩,⟨⟨⟨Z139,Z4204,Z139,Z139⟩,⟨(R (R Z1196 u85 85) u88 88),Z5163,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u108 Z2147 108),(R (R Z7227 u24 24) u88 88),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3158⟩,⟨⟨Z507,Z4402,Z507,Z507⟩,⟨(R u21 Z1461 21),Z5592,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2434,(R (R (R Z7666 u24 24) u88 88) u128 128),Z2434,Z2434⟩,Z3378⟩,⟨⟨Z703,Z4588,Z703,Z703⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z6454 u24 24) u88 88),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u116 Z2695 116),Z3619⟩,⟨⟨(R u27 Z941 27),Z4979,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1883 37),Z6840,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u116 Z2886 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z5060,Z1018,Z1018⟩,⟨(R u101 Z1935 101),Z6921,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2946⟩,⟨⟨(R u72 Z287 72),Z4276,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1345,Z5253,Z1345,Z1345⟩,⟨(R u108 Z2258 108),(R (R (R Z7342 u24 24) u88 88) u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4464,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1511,Z5785,Z1511,Z1511⟩,⟨(R u116 Z2570 116),Z7809,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3447⟩,⟨⟨(R u80 Z760 80),Z4678,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1759,(R (R (R Z6492 u24 24) u88 88) u128 128),Z1759,Z1759⟩,Z2764,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4132,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5096,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1985 101),Z6982,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u72 Z386 72),Z4320,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1383 91),Z5357,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7520,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u48 Z3278 48)⟩,⟨⟨Z621,Z4512,Z621,Z621⟩,⟨Z1540,Z6034,Z1540,Z1540⟩,(R Z2619 u52 52),Z3517⟩,⟨⟨Z830,Z4720,Z830,Z830⟩,⟨Z1817,(R (R Z6719 u24 24) u88 88),Z1817,Z1817⟩,Z2804,Z3776⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4172,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,Z5122,Z1141,Z1141⟩,⟨(R Z2058 u112 112),(R (R (R Z7117 u24 24) u88 88) u128 128),(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z471,Z4366,Z471,Z471⟩,⟨(R u27 Z1404 27),Z5462,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u48 Z2388 48),(R (R Z7647 u24 24) u88 88),(R u48 Z2388 48),(R u48 Z2388 48)⟩,Z3335⟩,⟨⟨(R u46 Z678 46),Z4550,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u91 Z1580 91),Z6251,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2683 116),Z3589⟩,⟨⟨Z910,Z4916,Z910,Z910⟩,⟨(R u116 Z1854 116),Z6798,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2853,Z3832⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4224,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1254,Z5180,Z1254,Z1254⟩,⟨(R u108 Z2159 108),(R (R Z7233 u24 24) u88 88),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u46 Z3174 46)⟩,⟨⟨Z511,Z4414,Z511,Z511⟩,⟨(R Z1494 u85 85),Z5606,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u48 (R u46 Z2449 46) 48),(R (R Z7685 u24 24) u88 88),(R u48 (R u46 Z2449 46) 48),(R u48 (R u46 Z2449 46) 48)⟩,Z3385⟩,⟨⟨Z714,Z4604,Z714,Z714⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6461 u24 24) u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u116 Z2699 116),Z3635⟩,⟨⟨(R u27 Z956 27),Z4989,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z1890 101),(R Z6855 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z2909 u88 88) u128 128),Z3903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23519 ok23519)
