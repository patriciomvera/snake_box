import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s23319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084324429206577840156) (lf 57349) (lf 57349)) (node (lf 11342766245) (lf 8191147079233580695564) (lf 11342766245) (lf 11342766245)) (lf 1513262256791076936) (lf 8658083961)) (node (node (lf 9887652997285959254020) (lf 999897532962947084) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362477609) (lf 130850474541070) (lf 4362477609) (lf 4362477609)) (lf 12839492372788973043740) (lf 3195197)) (node (node (lf 837756402579759250) (lf 13154803792) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9224227824150620029082) (lf 8117360116132747804708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16443547813) (lf 109964250185800)) (node (node (lf 18144022470681) (lf 8117360100739585015816) (lf 18144022470681) (lf 18144022470681)) (node (lf 581699) (lf 990895280705208380) (lf 581699) (lf 581699)) (lf 811091) (lf 1117015865977405536))) (node (node (node (lf 1335443) (lf 8265006123018195828766) (lf 1335443) (lf 1335443)) (node (lf 102266259734690) (lf 891789700623810572) (lf 102266259734690) (lf 102266259734690)) (lf 14430134471) (lf 3227913)) (node (node (lf 96766755176584) (lf 107764153270298) (lf 96766755176584) (lf 96766755176584)) (node (lf 1532083) (lf 846761400931418138) (lf 1532083) (lf 1532083)) (lf 105785658228184424664121374) (lf 3211601)) (node (node (lf 2214830093) (lf 122057803939920) (lf 2214830093) (lf 2214830093)) (node (lf 103916399665309) (lf 999889283538616356) (lf 103916399665309) (lf 103916399665309)) (lf 15504023753) (lf 1135014318951071772)) (node (node (lf 106113677893777) (lf 8191246156226359771144) (lf 106113677893777) (lf 106113677893777)) (node (lf 7896134315035445444742) (lf 122058945069150) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980549861) (lf 954848892573876252))) (node (node (node (lf 13221798021) (lf 9371954901322555981888) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 87966299193358) (lf 12684992653) (lf 12684992653)) (lf 16711950489) (lf 3293461)) (node (node (lf 10182981046451145162756) (lf 107763145793572) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1466535) (lf 738678305187987488) (lf 1466535) (lf 1466535)) (lf 70925010329693) (lf 3318163)) (node (node (lf 103914654638221) (lf 8190984947447971807240) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592315) (lf 999906881227702320) (lf 4362592315) (lf 4362592315)) (lf 16980222125) (lf 878307492130979886)) (node (node (lf 1351717) (lf 990868890009583628) (lf 1351717) (lf 1351717)) (lf 1646729) (lf 2039993) (lf 1116987275252531244))) (node (node (node (lf 9740205143286557491204) (lf 806229005090111500) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61027123585039) (lf 108864805060622) (lf 61027123585039) (lf 61027123585039)) (lf 14967070931) (lf 3227941)) (node (node (lf 3825410057) (lf 990890336124108848) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 999906880153960480) (lf 12416622745) (lf 12416622745)) (lf 6913024035) (lf 3252619)) (node (node (lf 34636696870927) (lf 7305631303900850290696) (lf 34636696870927) (lf 34636696870927)) (node (lf 70922862567457) (lf 999895882890199088) (lf 70922862567457) (lf 70922862567457)) (lf 140203773452463) (lf 1008913531800387648)) (node (node (lf 3154452519) (lf 8117288045344570212364) (lf 3154452519) (lf 3154452519)) (lf 1679501) (lf 139105067049149) (lf 1116998270368809024)))) (node (node (node (node (lf 155655) (lf 8264952078723155656732) (lf 155655) (lf 155655)) (node (lf 97318121808009) (lf 846753701128798220) (lf 97318121808009) (lf 97318121808009)) (lf 8043744303020015894674) (lf 70927023611969)) (node (node (lf 918828891648401540) (lf 98417296834574) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751783057) (lf 8117288053041151606810) (lf 106114751783057) (lf 106114751783057)) (lf 139103053717661) (lf 3350935)) (node (node (lf 981886983952621714) (lf 122058945486942) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504365) (lf 846766895268331556) (lf 33539064504365) (lf 33539064504365)) (lf 1892455) (lf 136352529252472)) (node (node (lf 53330676293663) (lf 882808890184925192) (lf 53330676293663) (lf 53330676293663)) (node (lf 1859779) (lf 990900782826750022) (lf 1859779) (lf 1859779)) (lf 2023635) (lf 1117019164512288870))) (node (node (node (lf 1089541) (lf 9297969755648862617644) (lf 1089541) (lf 1089541)) (node (lf 12483674274) (lf 76974404534284) (lf 12483674274) (lf 12483674274)) (lf 15101255893) (lf 3244301)) (node (node (lf 1204243) (lf 1112479278651703328) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 999906879751307290) (lf 846777897163571364) (lf 846777897163571364)) (lf 140202833862871) (lf 3359063)) (node (node (lf 51129505521677) (lf 16576938064) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557138605) (lf 999889285820432420) (lf 106115557138605) (lf 106115557138605)) (lf 16711983305) (lf 878307491728326696)) (node (node (lf 123708011454609) (lf 1071931485487497224) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 108860241739846) (lf 1646665) (lf 1646665)) (lf 16443547829) (lf 837756401773658142))) (node (node (node (lf 1543626759) (lf 98415417606152) (lf 1543626759) (lf 1543626759)) (node (lf 11879686309) (lf 990882084149297166) (lf 11879686309) (lf 11879686309)) (lf 1117015867253129368) (lf 3244315)) (node (node (lf 2080579607) (lf 891811143516471332) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 6936768493214165762080) (lf 2023615) (lf 2023615)) (lf 70925010329633) (lf 3391845)) (node (node (lf 846764701413228684) (lf 107761266442248) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575583) (lf 8117459201921619902512) (lf 12953575583) (lf 12953575583)) (lf 16913105068) (lf 878307492533633076)) (node (node (lf 88253503491431971867082756) (lf 5903651734897633214476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1695949) (lf 16980599003) (lf 864790094165835828))) (node (node (node (lf 7379382255801213173892) (lf 806241099718197260) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 130855037943822) (lf 16040468655) (lf 16040468655)) (lf 16846119067) (lf 3457321)) (node (node (lf 10805780617) (lf 1071955129416925232) (lf 10805780617) (lf 10805780617)) (node (lf 16711688377) (lf 8117459193125526880288) (lf 16711688377) (lf 16711688377)) (lf 195720855199842) (lf 3449251)) (node (node (lf 86441664369572614550798358) (lf 8781370829800298774536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115691323553) (lf 990899682778251324) (lf 106115691323553) (lf 106115691323553)) (lf 131407076245678) (lf 1135014321366990912)) (node (node (lf 11745435815) (lf 882795696313630732) (lf 11745435815) (lf 11745435815)) (lf 7449747535) (lf 16980353213) (lf 1008922874427998292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379562406379015110684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749833) (lf 891820487754694668) (lf 11342749833) (lf 11342749833)) (lf 14832804037) (lf 8658034785)) (node (node (lf 9961593105863866925062) (lf 16577495054) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 797232803100295312) (lf 738675006653104154) (lf 797232803100295312) (lf 797232803100295312)) (lf 9298167940976811344028) (lf 3547567)) (node (node (lf 33537319477275) (lf 13154803840) (lf 33537319477275) (lf 33537319477275)) (node (lf 95507501207548606221221916) (lf 999906880422395940) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16040911075) (lf 878297595049787416)) (node (node (lf 10625756950164884652056) (lf 891820487486259208) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412670172895966150788) (lf 120959433146448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1728691) (lf 810731505474502680))) (node (node (node (lf 106501) (lf 9298023798844391161900) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 8781650055176219508748) (lf 33538393350157) (lf 33538393350157)) (lf 16711950551) (lf 3162383)) (node (node (lf 14161240211) (lf 107762877915168) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574692) (lf 8117459189826991996954) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 140202699514015) (lf 3178845)) (node (node (lf 6241624093) (lf 5903588682303826657288) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472861) (lf 846773492338098224) (lf 139101174472861) (lf 139101174472861)) (lf 136354878750920) (lf 1135014319756378152)) (node (node (lf 1335331) (lf 999873892657643528) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1071965571556163654) (lf 13490512069) (lf 13490512069)) (lf 974935) (lf 864783497096069160))) (node (node (node (lf 11208302727) (lf 107764153122824) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 96762392346638) (lf 12684992677) (lf 12684992677)) (lf 6241869907) (lf 3211553)) (node (node (lf 10671562903) (lf 846775148047990832) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361316282518) (lf 8117360113933724549152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70925010214945) (lf 3424615)) (node (node (lf 990895282853224588) (lf 999873890375286792) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 990888681219424304) (lf 12819226783) (lf 12819226783)) (lf 7449960551) (lf 1144021519816441908)) (node (node (lf 88255274414894044227608580) (lf 693631313797922828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1794255) (lf 16846119099) (lf 1035926880006225972))) (node (node (node (lf 7379454317793767399556) (lf 107764153155596) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071961176731410598) (lf 999907975236206606) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 68725718605909) (lf 3244337)) (node (node (lf 1269787) (lf 135801498239024) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 990879885126402080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15369789637) (lf 3539325)) (node (node (lf 122608365609119) (lf 738665111048454152) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115288670369) (lf 891816085681651772) (lf 106115288670369) (lf 106115288670369)) (lf 7449747505) (lf 1135017070347386952)) (node (node (lf 1384489) (lf 8191093036038052151308) (lf 1384489) (lf 1384489)) (lf 7449862223) (lf 140204578824415) (lf 1135043455203901560)))) (node (node (node (node (lf 1597573) (lf 7084324430306089467934) (lf 1597573) (lf 1597573)) (node (lf 12416524425) (lf 1071964472849842188) (lf 12416524425) (lf 12416524425)) (lf 1761367) (lf 3195139)) (node (node (lf 97316510998665) (lf 122057803939854) (lf 97316510998665) (lf 97316510998665)) (node (lf 483379) (lf 8117360110635189665818) (lf 483379) (lf 483379)) (lf 1826911) (lf 3490121)) (node (node (lf 6241361947) (lf 135802974240838) (lf 6241361947) (lf 6241361947)) (node (lf 106115557187765) (lf 8117459195324550135844) (lf 106115557187765) (lf 106115557187765)) (lf 15503777959) (lf 878300893853155356)) (node (node (lf 106113677910161) (lf 1071964472581406728) (lf 106113677910161) (lf 106113677910161)) (node (lf 98530627489893313900199942) (lf 999920076709412956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389566517) (lf 810733704497758236))) (node (node (node (lf 11074084997) (lf 8265042163909842763828) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 891797393312530446) (lf 11879686285) (lf 11879686285)) (lf 16711852233) (lf 3326223)) (node (node (lf 5704687641) (lf 98417029152800) (lf 5704687641) (lf 5704687641)) (node (lf 1515687) (lf 999883785980477466) (lf 1515687) (lf 1515687)) (lf 9371954918370892693662) (lf 3342685)) (node (node (lf 121506840682651) (lf 882782501905465352) (lf 121506840682651) (lf 121506840682651)) (node (lf 7084401006900703232156) (lf 846773495559323696) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 136354744303784) (lf 1008913530458210348)) (node (node (lf 1351843) (lf 792710503452491788) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 999920072146010204) (lf 13490512009) (lf 13490512009)) (lf 2023639) (lf 864785696119324716))) (node (node (node (lf 891803995751907463) (lf 98415418146824) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 26941189316623) (lf 107764756480014) (lf 26941189316623) (lf 26941189316623)) (lf 14967087323) (lf 3391779)) (node (node (lf 1253401) (lf 135802840809520) (lf 1253401) (lf 1253401)) (node (lf 8120705081) (lf 846764699466301472) (lf 8120705081) (lf 8120705081)) (lf 15101304993) (lf 3441003)) (node (node (lf 18144022421519) (lf 693629114774667272) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222010417) (lf 8191345257408394657840) (lf 35738222010417) (lf 35738222010417)) (lf 7449927727) (lf 1035935129162006586)) (node (node (lf 8412490009117514285188) (lf 6493974566855176880140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679557) (lf 70926889361469) (lf 1008908580776837178))) (node (node (node (lf 1155085) (lf 1112497969007476748) (lf 1155085) (lf 1155085)) (node (lf 3288719401) (lf 122052099571726) (lf 3288719401) (lf 3288719401)) (lf 68725718556701) (lf 3473719)) (node (node (lf 85232590957989897477251082) (lf 135802303545404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16845873339) (lf 8781641058972081029152) (lf 16845873339) (lf 16845873339)) (lf 2007269) (lf 107213659177000)) (node (node (lf 8191210140627843104918) (lf 6936768480020026228744) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305052832) (lf 999902477678149692) (lf 869299194305052832) (lf 869299194305052832)) (lf 1007733) (lf 1035944475614822484)) (node (node (lf 31338833158153) (lf 882802293383495692) (lf 31338833158153) (lf 31338833158153)) (lf 16040714439) (lf 1148555360443547838) (lf 6641539521041959993372))))) (node (node (node (node (node (lf 155653) (lf 7379472334386467536924) (lf 155653) (lf 155653)) (node (lf 97318121824393) (lf 8781442889593360089100) (lf 97318121824393) (lf 97318121824393)) (lf 5839167571) (lf 70927023808577)) (node (node (lf 86321394720901) (lf 1071933684510515212) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681343016) (lf 6493974574551758274586) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 12839492374438441811996) (lf 3277117)) (node (node (lf 981871590655615122) (lf 13154312272) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548349) (lf 792723702961012772) (lf 1548349) (lf 1548349)) (lf 16443547845) (lf 116561319952468)) (node (node (lf 53328528793629) (lf 8191147077034557440008) (lf 53328528793629) (lf 53328528793629)) (node (lf 1614019) (lf 999902479959965756) (lf 1614019) (lf 1614019)) (lf 2056437) (lf 1135030264486920288))) (node (node (node (lf 1597587) (lf 6862999537914772619308) (lf 1597587) (lf 1597587)) (node (lf 11678351522) (lf 990868890010124300) (lf 11678351522) (lf 11678351522)) (lf 14967038151) (lf 3326217)) (node (node (lf 96767761850508) (lf 135802840629274) (lf 96767761850508) (lf 96767761850508)) (node (lf 1466531) (lf 891820488694218778) (lf 1466531) (lf 1466531)) (lf 105785658228184424395685918) (lf 3244369)) (node (node (lf 4093911069) (lf 135804584968272) (lf 4093911069) (lf 4093911069)) (node (lf 139100906021045) (lf 1071946878650286116) (lf 139100906021045) (lf 139100906021045)) (lf 15504023721) (lf 878307491057238046)) (node (node (lf 123705863938193) (lf 891787501600555016) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 130855038091374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980549845) (lf 1008892088102420508))) (node (node (node (lf 1105927) (lf 9372062987713613070400) (lf 1105927) (lf 1105927)) (node (lf 1548461) (lf 107763145670670) (lf 1548461) (lf 1548461)) (lf 1008923978503880856) (lf 3473689)) (node (node (lf 10182981059645553180690) (lf 107764153352228) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1466519) (lf 8117306070738196004896) (lf 1466519) (lf 1466519)) (lf 53332690051105) (lf 3342687)) (node (node (lf 121506840682637) (lf 8781280757807751200776) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228243487) (lf 1071964475265761328) (lf 4228243487) (lf 4228243487)) (lf 16913301708) (lf 954870335063883822)) (node (node (lf 24741763391523) (lf 999876089398542348) (lf 24741763391523) (lf 24741763391523)) (lf 745551) (lf 8389615723) (lf 1144008873016803372))) (node (node (node (lf 9740205152082650513412) (lf 1112473779751305228) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567662002214) (lf 13153992718) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16846151899) (lf 3260709)) (node (node (lf 10330428900450345598984) (lf 1112510066051481648) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 1071964474192019488) (lf 16711622837) (lf 16711622837)) (lf 15504023779) (lf 3375481)) (node (node (lf 52228882915343) (lf 720650712538939400) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862469153) (lf 1071953476928258096) (lf 70922862469153) (lf 70922862469153)) (lf 140203773255855) (lf 1026927930309902400)) (node (node (lf 6912548903) (lf 8781370831999322030092) (lf 6912548903) (lf 6912548903)) (lf 1695823) (lf 16980549853) (lf 1135012668878323776)))) (node (node (node (node (lf 286727) (lf 8486313007608072929308) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 8117414146134136815628) (lf 11879653541) (lf 11879653541)) (lf 1744981) (lf 8658067577)) (node (node (lf 918828892453732493) (lf 98418102239246) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 106114751766697) (lf 720660611364814874) (lf 106114751766697) (lf 106114751766697)) (lf 139103053652125) (lf 3375425)) (node (node (lf 1286173) (lf 130855038509166) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 891820489365307428) (lf 33539064504349) (lf 33539064504349)) (lf 13208400242012121219142) (lf 138551552508028)) (node (node (lf 53328528777241) (lf 7305757404690416893960) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172896167502018) (lf 999907982081507398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2056419) (lf 1135043458626453624))) (node (node (node (lf 872488965) (lf 7084387488397454164012) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 8191345237617185357836) (lf 1417261) (lf 1417261)) (lf 14430150857) (lf 3260685)) (node (node (lf 221203) (lf 806241101060374560) (lf 221203) (lf 221203)) (node (lf 9002857885867424759972) (lf 1071964473789366298) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 140202833862815) (lf 3424599)) (node (node (lf 51131384602653) (lf 130853897240686) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472885) (lf 1071946879858491428) (lf 139101174472885) (lf 139101174472885)) (lf 16711983273) (lf 954870334661230632)) (node (node (lf 8264866511433774596240) (lf 74775381278728) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120453641) (lf 8191345269503022563398) (lf 44535120453641) (lf 44535120453641)) (lf 16443416757) (lf 864777999537930270))) (node (node (node (lf 2617368583) (lf 806234502379896840) (lf 2617368583) (lf 2617368583)) (node (lf 12685025453) (lf 846773490995822606) (lf 12685025453) (lf 12685025453)) (lf 1117015867118911640) (lf 3277083)) (node (node (lf 5838675991) (lf 135800692539428) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 882802294725672992) (lf 1368215) (lf 1368215)) (lf 70925010313297) (lf 3506533)) (node (node (lf 990879889489084556) (lf 891787497707782152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114341567) (lf 8191246178216592326704) (lf 17114341567) (lf 17114341567)) (lf 138553767592108) (lf 900827139937992756)) (node (node (lf 88255274414894044227608610) (lf 6493947545257412608012) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1679555) (lf 16980598971) (lf 900818891184865332))) (node (node (node (lf 7379454313395251101828) (lf 792710508217499660) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131404458762415) (lf 13154385934) (lf 131404458762415) (lf 131404458762415)) (lf 9224371956933029675162) (lf 3440943)) (node (node (lf 12416458905) (lf 96765613596720) (lf 12416458905) (lf 12416458905)) (node (lf 12416524441) (lf 8191246169420499304480) (lf 12416524441) (lf 12416524441)) (lf 195719848542244) (lf 3187075)) (node (node (lf 88521357615255) (lf 6493992579054663139336) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557171377) (lf 999906882033008700) (lf 106115557171377) (lf 106115557171377)) (lf 139654017433774) (lf 1144021520621748288)) (node (node (lf 15503532199) (lf 7305649320498383061004) (lf 15503532199) (lf 15503532199)) (lf 5436465167) (lf 1139548161054572732) (lf 1135023663994601556)))) (node (node (node (node (lf 1106053) (lf 8265006121918684200988) (lf 1106053) (lf 1106053)) (node (lf 101716705222793) (lf 107761535418380) (lf 101716705222793) (lf 101716705222793)) (lf 16443482325) (lf 8658034753)) (node (node (lf 9961593105864873598986) (lf 12013142030) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 864788446912544912) (lf 6936768489915630878746) (lf 864788446912544912) (lf 864788446912544912)) (lf 9298167940976811278492) (lf 3162439)) (node (node (lf 51129505521691) (lf 13154386039) (lf 51129505521691) (lf 51129505521691)) (node (lf 95509714830349899919622172) (lf 1071964474460454948) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15504007367) (lf 878307490654584856)) (node (node (lf 10625756967207516225564) (lf 107761266982920) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1630279) (lf 122058944790608) (lf 1630279) (lf 1630279)) (lf 9224480056518695862450) (lf 900803498022076440))) (node (node (node (lf 2483134469) (lf 8265006135112823734324) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 999876091680899084) (lf 33538124849165) (lf 33538124849165)) (lf 15101239497) (lf 3211535)) (node (node (lf 1946361875) (lf 135802840678432) (lf 1946361875) (lf 1946361875)) (node (lf 93696104730989123072213014) (lf 8191246166121964421146) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 9371954918371161194702) (lf 3195229)) (node (node (lf 51131384569869) (lf 6051162634893771505672) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971885) (lf 8117414165925346115632) (lf 139100905971885) (lf 139100905971885)) (lf 136354878750888) (lf 1144021519011135528)) (node (node (lf 2617548835) (lf 1071931486695702536) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 1071977664975962192) (lf 110514274869385) (lf 110514274869385)) (lf 2040055) (lf 1035920282936459304))) (node (node (node (lf 13355786375) (lf 135802840481800) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 990888681219162126) (lf 11611185293) (lf 11611185293)) (lf 6241869851) (lf 3244321)) (node (node (lf 10671546515) (lf 846773494955343920) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 792721503937757216) (lf 1515577) (lf 1515577)) (lf 15101321437) (lf 3457383)) (node (node (lf 1302559) (lf 6936669400828223897608) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 999895880608383024) (lf 17114325167) (lf 17114325167)) (lf 8523735147) (lf 900827140340645946)) (node (node (lf 99517413531813) (lf 8117261023746805940236) (lf 99517413531813) (lf 99517413531813)) (lf 1794243) (lf 1144052860663316666) (lf 1116991673299042356))) (node (node (node (lf 106507) (lf 107761535737868) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 1071965570347876366) (lf 1450033) (lf 1450033)) (lf 68725987057749) (lf 3309873)) (node (node (lf 17044376608787) (lf 107764757454908) (lf 17044376608787) (lf 17044376608787)) (node (lf 11585104751532957909018) (lf 999887084515360800) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15369789605) (lf 3383707)) (node (node (lf 122606218076311) (lf 8117306057544056471560) (lf 122606218076311) (lf 122606218076311)) (node (lf 7121298999747529801888) (lf 8117459208518689669180) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8657707057) (lf 1144024269602144328)) (node (node (lf 22542605918217) (lf 8781388846397831544844) (lf 22542605918217) (lf 22542605918217)) (lf 6375989263) (lf 140203773386943) (lf 1144050654458658936)))) (node (node (node (node (lf 1204359) (lf 8264916051025648255006) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 107761535811596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12618104422856248672278) (lf 3227907)) (node (node (lf 97317584773261) (lf 806241100657721370) (lf 97317584773261) (lf 97317584773261)) (node (lf 417827) (lf 792718205402873882) (lf 417827) (lf 417827)) (lf 53332690001951) (lf 3162443)) (node (node (lf 33537051025421) (lf 1112510067527876678) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187757) (lf 8191246171619522560036) (lf 106115557187757) (lf 106115557187757)) (lf 131407143526599) (lf 900827138327379996)) (node (node (lf 123705863954577) (lf 107761267376136) (lf 123705863954577) (lf 123705863954577)) (node (lf 98531217785703672605851654) (lf 1071977670747471964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7852564533) (lf 837755302262030364))) (node (node (node (lf 13221568645) (lf 8265006138411358617658) (lf 13221568645) (lf 13221568645)) (node (lf 1450157) (lf 84667764260878) (lf 1450157) (lf 1450157)) (lf 16711852185) (lf 3178773)) (node (node (lf 5704491013) (lf 806241101328810020) (lf 5704491013) (lf 5704491013)) (node (lf 1515671) (lf 1071941381092147226) (lf 1515671) (lf 1515671)) (lf 9371950412022486253726) (lf 3162463)) (node (node (lf 103914386186381) (lf 7305541231908302716936) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697964) (lf 891820490170613808) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1630370142700265570) (lf 1116999921515298860)) (node (node (lf 15235063971) (lf 846753699786244108) (lf 15235063971) (lf 15235063971)) (lf 1646789) (lf 13872528070710259515448) (lf 900814493138354220))) (node (node (node (lf 1122313) (lf 135798813491208) (lf 1122313) (lf 1122313)) (node (lf 34637904994319) (lf 103359462211598) (lf 34637904994319) (lf 34637904994319)) (lf 14832853203) (lf 3457315)) (node (node (lf 1677910025) (lf 891811144321777712) (lf 1677910025) (lf 1677910025)) (node (lf 3825541145) (lf 891820489096871968) (lf 3825541145) (lf 3825541145)) (lf 123709958095008) (lf 3285391)) (node (node (lf 34636831121423) (lf 8117261021547782684680) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222010401) (lf 8781641067768174051376) (lf 35738222010401) (lf 35738222010401)) (lf 8523735087) (lf 900827140743299136)) (node (node (lf 8412526037914533249156) (lf 882793497290342412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13758931085) (lf 114852675792889672658288700) (lf 1035930178541109306))) (node (node (node (lf 1206980094170578948) (lf 98415686582284) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362477615) (lf 130849266335758) (lf 4362477615) (lf 4362477615)) (lf 12839492374438441861204) (lf 3522871)) (node (node (lf 85232590957988797898440714) (lf 108864805953606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001394393243) (lf 882802294994108452) (lf 138001394393243) (lf 138001394393243)) (lf 1876165) (lf 107213927612460)) (node (node (lf 999903581619609754) (lf 882802293115060232) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 869299194036617376) (lf 1071960072789819452) (lf 869299194036617376) (lf 869299194036617376)) (lf 958563) (lf 1117009268907638868)) (node (node (lf 10920724719606218145828) (lf 7305703363693911605260) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 16040845519) (lf 1148553160883421374) (lf 7084261378811794538524))))) (node (node (node (node (node (lf 286725) (lf 8264916049926136627228) (lf 286725) (lf 286725)) (node (lf 11879653543) (lf 792710508821479436) (lf 11879653543) (lf 11879653543)) (lf 14698586323) (lf 8658083937)) (node (node (lf 95118293082253) (lf 1071933685114978316) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783081) (lf 882793498229866522) (lf 106114751783081) (lf 106114751783081)) (lf 139103053766813) (lf 3309885)) (node (node (lf 981886983952629915) (lf 16577495120) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026805) (lf 882808892063973412) (lf 35738222026805) (lf 35738222026805)) (lf 16443547813) (lf 117660831580246)) (node (node (lf 35736342749209) (lf 8781442887394336833544) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630403) (lf 1071960073998024764) (lf 1630403) (lf 1630403)) (lf 2007267) (lf 1117018065000661092))) (node (node (node (lf 1597603) (lf 7084360466799689891884) (lf 1597603) (lf 1597603)) (node (lf 12483674284) (lf 999876089399083020) (lf 12483674284) (lf 12483674284)) (lf 14967038103) (lf 3178765)) (node (node (lf 96767761850504) (lf 98416626106394) (lf 96767761850504) (lf 96767761850504)) (node (lf 1466515) (lf 107762474942490) (lf 1466515) (lf 1466515)) (lf 123710025195735) (lf 3260753)) (node (node (lf 6241394717) (lf 130853897093200) (lf 6241394717) (lf 6241394717)) (node (lf 103916399599773) (lf 90168544067620) (lf 103916399599773) (lf 103916399599773)) (lf 16711999689) (lf 1116999920575774750)) (node (node (lf 123708011454621) (lf 990866690986868744) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466154191170060422) (lf 990900775847329862) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980549813) (lf 1134992877669023772))) (node (node (node (lf 1006706695) (lf 9372063005305799114848) (lf 1006706695) (lf 1006706695)) (node (lf 1417357) (lf 891802890870751246) (lf 1417357) (lf 1417357)) (lf 1117015867253227672) (lf 3162395)) (node (node (lf 10182981059645553131524) (lf 107763146350628) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1564839) (lf 8191093047033168429088) (lf 1564839) (lf 1564839)) (lf 70925010329681) (lf 3514795)) (node (node (lf 121508719763613) (lf 630578723212591112) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575611) (lf 107763951730736) (lf 12953575611) (lf 12953575611)) (lf 16913301676) (lf 1116999921649516590)) (node (node (lf 55528357437477) (lf 1071933684510212108) (lf 55528357437477) (lf 55528357437477)) (lf 647179) (lf 8389615675) (lf 810743600102408238))) (node (node (node (lf 110510650499207) (lf 806234502648332300) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702695) (lf 120959433146382) (lf 11879702695) (lf 11879702695)) (lf 14967070875) (lf 3309861)) (node (node (lf 10805780631) (lf 999897535378866224) (lf 10805780631) (lf 10805780631)) (node (lf 12953526441) (lf 107762877988896) (lf 12953526441) (lf 12953526441)) (lf 1035953273856082082) (lf 3408249)) (node (node (lf 52228882882575) (lf 8117288043145546956808) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788228421268288241712) (lf 891820490975920188) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139654017630414) (lf 1035935129564659776)) (node (node (lf 6912532515) (lf 720652914783420428) (lf 6912532515) (lf 6912532515)) (lf 5436465223) (lf 16980549821) (lf 1144019868133081152)))) (node (node (node (node (lf 548871) (lf 9297969746852769595420) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 8781496932788888633356) (lf 101716168319113) (lf 101716168319113)) (lf 14832804051) (lf 8658067553)) (node (node (lf 918828892453707908) (lf 103366105989134) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751766673) (lf 882795697253154842) (lf 106114751766673) (lf 106114751766673)) (lf 9298167940976811344076) (lf 3440961)) (node (node (lf 2214830107) (lf 135805659545710) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860085) (lf 107763146031140) (lf 68723570860085) (lf 68723570860085)) (lf 13208400242012121219110) (lf 878287699444989976)) (node (node (lf 53330676293657) (lf 846751502105542664) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 1071965576119566406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056403) (lf 1144050657881211000))) (node (node (node (lf 73733) (lf 9297996777246626889772) (lf 73733) (lf 73733)) (node (lf 33538393350181) (lf 8781641047976964751372) (lf 33538393350181) (lf 33538393350181)) (lf 16711868629) (lf 3293453)) (node (node (lf 10403111059) (lf 107762877358112) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925874) (lf 107762475335706) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 140202699612375) (lf 3490135)) (node (node (lf 4093878285) (lf 135805658988654) (lf 4093878285) (lf 4093878285)) (node (lf 106115557073053) (lf 882808892869279792) (lf 106115557073053) (lf 106115557073053)) (lf 15369576617) (lf 1008913530189774888)) (node (node (lf 8265006124671624773784) (lf 8191345235418162102280) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 180325276262408) (lf 990900778263347270) (lf 180325276262408) (lf 180325276262408)) (lf 991351) (lf 774711504548495400))) (node (node (node (lf 4764852231) (lf 806241099449761800) (lf 4764852231) (lf 4764852231)) (node (lf 11879686285) (lf 107763951075342) (lf 11879686285) (lf 11879686285)) (lf 1794139) (lf 3440927)) (node (node (lf 2080563219) (lf 135800692932644) (lf 2080563219) (lf 2080563219)) (node (lf 2023591) (lf 7305703374689027883040) (lf 2023591) (lf 2023591)) (lf 53332555735073) (lf 3359079)) (node (node (lf 990895282853224602) (lf 74772159512584) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 8781541988576371720240) (lf 12819325103) (lf 12819325103)) (lf 138553767592108) (lf 1008913530995081268)) (node (node (lf 88255274378863047984037892) (lf 6936669403027247153164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1794253) (lf 17114816731) (lf 954862086713409588))) (node (node (node (lf 7379454317793297612932) (lf 846775145632071692) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 108857020432398) (lf 16040452263) (lf 16040452263)) (lf 1810525) (lf 3522863)) (node (node (lf 12416393353) (lf 98418102894640) (lf 12416393353) (lf 12416393353)) (node (lf 16711622825) (lf 8781541979780278698016) (lf 16711622825) (lf 16711622825)) (lf 195720855199780) (lf 3219847)) (node (node (lf 122606352326811) (lf 882795696045195272) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557171361) (lf 1071964476071067708) (lf 106115557171361) (lf 106115557171361)) (lf 8657952849) (lf 954873085252239432)) (node (node (lf 15503581351) (lf 738667310071709708) (lf 15503581351) (lf 15503581351)) (lf 6375989319) (lf 2089087) (lf 1135030261064368224)))) (node (node (node (node (lf 1204357) (lf 9371954881531346681884) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 990899679557025804) (lf 12416589993) (lf 12416589993)) (lf 16443416773) (lf 8657838145)) (node (node (lf 81605370723245044522893318) (lf 16576544782) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 864788446912512144) (lf 882802294323019802) (lf 864788446912512144) (lf 864788446912512144)) (lf 9298154428528259072156) (lf 3211591)) (node (node (lf 1946378253) (lf 16577495168) (lf 1946378253) (lf 1946378253)) (node (lf 95509714816837451367415836) (lf 107763146424356) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16040911047) (lf 1116999920173121560)) (node (node (lf 10625756967207516209176) (lf 990899679288590344) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 56630687899719) (lf 130855037943888) (lf 56630687899719) (lf 56630687899719)) (lf 8121131093) (lf 756690508969213980))) (node (node (node (lf 303109) (lf 9298023803242437673012) (lf 303109) (lf 303109)) (node (lf 11879686309) (lf 1071933685718958092) (lf 11879686309) (lf 11879686309)) (lf 16711950549) (lf 3244303)) (node (node (lf 5704491027) (lf 98417028759584) (lf 5704491027) (lf 5704491027)) (node (lf 1515699) (lf 891797397205205018) (lf 1515699) (lf 1515699)) (lf 8265145767599913156766) (lf 3244381)) (node (node (lf 88521223397517) (lf 6493884492663606050824) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100905971869) (lf 8191201142220318539824) (lf 139100905971869) (lf 139100905971869)) (lf 126459139653800) (lf 878297596391964716)) (node (node (lf 10699552943005363372067) (lf 720652908340822028) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1646791) (lf 1071978764487606352) (lf 1646791) (lf 1646791)) (lf 2089207) (lf 783720902826508332))) (node (node (node (lf 13355901063) (lf 891811141637423112) (lf 13355901063) (lf 13355901063)) (node (lf 12684992653) (lf 999895880608120846) (lf 12684992653) (lf 12684992653)) (lf 6376087635) (lf 3277089)) (node (node (lf 14429708439) (lf 1112492473865175088) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 882808891795537952) (lf 4362543157) (lf 4362543157)) (lf 123710025212065) (lf 3506535)) (node (node (lf 18144022454287) (lf 882790198486974472) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325151) (lf 1071953475720052784) (lf 17114325151) (lf 17114325151)) (lf 7449960495) (lf 963877535123947578)) (node (node (lf 6641602578041397330052) (lf 693631317019148300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 119860593524930) (lf 2072701) (lf 1144013271063314484))) (node (node (node (lf 122891) (lf 135802840514572) (lf 122891) (lf 122891)) (node (lf 26941189365801) (lf 108860241657870) (lf 26941189365801) (lf 26941189365801)) (lf 53332555767837) (lf 3359031)) (node (node (lf 85231410240267290920763402) (lf 135802840907836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819341499) (lf 1071944679627030560) (lf 12819341499) (lf 12819341499)) (lf 15369789637) (lf 107212585435160)) (node (node (lf 855771900802187414) (lf 8781388844198808289288) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 869299194305118384) (lf 891816088902877244) (lf 869299194305118384) (lf 869299194305118384)) (lf 202318730346576) (lf 963886881576763476)) (node (node (lf 31339370061861) (lf 738667313292935180) (lf 31339370061861) (lf 31339370061861)) (lf 7449731087) (lf 1148555360443678942) (lf 6641530511643681980440)))) (node (node (node (node (lf 1335431) (lf 7084360459103108497438) (lf 1335431) (lf 1335431)) (node (lf 12550791341) (lf 891789697402585100) (lf 12550791341) (lf 12550791341)) (lf 12618104419007622332438) (lf 3178761)) (node (node (lf 97317584773257) (lf 846775146571595802) (lf 97317584773257) (lf 97317584773257)) (node (lf 417811) (lf 882808891392884762) (lf 417811) (lf 417811)) (lf 105785658228184424664186958) (lf 3195211)) (node (node (lf 51129237069837) (lf 999907976914124870) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187741) (lf 891802894763343908) (lf 106115557187741) (lf 106115557187741)) (lf 9076870067985174806694) (lf 954870333855924252)) (node (node (lf 123708011454623) (lf 891787498379329544) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768159698950) (lf 120959433441372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980582645) (lf 864776900026302492))) (node (node (node (lf 11074117765) (lf 9150593972437638709312) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 738678302235164686) (lf 11611185293) (lf 11611185293)) (lf 16711950537) (lf 3195157)) (node (node (lf 5704687645) (lf 792723702357032996) (lf 5704687645) (lf 5704687645)) (node (lf 2023609) (lf 990876589007536154) (lf 2023609) (lf 2023609)) (lf 1843297) (lf 3211615)) (node (node (lf 121506572230797) (lf 630578719991365640) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 107763951337520) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16980418733) (lf 1144021519279570988)) (node (node (lf 1368227) (lf 107761534877708) (lf 1368227) (lf 1368227)) (lf 13490495625) (lf 1693419988264583224) (lf 1008900884195442732))) (node (node (node (lf 40134926082057) (lf 1112510063367127048) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060943) (lf 1071960072789655566) (lf 61026184060943) (lf 61026184060943)) (lf 16846135515) (lf 3178789)) (node (node (lf 2214797321) (lf 98418102501424) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 107762877595680) (lf 12953526453) (lf 12953526453)) (lf 6913040483) (lf 3441009)) (node (node (lf 52229017165839) (lf 6493974564656153624584) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221944865) (lf 990888683635441712) (lf 35738221944865) (lf 35738221944865)) (lf 61030076833839) (lf 954870336271843392)) (node (node (lf 8412526040113556504708) (lf 7305631306099873546252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1810637) (lf 16980599005) (lf 1008911879311720512))) (node (node (node (lf 1206988890263601156) (lf 135799081926668) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3288703017) (lf 8590589966) (lf 3288703017) (lf 3288703017)) (lf 12839366271999406669852) (lf 3359035)) (node (node (lf 85232590957989897410068490) (lf 108864805462086) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325083) (lf 7305703376888051138596) (lf 12819325083) (lf 12819325083)) (lf 1876133) (lf 107214464483380)) (node (node (lf 999903581619609750) (lf 7305703361494888349704) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 869298094524989600) (lf 103362683600956) (lf 869298094524989600) (lf 869298094524989600)) (lf 1007699) (lf 1144030866671910996)) (node (node (lf 10920724719606218145800) (lf 792710505600253964) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 130856783569094) (lf 9408965512754617893054) (lf 8264852999531353325596))))) (node (node (node (node (node (lf 548869) (lf 7084360458003596869660) (lf 548869) (lf 548869)) (node (lf 11342766217) (lf 882808890453360652) (lf 11342766217) (lf 11342766217)) (lf 14698602707) (lf 8658083905)) (node (node (lf 918820095555379332) (lf 98416625664014) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318524493969) (lf 720660608143589402) (lf 97318524493969) (lf 97318524493969)) (lf 139103322218653) (lf 3326269)) (node (node (lf 981886983818403986) (lf 135804451586140) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311931) (lf 7305757420083579682852) (lf 68723839311931) (lf 68723839311931)) (lf 15369543845) (lf 123158389719136)) (node (node (lf 53328528793625) (lf 792708309798223880) (lf 53328528793625) (lf 53328528793625)) (node (lf 1728707) (lf 108864805142598) (lf 1728707) (lf 1728707)) (lf 2007219) (lf 1144039662764933220))) (node (node (node (lf 873787397950718084) (lf 8264952087519248678956) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12483657890) (lf 1071933684510752780) (lf 12483657890) (lf 12483657890)) (lf 14430036119) (lf 3195149)) (node (node (lf 792721505079361672) (lf 135800021450778) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4094074917) (lf 990899680496549914) (lf 4094074917) (lf 4094074917)) (lf 140202833862875) (lf 3342673)) (node (node (lf 33537319477261) (lf 135805658841168) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021021) (lf 8781641061171104284708) (lf 139100906021021) (lf 139100906021021)) (lf 16711999657) (lf 878300894658461736)) (node (node (lf 106113677861009) (lf 999873890375827464) (lf 106113677861009) (lf 106113677861009)) (node (lf 8486466157489704943750) (lf 999907975236288582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16443547861) (lf 810734804009386014))) (node (node (node (lf 4764803079) (lf 806221308240166920) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 90165322481678) (lf 97318390243469) (lf 97318390243469)) (lf 1117010369560772760) (lf 3195163)) (node (node (lf 10182981059645553180676) (lf 135802840711204) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1564823) (lf 738678308409212960) (lf 1564823) (lf 1564823)) (lf 53332689952801) (lf 3375461)) (node (node (lf 121508719730829) (lf 792708304429236232) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575599) (lf 891809488611885104) (lf 12953575599) (lf 12953575599)) (lf 15302492332) (lf 1144021519413788718)) (node (node (lf 55528894308389) (lf 76974403993612) (lf 55528894308389) (lf 55528894308389)) (lf 12175328519692063621130) (lf 17114833147) (lf 837768496401563700))) (node (node (node (lf 92919001391241) (lf 792710503654096908) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819243183) (lf 122058944790542) (lf 12819243183) (lf 12819243183)) (lf 14698569883) (lf 3375401)) (node (node (lf 10268893321) (lf 1112511165563125808) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 891800692518862880) (lf 12953526425) (lf 12953526425)) (lf 1876069) (lf 3424633)) (node (node (lf 52231030431759) (lf 8191075019440519381000) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115691421873) (lf 107764756643900) (lf 106115691421873) (lf 106115691421873)) (lf 139654017630382) (lf 1116999922857476160)) (node (node (lf 6912598055) (lf 6493992581253686394892) (lf 6912598055) (lf 6912598055)) (lf 6376005711) (lf 139104664395965) (lf 1008916277358231624)))) (node (node (node (node (lf 286739) (lf 9371756723147742019612) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 846753704350023692) (lf 12416524453) (lf 12416524453)) (lf 14295916741) (lf 8658067521)) (node (node (lf 9961593097067773902854) (lf 13154803726) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 864788446912544936) (lf 7305649328194964455450) (lf 864788446912544936) (lf 864788446912544936)) (lf 8265136760400524181660) (lf 3522881)) (node (node (lf 18143888236557) (lf 13154385971) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311925) (lf 990899681167638564) (lf 68723839311925) (lf 68723839311925)) (lf 13208400242012120989734) (lf 878294296514854936)) (node (node (lf 10625612834976808796184) (lf 846751505326768136) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8412634141899923931268) (lf 108864805535814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056371) (lf 702645114417414168))) (node (node (node (lf 2483101701) (lf 8265006130714777223212) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 990868892426141708) (lf 26941055082509) (lf 26941055082509)) (lf 15101255881) (lf 3326221)) (node (node (lf 14161207443) (lf 107764153319456) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 891797393983979546) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 140202699579551) (lf 3539287)) (node (node (lf 6241361933) (lf 630578715562180616) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472877) (lf 7305757426680649449520) (lf 139101174472877) (lf 139101174472877)) (lf 16711753897) (lf 1116999921246863400)) (node (node (lf 8265006124671624741008) (lf 990866693402886152) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490512069) (lf 999907977518104646) (lf 13490512069) (lf 13490512069)) (lf 974951) (lf 810740301567524904))) (node (node (node (lf 10134560903) (lf 846775145363636232) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 891809487940616206) (lf 103915460010125) (lf 103915460010125)) (lf 6376104027) (lf 3178785)) (node (node (lf 5838725143) (lf 846773490995847216) (lf 5838725143) (lf 5838725143)) (node (lf 2023575) (lf 792721500716531744) (lf 2023575) (lf 2023575)) (lf 70925010313249) (lf 3408231)) (node (node (lf 990895282651873420) (lf 990866690986328072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325179) (lf 891809491833110576) (lf 17114325179) (lf 17114325179)) (lf 1957999) (lf 1116999922052169780)) (node (node (lf 88255274414894044026257412) (lf 882790198755409932) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1695939) (lf 17114816699) (lf 1008905282241953844))) (node (node (node (lf 7379454317793767399558) (lf 107761535180812) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040583343) (lf 990900775847247886) (lf 16040583343) (lf 16040583343)) (lf 53332555816989) (lf 3178801)) (node (node (lf 828750302635278472) (lf 96765614153776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 891800695740088352) (lf 1531963) (lf 1531963)) (lf 1876195) (lf 3416479)) (node (node (lf 122606352326807) (lf 7305649318299359805448) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557105825) (lf 107764757037116) (lf 106115557105825) (lf 106115557105825)) (lf 8657952817) (lf 1008916280780783688)) (node (node (lf 8486285992611741450374) (lf 8117306059743079727116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5302181903) (lf 70927023726687) (lf 1144039659342381156)))) (node (node (node (node (lf 1335429) (lf 6641602572536254922782) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 999906878811783180) (lf 11879653513) (lf 11879653513)) (lf 1098999269653364932) (lf 3162371)) (node (node (lf 88520417976457) (lf 120958292295694) (lf 88520417976457) (lf 88520417976457)) (node (lf 864788446778294416) (lf 792718202181648410) (lf 864788446778294416) (lf 864788446778294416)) (lf 9298167940976408625308) (lf 3227975)) (node (node (lf 4093878299) (lf 108863664291910) (lf 4093878299) (lf 4093878299)) (node (lf 95509714830349899516968988) (lf 891802891542118436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16040911015) (lf 1135014318682636312)) (node (node (lf 123705863954589) (lf 999906878543347720) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217821735768226848834) (lf 13154386000) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8121131061) (lf 774704907478728732))) (node (node (node (lf 9463472261) (lf 9371810779537410097204) (lf 9463472261) (lf 9463472261)) (node (lf 12685025453) (lf 107762474500110) (lf 12685025453) (lf 12685025453)) (lf 15101239449) (lf 3260687)) (node (node (lf 3557007385) (lf 135800424103968) (lf 3557007385) (lf 3557007385)) (node (lf 1564857) (lf 990876586591518746) (lf 1564857) (lf 1564857)) (lf 9371954918371161194654) (lf 3277149)) (node (node (lf 103914654638235) (lf 6936606350433440595976) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905906333) (lf 8781496952580097933360) (lf 139100905906333) (lf 139100905906333)) (lf 136354878521512) (lf 878307491996762156)) (node (node (lf 11208532131) (lf 738667307118739468) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 130850474541136) (lf 13490512009) (lf 13490512009)) (lf 2023655) (lf 810742500590780460))) (node (node (node (lf 13356032135) (lf 1112497968739041288) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 96765613572110) (lf 1433647) (lf 1433647)) (lf 6376087579) (lf 3326241)) (node (node (lf 7895918115861830975622) (lf 107764153450544) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 8781496943784004911136) (lf 8120639541) (lf 8120639541)) (lf 15101321377) (lf 3539303)) (node (node (lf 52229017165851) (lf 7305604282303086018568) (lf 52229017165851) (lf 52229017165851)) (node (lf 1581121) (lf 96765613834288) (lf 1581121) (lf 1581121)) (lf 8523735143) (lf 1008913531397734458)) (node (node (lf 8412526040113757855906) (lf 6051252709085342334988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832738501) (lf 68727731888189) (lf 864793392700719162))) (node (node (node (lf 221195) (lf 891811141905858572) (lf 221195) (lf 221195)) (node (lf 3288719405) (lf 120952453726222) (lf 3288719405) (lf 3288719405)) (lf 68725987057693) (lf 3424567)) (node (node (lf 85232590831888008332066826) (lf 103366106546236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107355) (lf 87969520812064) (lf 12685107355) (lf 12685107355)) (lf 15369789605) (lf 107212853870620)) (node (node (lf 999887088878043286) (lf 738665114269679624) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 869299194305118368) (lf 990895278289190972) (lf 869299194305118368) (lf 869299194305118368)) (lf 202318730346544) (lf 1008922877850550356)) (node (node (lf 26940786647049) (lf 6936768482219049484300) (lf 26940786647049) (lf 26940786647049)) (lf 14966972615) (lf 1148555360443678910) (lf 6641539518842936737816)))) (node (node (node (node (lf 1597575) (lf 9371756724247253647390) (lf 1597575) (lf 1597575)) (node (lf 12550774947) (lf 8781541968785162420236) (lf 12550774947) (lf 12550774947)) (lf 14967038163) (lf 3211529)) (node (node (lf 87970662154376) (lf 1112492472388780058) (lf 87970662154376) (lf 87970662154376)) (node (lf 1482931) (lf 8117414153830718210074) (lf 1482931) (lf 1482931)) (lf 105784551419033653416149022) (lf 3178833)) (node (node (lf 51131384569883) (lf 135802974634054) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472891) (lf 990882084149657636) (lf 139101174472891) (lf 139101174472891)) (lf 16711999717) (lf 1116999920441557020)) (node (node (lf 123705863938201) (lf 8117459179931387346952) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486466157489772093634) (lf 1071978770259099742) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16712114357) (lf 900805697045331996))) (node (node (node (lf 13221601413) (lf 9298167925027583557696) (lf 13221601413) (lf 13221601413)) (node (lf 1417381) (lf 107762877202446) (lf 1417381) (lf 1417381)) (lf 15101141145) (lf 3227925)) (node (node (lf 10182836931263069306884) (lf 846775147242684452) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564851) (lf 882795697655808032) (lf 1564851) (lf 1564851)) (lf 53332690051153) (lf 3277151)) (node (node (lf 121508719730843) (lf 8117197971152999383048) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 990899681972944944) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15369609389) (lf 878300895061114926)) (node (node (lf 1859747) (lf 76971182768140) (lf 1859747) (lf 1859747)) (lf 13490495625) (lf 2040053) (lf 1035922481959714860))) (node (node (node (lf 9740061028098481635332) (lf 98415686041612) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 103362683437070) (lf 61026049777679) (lf 61026049777679)) (lf 14832853147) (lf 3195173)) (node (node (lf 3825475609) (lf 135801497845808) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 990899680899203104) (lf 12416622761) (lf 12416622761)) (lf 7181492323) (lf 3482023)) (node (node (lf 17044242358287) (lf 882793497021906952) (lf 17044242358287) (lf 17044242358287)) (node (lf 70922862567473) (lf 8781650074967428808752) (lf 70922862567473) (lf 70922862567473)) (lf 69826438324271) (lf 963877535526600768)) (node (node (lf 8412526040113757855876) (lf 720652911562194956) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14832738445) (lf 16980598973) (lf 1026926277821235264))) (node (node (node (lf 1206988891270258698) (lf 990890333708189708) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4362477613) (lf 1071978764487606286) (lf 4362477613) (lf 4362477613)) (lf 12839492374438441861148) (lf 3440955)) (node (node (lf 102814874558611) (lf 135802975191110) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845856923) (lf 792723699739787300) (lf 16845856923) (lf 16845856923)) (lf 16443547845) (lf 107215269789760)) (node (node (lf 1318945) (lf 792708306576998408) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8781641074365243818044) (lf 1597507) (lf 1597507)) (lf 1007667) (lf 1117010368419266646)) (node (node (lf 92919941079177) (lf 8117360102938608271372) (lf 92919941079177) (lf 92919941079177)) (lf 6510223433) (lf 8658083965) (lf 6641602571436743295004))))))
set_option maxRecDepth 524288 in
private def p23319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eea2ddc3f717e5143e2d7850e8a1716bc285450d8b5e1432179c29905e5106e2d8841a880716c420145ad8b5a16ea2dec5ad0b7910762d8841c873b0e041ce40fd80ee03f207ac07701e903ee03b80fa81f301dc07c439787020e5a1cdc381073503de03b80f6812701d4049409580ea0252047c075011d0e661c0839885ab0d0416a407b80e601ea03fc07300fd020603980808d130fe4621466d8d2219b232cc6e90cb11a1e34486868c731a2431c43c78dda0f1a008c6ed0021197e376865e8d371b1435646998d8a1a620dac6df0369186637786188d2f1bbc36446858d821a1230dc6e10c3519e637086968cb71bac32d46178dd6185a33bc6eb0d7514ee36c853a878f1a741e3465b8d360f1a159c6790565196633b82b2836b196c0da46198cb206d2008c6190021186e30d80108c2f185c0084bd587de01d45ea4bfd80760e3a5fdc5b517f92fd62da8bf4874f0e141d3439f870a0e7a2fec5b50bf917de2da85f688130e1c204438d87060e322fdc5b50bf50ab614f82ac8a3b16dc28e43a5870a0e921d0c385074113961c484e487170e0c1c5439187060e421c7c383071d2f0e11f8bfa8db70e0c5e146bf8db61afa625c0731895087e010821f020d32f611a8bfa997708d40ec4c5d89b2317265cc3f907a9325e22e8c96989f00e46274c5d87ae317265bc3f7183113fe27884ff0b2532d61eb838308220e42659c09b07be329a658c37117f132be04e8c9b8782326a048c04d00ea0e0430f86330d2a0184031808f01220e64065834303c219d2656c5cb044d32ae03a861f0c66018404780d902a606aa5fcc04f17f132a604d83df0286329e11c808a9947025c6514bf980a20b4233acc4900c20b6c33a466b87ae026c5fc4263856619dc374866b04c532961fd845909aa12d2651c3df0286328601b80868c471a243114c9f87ae2fe264ec13906f9326e0748071842e01be037801300e132661348222841f011c62441df841e0b420ebc1df002e075a64bc45b0b25321610c82d0981330240938c849813277c08d8a868cf70acc348867a8c8f1bb432346b398121aca610c5390a6e138c28e43bf87060f5c1df803b1841325630f86278dda189a649c38707a932461c18041071d323e06e8060978b0a845e24c8d8b9a17e2180c2a10601322e0dc82268da31ba43684c8986be2bda643c1230325321608889d099073164350463d8dda18f2640c62b0caa065231fc6e10c7d1aae37486aa98ff063c322c6450dd6193a61ac4591869195e344865698fb0d740c94c7b85de08a263cc38300760ef41c74c7782da314a63ac0ab017d31ce23183d498e3008c1ea4c6f85de089a636c4650209316e01e8c5a98d70f54634c3890b25319e22c83d498cb08f45fd4c6383e2037402f4c6183720752340c6ed0d01317e260847e98ab00540834c2388161202341c03d03723152317c6db0d050f16344862e87870f141e18c2298bb10442474c5b847a023232ac6db0ca9316637686b298af08a401283d498ab08f40ea46a9819e1aa2629c46502053146015807c989f06e40134c4d8a2a15a2625c07d0c4a1bac3228115184531260158062988f0bdc08246f3821e30ec05586f28c971b6c3254c45854a0a8c0134c438a2a0ec41d146738d8219ca620c015187f0f840464c3d87ba0f5261dc0730062048403d4bbb83c62eea25cc3db011912de25c83d1096d190e2da834f0c8517e62da85f898730a7c17082ac8c6318c4375861c986f276408e8ad0986b13542494c3380fa30c62008c2f8c5e1a243534c2d86960dd2310c6e10c4130ae0948a9885e30a641784c2985760adc0ba4c2788ae058c07b4c25834a0de2611c0ab01ed3086208838c8de703dc5e7862485970b2c0ba46f18d2e1b8431a468f8d1e1a44378467d8de619f2163c2c701dd307e2778592983b0cdc2a34c1b81d201a260cc4230969305e07481ac982b10342c946e786a615a2354c5ad0b2a100c2de86e70d5119d60fd82b30cea199a609c5a5055d304609889d28beb16d42e385f486570a7c19582dd0b4a0ab2373c6f30dc51a3634686e90dcd303e2d085ea85630a7c158417b86aa05d20bbc177058e05ea4e4c119139130360c88c0b8c4e302637686508da716942f546cd86960dea334c6df0da5190e2e785f883fb1bcc36640e385b607f407186690dbe190a603c5a9055d30161e080e900d9300e2e3824b0bd5300615085b50b9e164a155c29f05550abe14f82ae97ff1bcc3544bfd8b8e17da5fdc1b904450df622f810285530a7c154437986fa0adc1bc4bf982862fde01f808697eb0d2c2fc4bf388460e825f8c25307c200f40444bef858a0dd25e1c03f17850e8e1c283a297db00fc1ed808897d709a42b44be988fe2f9e31586b78db61ada202c4050b251996360866497cb11842c94be384ba2f725f0c46507a92f2e0198bcb00fb01cc03e4bdf808e018a5eec07501212f6e173837a8d271bac3494bd98cbe1bb430f46758de619d25ebc0dd03212f560268090978f0d542e38bc697a718945e8c6eb0c612f3e3758644979b191c3768632979707345e4c6290cc31b8433044038806106a5e3c5b5095617e20f5c5b703d60b425e2c34f0b9e0c02245c327091605425e1c3db071d2f062da856103da14725dfc55903ce098a5dec215040a0b4216ac2d5060a0d925ddc4dd0a19) (q (ReplayFast.packedGroup 6 0x1ea641cc830905379622983c68cdf2f443374de387e605740494de197a237526efc01b00d937761fb83d49bb7139c2ea854a97b3172c18041cd97b20732693c3e11a4d37660f882909baf118c23084fe9bab01341f7808e884f109c1d04dd3893e374620c83a09b9f09740494dcd80a60e141db85ba97c70fd45f14dcb848a088a6e4c45f07a9371e1da86de9b8b0e141da85ba9b2b02ac6ca4dc38b9e0d3c2fb4dc1807e0f6c6934dbf877a348a6dec15d098636226ddc46908ce13fa6dccd9f1afa18e435c4db7808a0f0a6dac02d008a323c30f861d0c8e2f441e14db382aa2eea6d8c411075e0e326d7c239011936b604c8dab84720222672c077070201340aa801119c936a601f83db08220eec1c64da789a612326d2c3dd0a8d36760f881c8990b00ec1c183d917fa0e3427a8d9d1a1903b61038c8481cf03b407382d098d711641ee84d3091e124c209840d0bba31aa663cbcf198d368e22c8c3c9b430bfc1144d478372351a6cfc4c31a0d367623483d49b37187c3138c189b330f1403e4d9782ae115c35d4d9582ae115c07b4d9386ae0a3a6b6c1211ada01ea6c8c2ff1a19191632281909b1f114c0aa8ce701ed363600e81da9b170bf417f85f699730e1465c4d899afa361e0c88d858caa18da6c1c4fb0715360601c806900da08240514d7f80ae0b426bec3f31af90f0e0aa83c3011d35f60ae808e9af7107c2044d799ade18ca6bbc04d07de05540878d75811e2f4c03d4cbb837232ea6b9c0dd0f1d35c602280609adf189c61d4d6d8c5218846474d698446089c0f4834d04e135961f08d649a1700fc12284b896cf13ec36d44f39a1613cc1f08d69011a00fc5b34d6b806e025c0434d69848a13ca6b3c3e118b53596122808c9ac709140454ca787c2026c65345198a320e926b0c22f00f9357e2ee85931abb144c6adc1bf09c913ce2798d5b1a462d9a356c1630d5901c604e80709ab70f042794d5984ca088a6a8c3f302c6024a6a4c34706e934ce319862700f9309e2d482b096f702ac08a869c96ef07540ec850505592dc61cd82570a1215a2598c5d508f52c2664b83d494b713f46a44a0987060f641ea44f39a66282452d8d5116ee13cc5b88b0916622d9c1ec84fb071e004c3448b7b025e0fd412e8c269aaf16742f54d2d88d20bfc0834b7987e61a3a584cd1f16cd263611d854689e72ddc6ab8b0916ce26341c183d909f613cc1c58d2d16f6102c628862b025e1adc5bc4d5796ce141e1ec85069aab095c5f94d539a1e18c402f4d2f87e634ba648c51309c9141e2838c909aa334cc6a84d31845e07dc698820e9aa32d9c1ee84fb08220e2a6a7c53903ae178c6a6c2e30559352e20c83989a9306ec69c4d47847e07626a2c45d08be0c026a1c22f03ee35066288c95189134fe12b8d3d8476088a69ac3dd0a0a13dc69a4d3b88ce164a69cc3dd0a86324e2f185dd192e324c2c94d3787ba13e42778d35992e124c24785dd182934ce1dd8b669a6332546284d2f82c6023a279c3ef131a347c598822f18a22f4c2794d2d8456151a695c23f0a8d32d60208507196934a61f08037012e349e12280888b4f0e0c1c7838d0b4e0f5236fc3f90dbd349611d82170521340611f81b904223402685cd0b16cd348e1ec8d249a17342c1ec8d231a4b13ec5fe4d23877a342a690cbd317a9347e11d8cf09a33189c0404ced807633b2685cb671a1634561f0824519dd169e23185a69a172d9c4c68a091a16042c0158d1904762cc404086290c4208fc58481f714b6011403183a90c4a2f446878b7b1a2a2dc41ec84fb0d12004c1c74d159a16042c01580810c561adc31486210c4a2f440fb820f16ce0ea41c183d909f60e2c205841116ee2de45bd8d0f14b52de65bc8d150a8534762ea85428cd30b6c3344d1b8082141c1c84d1999e22d9a626c3f904d231322fec34f0b9e17f260fc4f9183d345e1e485468cd319a41594d158baa1202689c3010b961522688c27717b9343e1fa84f29a1b103c20a85929a1733cc5b34d0988a603ea683c44f08f934161e2807a98370ea460d4d03884e035a680c03919ff13f40ec4cfd89fa151a67dc257178533e61a68300984f26343648c2699ef1a54313807a99eb168c2f54cf3845633c61ec8cef89f6151a676c3b300a601a2675c0ab023203da674cbd1011d339e3258637011d3396319808e99c713642494ce1803601a266fc2391931337628a839e99b70e3c1c685a7881e169c278859297c30fec5f04b79889a113c1ea83fb16f1336612b8bdc99af0ef41c64cd580a6009a669c423073d31be055845300ea334412b8bdd0c66191c0088c4f036231ba668c223044a06c4177861b0c9203ea667c1b118f533363198647199702ac07b4cc981d201ba663c6b108f9331604d8cc497ef0f6c5fb4cc584722fb2279c04517c506ee0dd84f29987099c1684cc18a1210641ce4cbf825e01fa658c40b08f9313e2298c4b815603ea621c3691961309e4c68c19805601ea5f9c3f918992eee022808e89e713cc379c51109c91a3e0228bdc8bb71a3c2ed41ef8a2e07ba377c03100f91bb6108806c8dd709745ea46e982c61a74370c009011d1b7e28a83a28db3080c10982d08d9301143128bd117b91b061fb86c08d8b014c1c28c4e8d83116460c4675805619d235dc0770de51ab60188c4a8d3b01dc61346918b5e) (ReplayFast.packedGroup 6 0x113c1f6865a8b4f139c1c543e389f613cc4158b8111ee0f8c5ba83e50b4e011c016806303e20eec36d8a0f1c06189434985350a120e6a47bc5a70c3a1a4c1f18b7511ee2e1427983e507362f442ac8bd514bd23de2d383e316ea13cc1f2861d0d260e6c28486210d460f6447c88f715422e0420084bf17060fec2b285f11412375c2a183bb15b333d41c54aa187c62dd402385a709e618745be8ad91542297a662c45d08b613fc70b4aa197a233147488aa11c7f117c09c8c5c998b116426a83fb1c1d2df61f286210d4637ac4158b809673011c647482b89f6385a2d3c3e316ea0eac5be43e390562e0427985a707c60fdc5c1844f097e2ce42008e3f007e3a94507840b17cd2ce62d38a5f008a0fe45c283f7170620ac5c086a10d3e189c5e88d0f1afa2ce456c8cc51c06283a2d3cea9141e00fc2d38e3f87b20ea427d838e8b4f3aa4507803f10562e042798ea707b20e0c47c88f7075e0e342058e9907aa169c2268b8308fa0f9c35b8e3e9d333aa4507810b1d313aa6279882b17023a9c1d78ea90026392c5c1844f17ce3aae2058ea49d530f641c1838d08160f542268be69d4f0f6447c88f7097e2e0c1d78e4b0026169a752c3d9075e360a751c3f31ba520ae20883b109f620aa68dc3d91a3536c61eb8db08b5b0f7c2d64e9987c2091474c4ea1898e100274fc03f0822392224fc15d07e6130c227849e9d3b0fac6f54e9197063a4474dc3f3011d3a66046803f16dd336666c822299cf339c6754d8982ba362274bc4250969158e2b183d49d2b09a465e42ab8b4a0aaa749c3530bf53a4652f816317053a3e1f58ce999d230625e4cbc9039d06b626a81ac9b3700ac0228d9b00c53466319802b1a313a361a483769d170b8c2cf82aa9d130fbc5b84e738c5e18aa2fcc5f90ac90a5612b8294985b17a42a447078e0e009a361c2e9185907b60f68270893f39cc24f46398c721b0a743c32d06f13a1662c847e9d0709043de424f828e093a740c13d011935860198d609bff117c6ff4e7f8bce164a623c45f027e311a71ec4cf06c638f245dc3f31175319e1c28c66849f00f41274e7d8c66191c675424f849e023273dc0471cf30eac6474bd7824a2f5a736c35f1cd90bae175821a85c30b841544cd387ee334a664c09d1991088617e82209cef03640ca4159809205640474def9bde018273ac045191d35be6b786a0997700e465d4e738d8618e40474e71844200840834e6f8d46188464740f988a6055407c4e6d8bb20c4a735c6331cd3189c7014e6787be04f4650416b815a05ac0814e6585be0aa20dbc1ff036e0752728c2511ca1141628284f70b25398e1f483e7173d39861e685469cbf0bdc1124c7188d20bec6384e0f87de383a645c23f191539761ee8df9191a0f5272dc4fd07c2094c2a34b71809a2f443498b7117b9396611c83e11caf022400b8d138446089c1338d129cab0f8412a808a9ca7114c08980f699af00dc1ed8cd69c2f0eec208882a9ba7113c33b8bd1098635f40ae80431ba5383e3498bd1009a383c04784191c2d39460dc82f7044d0e6e023839a9c9f13f42a24d0588fe341435c4e4d81621022725c385075e16ea201c0cf0805146602b85189aff01546bf4e4987b60e322d6c13d0b59391e37486249c8b0a9c11687fe9c870f7c62d44b388b20fdc2594391807e0e42720c04507d615362a68060902336140c94803902238e44014e3f8d4a1002618cc3100f51fd615387f49c7b03740ca4cdd87f2337271dc1c5038e0c5a638cc71020d0b1e17382c706ed38e614683789c6f0f5c01d83909c6b0fbc7074e2f87d6100245dc163177520c6096882d84660202415c3d7071520a61ef814301151ef61ef814701191eee3de83ff0f75208e0228def00c503ee05580311c5e03ea187c2a711750c1e183883110520c144164307860e20ac1868824860f0c1c18788228cdb19b436b4e3387d62f72278c4f10a22356a374cbcf17a20fcc3744e318b7216cc2224e2f8c9618ac0404e2d8826325a715c3eb012538a62db85b50ac9389e0178e25808a018a711c3cd011a005c1134e2180aa0e8a6a8cd511c3f2f3434e4e1d97f201b206bc0150026035a70dc62500f933a60228ce90c49386609b8e089c2f054c25a4be7825e380c5f3847c9c2b113c1f383c6892f01341cd427584ea3142248c491079a125a6dac10d1b6936b601b8dac9c2717bc2504e11802a021a707c04d07313836232816d096933ae2298cea9c17091411346878d0e1ae213ac02b008a1a3c0478c4900c20d0c064827503c219d2704c3cd05ee381e0838e058042089a701c031025e01ea700c047073136de06e810d0156030431d8bd1179e36da6ffc2f7020d36b61f08dac9bfb17241ea46038772014c36f45978b2e16f2180c345060116562d285cb06020adc1a68bc305550d962ca860306c937ee2e385f898bf113c62f4df988b20fec1ea4df7897e113c24e4247848e02326f3c1291bce37aa6fac5d50a91341e25f8d068d571b44355850d0b02106a346c1390b5b117c24743658b5a1a341b24c8f805a323a075c03f049a13ec0754c2f9be630bc6f54df3805637c6094807a8a9b188c20040eb811a0e44244854c81cb03ac07282d09bdf33a430e4ded8b6614ca353c6390d4d33960558ce49bd7133420046238c461a9a6f4c0471adb00ac6b64de7985e))) (q (ReplayFast.packedGroup 6 0x30fa032c88b07d600dc4708125107e010c03288d707b60e342058db911ca2e0444d8c458156044a5c0c46502763b5a41fcc4511ad1ff640988ab107e23942638b81028e365c44d810d0ff9365e22f8ed68ffb239445582bf0586226c0bc81570ff92e06455883f11ca204c43483dd1702365c44d483f902620ec05383bf11ad20ee22c814707be17a424948139156204c417c4d111d9204e46882bf056a0dcc455858f0b0e0a8414f88ed06c220cc41d830b06120c34409882f107e02142f584890a7a029c71b88d6866b092c10584fd1c9e0cd40eb4b0989f22c227b3c56d171d3d960928a149ce308dc7384e538842394a7b1c56d17393d862b68a2e9ebf102c7244e538162394a6a7c3a90416092427e8e4f1d7a353a7aec0b11af53d6e1ee8b808a6b0eec29a4f4182ae297c22b8f409eb30bbc0844f3387b213ec7994f578816360e1ec83bb1b053d562b68a1a9ea73b7c56a4f518ada266a7a7c3ab1bd13d361f08daa9e970bdc0a84e7188be04fc7384f498b4a0ac2622c383007631127a3c03310593d1611d82909e870a9c0e74bc9806200d44f44863825a0a9c5e4808090c3218c43082d09e83191c35e84a0953f045454f4f3f980e0cea73fc0171a792e062f48b808bc3178473f4bb9899a2ee24a9c12d022a254a729c40d081130e661c81d48443099c11046e182aa1b84729431d863a042279ec45309013cee2b683e2865709241954f398042040a195c20b09fa0cac7274f379af6164a738c2f71ce126be6568cf8895f12bc4d684c5135d3cd611d85489d93085c1258ec89e67092c2a34f318bb2317a53fc3e914fd3cbe2ec848285eb0fcc6f7418b84ce0bd20c1c183031637ba796c3dd13193cae71288f90d1d3ca630e820e9c270fd422b81631c253c9e0ae8dd49ddf14247774f2591122f544644b7187de0fec5b84f238b6e16cc29b4f2184d20a426ffc13f1bfd3c7e5ea8559092d3c762ea83169e3709a4114418780fa189c350862517a20fac7808bbb030e38ba6b8c2690ad535be6b78bd683030fac350869f0d46189c5e8862118322eec0c08d709e330fbc0268d7917b9034606880ee9e2f05b465b4f15878a3142789c269046e0a3a788c23719313c3e00e801700d13c3619182269977082465d4f0b825a13ca784c0ab0c2d37be0228dee9e0f16d42b34f05889e11ea781c0e5089217046bf449189b2124219cc29f05420ce2780cc51192a35c212fc3f5008a18943148bd10c42023c5ee825f00c13bfe134828e9a7734ec08446758a0216940eb425f81920d0c12f86749dfb08d4147429583e20a5260ac41318292e0622f813f092507962618b80820b04e408241b583ca06d277dc42501ad12460a284909df30a8415182289def170422445618ac214ca77ac5b90b6a12da779c5b3089131d608880dd054e31d263fc15718fe297a778c3a10a420e9a34dc69b08353bbe12b85669ddb0f945a74eeb883e164a4b4c57112d13ba617783129b4f11642ea8da68ddb00e41e086ec815b02b4013420d897e11f20ffc20d03fe0b424c7c3c1131d3b9e1538310999704346654ec3801e0312711c3df1d0107be0de81ee9c130d8c2648192840f081c28b853683bf08040ef4c55827a117c24a424184820bdc09d8e091c4631540464c97827a041622f810486930d241b945e787be3b0a247ce2d091e179c64b4e2d892638b42484ee5824e064a771c4cf1dc30d840c94a89822a04840978a888657075c195829695f3114c08e847e95af0f342a449b195ae04cc57c44af897e132c4d844ab86de0f8a222c4ab095e111276fc24b1d752c261ee8b089b3f04a46cf4edd8792152276dc95914be269a76cc453089e2ae276bc2a50542041a5dcc4c709a22ee276ac57307c53b4e0408e73062130e62d48c389a7711a469d4cf9844e33e41114ed18042040275ec3dd1d793b3e1e6854a9d9b0f242a540d58b7203541684ded8b6e37b26c7c523051d30d61ee85e9028a30d236dc6db0d3d339618a84e70baa15121b2c3ef19c90b6616c836499b70eec66d43c3821a0f0a089c1131b1d37261ef8dc88d5b115c35640fb822a03ea765c24919f903e608980f89b6f00b46db40eb87c203aa0dac29b0369186614d861885eb090c17a41b7807206da24bc3ef092d165619185948b2f0b5c2cb4d7b88c235ea627c119189d093e1ef824e9c9300fc724439187b60e42764c09d06de0a5a763c6170c3a018a762c2ad03ad3b0e22f8cb899fb0f7467e4da387ee0e146d14ec188be04e42494ebf868e09c2750c5e91d413af62f4854a9d770f74616455f8abe1282702c2f71c0a040275cc6250cee128275bc55b094116ee1c285ba9d6b09a472f4eb3853a0a6468446e78dce1592758c03100f53abe1de85068ca718fc3294ead806e30fa25cc03f09713aa61f283ab07353a9e22c8da69d43117c09f849497cf05b4232813702050bd617a822496df113c5f3498f81ce01b21f1cb6f07c60f044c74e99806e349a691c25d1aa12dbe1f1898f1a462dba748c0371ac937660d88c7b84ae31ea655c0451955365608a807a9a9b0f9c25f840099b30f7424743e387c62dba634c423076a33725ebc3e71d412e160228d7c9707167c6a64b81889e11fa5bec24919f92dd61c38c68954319545eb4a5f821a3652507cd791af923e612b8dd891ef0fac66c46db8702) (q (ReplayFast.packedGroup 6 0x8b4183467d8c0a185442145998c26184430088408b1f282c08c89cc888b0e0c1eb8df8873300e46c6806c8583047403d42bf823608c4040418180560eac0c0822b030d0a861d583e5185d091e01e82468313011474d4183868a174a07bc64701ed010602083990cfa0a84645843f1df2230c43881830b1e06220c1cd610c4a2f4412b827305820afc447827117aa060a1ccc041073210fc43843998b32010437786250c4e1a8444783eb1c5e1114428833711ae15c4485860311f61a4c5e8804d1d120e646ea83fb09362422222c041111e1bbc1f584448cfb0cdc46b466f87d61a3a2fcc135194d176e124820b09fa075a2e2c3b50b89163e2b985710b1e0afc49583f90a2a31a42fc45c58a2a14da186c1411ca90a8e1ee8df8841b0f64106404180820a8a161c3bb0a0d0a8e1ec84fb07760e3a106c4fb07620e3a020c587054600fc2e2885f008a0fac436806505820afc15a82c3061a2f743198bd118b2191c020815309f6360c70b840b10fe04c4675886102da341c4404041808200fc43282a700520b0415f82b505860a84152863b0d6213ec6c18e17081621fc09880c5015621840848465089a083444045c5854601042e28889117e0fac096844518311716014806505420a942ed807d0c5218fc2e2888d054e04b427d8d831c2e102c44b830b018a2264055888708ca05b408445c58b8a176e1178233066e23422e2c2a307d600a403e84458c4a2f44347830d84ae3be2151c041007600fc0148013108e212c427823300fa18945e8830d10920a8c150822904ae1a245ea8854861b0b0415f833704e23be2185c4bf16dd01962c3806486130f6427d854280cb019476a844502460194222835d04e60afc15a8373087e0c24051830c86130c241858065088a0d7415182a10452095c1788c8b04e60afc15a83730b32175429e843f00ca09cc14f80a30f921f7c2e2807f10ca217c0e38bd50cde0a0a2e2c62d0c4a19cc3428bd1050638ec792430986160194222835d05460a84114825705e2322c13982bf056a0dcc2cc843f053e21dc464812700fe18b4339828303e2028c18683090a7a1f7a185c065088a0d74139843f070a0bc415182a104520afc15a837305820a7c0518271061a1f243eb83f90a820c2c1ea879b090a05422ccc22b05e1161e12182f0888b01942b988b8861b0a8414f87c90fae0c343f1443f85460a8470543098f62071c3e441838c0623ea0c0c07907d6016c01583ab013e06041848401030630621a0c0351e850ce615182a11e350196032833785460a84187c23b044d0c2601583eb0c4a18a45e886211e550b5627d8534831321441d588fa82f3136c2214101806230c2032c8ab031223941f3806510d230ec3128627179e1a8452f8bd711360ea45e888e511560afc16182a1054a222c0be815d021237541e8845f11b6374c470406591560b5442680370612236c0c488e502f2019425e82bf05860a84152888b02fa05740268dd50c663164323810114be362444d80b90212325c226847d11c1040615082a502160434080889a86130a8c152838519a90b560c488e511560a8c15280dd05aa0ea41d588db11ae0e14184803f1d3e009c4708043024a36f444543099156019425e818911ca03744348c3b024218ac32a819102ba222a16ac8d705aa35bc43442d58706037401682a3054a00fc013804300c218745e88d7d1115063609e8d96831322ac0c488e105aa21340c688db05b30f941d580471cde37aa0c6c2d5111622ac4268065097a00b406e8e410752334c476851506110626269806482f30c3c47682bf056a0dec03288ab05420a7c0bc87c70f921f2c1a08361087e10cc21e88d10f221f343e98189030a0b6426d87a7088a1f520bcc2d5109a0afc15a837b00ca12f445580a702f2134c19b8b81031a095419c418d810a063219bc8e111da163c2c3829f11a217ac1b085d910690636470889b08a6042c45582a1053e053401680dd01560cec05f85d50c7e1ad423f4179814e213445582bf056a0b0c14f88e509b60cdc09e80ef113605e406e818c866f239445582bf05860a7c6cb889b02f2055c08687f8861f0b5405282d5109a0eac46d88ed057e0ad41bd806511560a7c3e4836111a2062426d8c69061106262698189027e365a184c56d11d10b566df88d6831b055c3fb418991ca22ac15f82c3053e226c0bc81570f4d019615f82b506f622ac0c4886900ca06344688309061e238426681290f460b543f6833705e30a8c150822685ab0a7c3e782a10fb20d0443488ab11c204a43d182f10c1e0b52178c5c50d1619f417880f102950c3e4558065031a0c2446882a1053e11b441787d90f9e0c3c2e285990c1e176c16a430f8bd21fb20c6c8ab00ca0634184c82f0fb90636455836111d906263fe88d1057e0ad41b9806511560a8414f818911c213343ec87cf060a1f720c4c065057e0ad43fe837311a222ac091879b05860a8409e818d0fb21f5c0c481750f51063603282bf056a1ff41b988d111560b0c14f83090f9e1f240c687911d3203ba184c309061e0c1411e87b88f370a8414f879b0f320c143ce47fd80ca22ac15a82c30ffa051c1ef8d971942226c42680ef021a35ca3fec8e100ca235c45582a3054a0e0c5fb803f004e04ec021889b0156222c1f5811280cb22ac40987fd01460194052483f84aa) (ReplayFast.packedGroup 6 0x37e2798a4b10ca2cbc59680df075636fc4bc40df90ca2cbc0268125165a0fac2668a0511a6233c74e81010d4e1a8434f86a313ee31645e886930c422f546ea81591c6a125c647834303ce25e41de87e71c92102c23e8451083610dc357879301be19ea432cb2d10ca3a74351862114ba0ebc44b4a5d8086014c647897890cb2cb41d48865112f049459684cd112e25e402280dd1b12392c4344897965a281467680d9112e049459684cd089e05743fb819113ee19447248c5919611af60ae844f07d6133431986bd1d6e024a502cb2d1b7e281252bce690d4128160508b2d16ce0eec5964519884616ec28c8cb6930f36fc596451982e2146217ac15d05e923c66998d7c91df34dc6d248eb8aa20e6a447c6e71bf51e3e6f9812919011b661ef824d1d0219a600b8cde8a33146478145d181ca3bda2aec15d109512ce3218566876709a4112436987c20fdc633421382163592101c1e904e1074620084bd0d262f440e8807517ba023c13c8153166e3c7c2aa8b2f0cb6113465b41d1949615c452e417b899a320c6f540d589a6116421185bb196e12cc02a817a80d303a46648213040601a40b8816f01aa3bcc36c4069999203a404e8ef5035e310c1b480691df61b6200dc01500360d14076806c839700bc02f400583a200140e542c58ba233e2159c2c5056e086a0f0c02b19ee125a0dac3fb141102ce60980b281c32dec5e688ba81672d14059882b16b9036e6678616816730344c3802d168a23bc4758b570f1e223c5a783810756011c1d98b61089e12fc1eb8a051c92102c52b80751c8238bc07080db0d421a7c3518c59078e2f44349862108fa2f740c48ea91c4a02cc1a1855d03c2137c30b82b30cd206d21ebc12f02010ece52b8b5707ae11941d984d7130e223c5a783ab185e28140978c190c4a189c70787c707f62d8a447c3d70766223c5b088ed89ae119478b488f968a34544478b568f1f0fac52b43d787ae2a6c08c8b57181a261c5a28a570f1e2d3c1d5879f1a2a02821ebca9b16ae0f5c5a7878f14ad223e5028b450fab3aac185478f981a261c02283eb19ce0ecc5a288ed11e2054c0b18b6109ae16ec65b8cd300261f521ebca9b16ae30344c383ab14ae1ff45b0878f07ae28143cd86250c4e1f1c5b88b628f1f261c5ab8a5707ca011c1c080a1010a2a6c4c3802d11b50f5e1d98b451c9205045f8841507c62c0c15882a70f950ece1eb83b316ad0f5e5a2888f07ae0de45698c2f140a04840188c310f1e03646768b4f077e295c5ae81511be21e7431281851bc11e3e5a2888f00760f5c5698c2f140a048461883bf02a21e3c5ab8c6f0f4610dc5ef488f96ae2b4c6178a05130e2d1461d862517a2223c5b08c39099a32345ae4c3995a630c46178a05024230ec3128bd1111e2d841eb8b4518721e7c3f384d302a130e61d58b4f17d321946e2488f970a295a1ebcad3185e28140908b4517d22d741eb8b57187618943158bcf0caa0ecc61c8b61098e297c54d845f027e0efc2088987071a037400a888f032130e65ab8c2f140a2b4c5f48b5d168a30e44c38c8d8f523d3c5a74c39968a2fa461c43b3985e28145698c3b0c4e1a845a283a9191a261c63783b31dda1002646c3a9185e28145698b451bd20ebc5a74be9968a2fa46df898697d32b4c6178a05168a37cc3128bd116ae0a845f48b4f14ae2e145b088650b7531be2668c39877e2d72618cc13014e30be68a8b44982736fc5a24c0d87762d125f4c4cd168a00b406e83af169e1536023854c97bf0f641c644a3827a359222ac2df03a6304a20ec67b0cb6128c357845508392f5e2098ea696d70f345b54b8184522dbe010810896d70e0c6398cda8cd30eac023802f0a9a018c334850c966b0b0408e8e4685570b7c1554b3183a63a2a584c3d10ba51a9e5eb86a71af92a861c0804707563b1a505c03f048a35945f689cd82860292495c02f03ee2f7a322c1570c8924260188d9483df09b40f748e984863812472c01f1b9113862338e52836b13840da48e18492393a45ac0651169236e08c8c6e81230fbc04848c980ee334245fc6330c4e3582409c0dd102522e605581191aa122ae5508636913722ec0b18e7c8fab0f34231838d0faa0e3a44cc0131c95225e6e68868911f054c081488d87e601d45e8865b001a35f2322ca5f098e043406e8644911706e461c4889805e07dc031488789de2c22440c03f041921fe69b854690ef07dc7134871899a00b406e854c90d321a459a8d1f16d521b62668e40830f00ac0c341cd805e073471248699daa13ca344c68910cb004c106454d87ca0eac2a648618aca1b9c646485f86c60f8a42acca7026a3962427c2ef191521360dc89ae90970fd46e74237846e3ad2424c01519c1211e0978be9197d21166908cbe90872a545a08163149921061a68226907b0a141728d48906b284402689bc905f0f843ef4813824a36f23fec16319d62f346ea43c59b3e04a46dc86b900020f146f847f78242303461d47df826a35aa3eec40b16611f6631c849c8faf2b5c24947d589c634323e9c32502a11f3623283851bb91f1e31986951e3d097e3128bd11a1e097a3d8c16d19391ea672580131b611e9e044801719f11e6e08e8c188f2300ac04046ef82aa3752345c68b046208bc582468b965a08cc57d467d9dba15aa2ccc5990cfa20f43038844860f)))) (q (q (ReplayFast.packedGroup 6 0x306c617842b171e0eac4cd442b983610bc2158701070614b437c81f709fa2c52215c475183630bc1c18385085e00ac03c83cb079e01045c78915173a0f94097842b0a860f5c37b84190baa2d7425e814f1c1a2b1223acc1b185e10bc23a8389079e15c40208d390e0738a449644758e020e0c1e7852d0df215c40fb8041122a2c5452d8ba2885f0e0c4cd442b87ca1c040128019003e008c3828e01085e10ac34a87070e06189c23a8c18985f0e0c5cb4c1b98360f043804c1b8032007c60d4c2993a204645114b6f85ee090c5b7822698270bdc1218e0697fb132c7974bdb87ba177467143ed87da01340ae808f054b361463e40b1854a02c428241b785720ab40db4ac597422af609789c88743004c00a842108120f441d0495b982a35ea146cc1107b20e3a145c28d051601ba3d1c7a3020d254e1de803b17be0f64642840f17fa0f4427f82ff16de3682452cc291d191c7609689da815b04944ff404f809e02b2142c2851589074e0e98e648e330b9414583748e1b1c3438c80b90e39228e08a89db021a273a418c1a717b51b8e37185968d7b0b741948374869330a41a44639806620c22a9c44f07d601d426686bd1c2a15542a980930c7212822bdc44b088616fc77544ed899e3cba0f7c1ef131d13ae275857b09d9227e2dc8ef28747094475e41158746146408a88a112a522762b680b2822b146408a812d113a0efc54e489d9142146608a812f156e1464097811502422a0c1d18caf12b50e8e44e83a302420454541812d021613cc26c88a7114a0f742f0c5e9091e124c1c483d1113d123e716848f081a1782450c2431d750e7e2dc85b7073d227e1218c3d18263af244ec12f0746045455b43a3822a04bc1d1807908f222747998aa6913b0e8c08a812f0a332a642b98abc8747048408a8a83025a042c1d18a9d113a227c6628c5c8747048408a8a830746144e20885e909210e8e09081151506042c61783a9075622844518aa309b20e8a272c4d908b214621d1c3dd0bd234dc71684930a260f44272801d074530be76f8121022a2a0c018810b0bd230d40208a95155213641f38c2f186613145564c2f87ba124c451822b045e3b3c69a8a8c98470aec15b817c98270f444434c119bae06d2606c2dd05ca076a604c02517b30d141a3822896c72d742a44b618c161d9a5aec5df0bca2dd2318c1f7005e18c25abc3e5075637aa5a7c3df01192d162648e12966f04dc47440d581aa23966e283f711c92cce62c8df508fd1a961268c3e80d30ef426b80688b4f1adc3528d4c895b102c2d343b980a60ee4036446b875634c2203c407095a11aa564c9af0a912b1e1f083d4958b0b940f4821a951322ec0b18457199903de07b8632947b0e0402688da9153088c11281bf05f234322cac22f0b2a13ec27e8abe8b2b08ac2a2822b045e08c46d2859515862b2417885d50bbe179456388a91cbe2a2454148a98b2a08bc11582311b4a2b245618ac705e2177c45485e50baa00c40978a8915060bdc1138021037e34ec0a9825700f618945e88a3d01260fac5604a89825e00c4454845305823414312862b09822f3c35b8ac5189e1204177840b044e00840df8f368b2b08ac1188da5159201e40dc8c8b1ca22a240a5859503ba00e42a2831f00f209cc0538b2f84fe1e722cac22b04622b247288c8b0b2a1512581c5a505592b265648ad495a7172c3694ac987b2151a549cc8b17860f846b384fd069a2a4c2a54a8b856e09c2543c2571b952a0e5418a86950b3a2470d4a83950a2a2c5414631808a38943188be2950b347c5424a9f87b609346774a9b85b6098a545c5731515167e2ef859285c70b8c2cf8ec51d152a4e1938bd894bb17d42a447d78bd21f5a525c1471ca9281619b88d493ef01044804925808224924e9c04d141d272622784bf1a09261e2ea8c2292f317bc7a041d19b6a07446db48dd9b62004c6e348d580822372469c09b17d91b263648c508357053c0d548d18996133c56e48cf930204bc49a4897870e0e0c1e58493082d21961e585488fef0d1c144837a8f7b1ef47b289da8fd72a243f589d3021a27823f6c5cd17c91fae09289c88f7b04bc0908ade83d707ac29c447d806e1ef20f5c1eb0a6110de21b847c8fd3046408a8a2e8e371c6c01347e789e626241d58b648f470084114469d95be131c5c8458f87c2150a21bc10b0d3a10da23cc4790b1e04bc54f458f88f2163a3d0cc0909e51e4e27e853888f304b408b8c1088ef11e423b87768d5f00ac780469d88f211dc3f443018b960c0223ec4370f4611cc3d044378f4a1fac23a87ec83a30ea47af40df89e6281406f8ac9165a11f45fb8135152602ac0e88869193e2ccc08583bb1c92102c21b8a4a88fb2cb40e88869130e25e406f8ac913ee11f45998e3f15260384525447d89e627dc0e88869165a3d5c18541d1965a037c56484d711aa23440e88b2f1c960ebc0098519079a118c66d41d1877634544fb81d110562cca0e8c98712f213cc1d5838101be2b2426b8a4b07d60114502846d025e380c23e8d9b0c4a189c1fd86a103a111f61d58079025e30643cf8625029e1a4c6a58e0c886f114c34e84bf198d037e59683bb01be2ccc1df8979086e2cbc74f89f71e9e13ca21bc0df166613cc5968411077e1ea41d78e4912f221a44fb84c701ba1fdc0ae8a4a8203057426188ab1709) (q (ReplayFast.packedGroup 6 0xd8c457443991b20d8c459443383e210b2201c38308722d7446c885303ee231a178c2ab03e20d4c18781eb07060bc42018b2d06c62b54216c019003e3012178c2ab03e20d4c16b830f03d60e0c1af8afb054e184c3a742d78b660bc414f8b5d05ae322c74542f18b3a16cc15581f1061e07ac1c1835305e210f41e089f716ba2dd420185c706be1d1c30442f1855607c41a981eb061e16cc21983830032007c178844100da10b42018b5d0873235c42881f7118510b61c1835f167a25ec57d83ab054e1d2a201cb2d131207dc5824353804a006427e81da85e316742d982ab03e20c3c0f583830032007c4fb8b5d16ea0b5c2e386090c2a1d5c178830500da2cb4074886485e30e0c1c2876f0eae0c143f342ab861e07ac1c1852b05e20aac2d9859d08aa0d4c21a842d087227dc5ae8b7505ae171c30484030c2a1cb2201c383079e149c2b284030d510d4e22a85b308660d4c395852f0a4e1db43bc8615072a1ddc218877488ab16742d9829f16ba2dd42e384550c0e1cca22acb3114b50d4e2d9859d07060f3c1a9852708aa12a45ba85c70aca165c354cb6d0ade2cb22cbc38306be2cf42b68b428953235c1af88f288ab161c5ae443387060e1447d8b5d0d51100e18183050d521d4c3ac83950ea90d4e39386150e5a110405c870e85570bc429582ab03d60f2c1c483850b2e1be45e083530a8e14cc2988dfb08aa184c24c87850f121d3c30a84dd0b361e042748bc709521b1c392877f17fe10cc201877a8df31be438181ea8b2f1be40f587030a5614f427c8389004a0e1c600822685e314ac37c81eb07960e1c394859714b61c0c2da85c70a8e0bc460f45978df21ca40f58383079e0e142cb87030ed614bc29386050eb615943b287610aae10c45c683950ebd165e37c852b0e5211543a4853d0ec6166c155838907060e142da8bc10b8e1d9426e84e90d2e1b942cb87670b3a27dc5ba452b8df207ac2958a870dfd1aa61c1838516760d7c5b2452b8df207ac295872885571be4155872903d6009477c822911ee1aa416b86130e5d1aa60f5852b8c1e1cc216bc5b307960e241e785cb1926355a155c389004a0f3c77c822911ee0aac2d9852b150e34e42e58d56855723dc012822917861be40f58389070e1d143b38703178a190c6008d8b09322b1415585a30c221d243ae876105ae2f1c25487230d521d7a3a2c6f90e8a07ac38188f7004a08a45e1830f03d62f146c58ac505560e0c309827b0e9e2cb43a3c2a715f51d1647b8025045207ac1e787410c0e1d1c5e28d8b0ad2184c2938744950f0f2c295854290cb0d8c56a46f9861e009437c82e511a22a1c1218864958b0f2c1e785690a46150a543c6f905ca0c3c0128c0906ea0c7c197822694b70f2c29585468df32b143998a5b0df207ac01286010e5e16cc5ec830f150d2b1652d86f9061e16d41a58a8786ea2d7419782f094b71be418781eb057a0ad415b82e916ba1cbc1bc86010c221ccc39684d71bf51be618781eb0e62182c2ff860d0e5e1ccc39682e90df21b32496c02511a3352446883749223090c1ba46f983521be247bc0250486088a468c345045121b615c8bee8d171a2c50389f9045a27a2187c1eb07060f3c18789051c5215b4486478d83d61b4c74585c70e051e2e0a98d748ee700ac1d58c510c4e0242382c3cb070e151c38285c7183d1d364688b9109a22b7a39ec3d3079610ec220848c8e430e0c39e89948e2f1c5c3c0860b0f050c3e1e5830f1e691c7e390860b0e3d1cf61c1838517220eac5c447178c1a18443c5470b8ede18343b847098ee617fc3b8430f84e6281418746098e9a18243a847058e7a180439d430f8e0a009418747038e061c1e30386130f191c161e583870b96307c4c647038ed618043b3470180ba1c5a37fc6ff16c21da237fc6130c1e1e2a215c7090c161c2a0d2c42b0c16183c38f81a50ecd10ae390878b034a184c3b4434f82ba35d20f5c38503d60e0c5c741eb869e07ac1c18a1a83d710ac61781eb07060094535804d187618945e888f683d7090c0f546ed8c4e358458a447597a21a4c78f41eb885607ac11d80b283d70f8c1a781eb04e60d741bc80a30dfd0d3e61781eb070600641c2834f016636b41268b8f15ca266c53583ab1b6a03745568e23173a00b4436442b83d60e0c572434f848a15c41a781eb00ca0f2c01283870a8e15246568c1e86ff307c2ee8548869f0f3c3814219801e07220f5c21908ea10ac05081eb01d2007c3764219870610ac04b899b005a0e141c18b8f14d601340f58b9707ca0f2c1bf8c5b047a04d40a18aad11b62e720f5c47501660e141c18b8f172e10ac0128b1503d6286c04b8a6b133601341d588890c3a2f445438bd483d70e0c58a847501660e145c78911172e0f4c1e58019003e0f3c2358d61133618945e88a6b17aa3754375825702a62e8c62b8701075203a403682190ad215ac29385230c860d3c0f584d71d2d1c061e78e8888eb0e141c18b8f172e10ac04d809d1436266c53583ab08ea2c541c18915070a2e3c48883cf0e020f8c31c86250c4e3a243e38ba288eb0f2c5be442b87060f2c21580b308ea2df458a4475870611d450d891508562814059870107c608cc11d86fa8e030f2c1258b628a5b0f4c5ed4475885602cc1e580191b5510ae21583830032349c50d442f83ee2a82215c383070a) (ReplayFast.packedGroup 6 0x2fd414743cf897e0f5a1e5c04717a21a4c7198eef1d510e161c283ad9a3e029a1c2c385014e0e1c55f439595c60e262b68ae4870f016c04f832a870b029c55f838387c22df2053c383014e20ac5654383814e20ac1a5437b80320a8c1bacae1098a2b92053c32906ea0db41c2838306f6016c05383ab09f627641ec83bb025e1e7c0a88c1d0a850e16194837506da33c411584fb008e0eac1c28d4118a207c431286931d52142429a43858586275a1c1c9e115a211ac1618ac286f711ac2b989e486eb34541b6c34b15950d4e200834f899602ca1a5c57315c90cbe2b8889c86532b6c19789dd065233c41a5822b1e2a1ae2197c32f049a33c456d432986522bb21a5c4fb1b060c2470b840b0baa2ba4097830b09022bac199c44d03690cbe566857315dd0cb65c18532865315b4577431b87f635c214ec29b053a185a18cc63f1d850c3e1df8a6685e3058c1f9811d1ae9031e22986ba81870bfc66d4003818e000c0614113809a0fbc08980031aed0bae22f8cd885cf0eac495410f85ce043c61542e7986e2a0a16bc2f7026e0b4e7688228856b00ac155c129069d0a7e0ae855284bf013424f41eb827620fa033c06705d507a62e38d5683b70d3464541c783d20acc138418182fe0602086c035021906a611e8a92834f16d43f641a589a61b020d0c34b17f5067600b8d26812300ac04841838056097a086c23310c502e61de8c84816f3c8c6104089805e31d2043c10d18fd01ae0958ee2804b058c5414023868a0b7418c8374803f04545038117139d00661c189f70796007c2a184f90032076c17485290b66152415581f1061e07ac1e98389079e2dd40128329065a0c6c12a8c710ba61b3421680230e1638b4390806b034e10ec21b406b85560f4c44b870d0706146423b83531271008e19484410045009617483d30d86060c1ba402385d20f4c196831b0ba61b340d486fd0dea02dc37b40198796007c2a184f90a92076c1878387004601ac00c8c1f0592244200cc025003101ae1c189f6804b0f2c2a4831b03d61c5c1e985d306960ccc1bd4023879615240ed830f03d60e0c1e782bd056a2dd400c832d04aa0db463888a30e3d00660f5871707a60f2c00c802306f230940d4819d0206021c29684790349007e0ed82ab03e20c3c0f583cb07060064012829f003e01ac15e82b516ba1c141bc868b011a0684044406b83b601ac15581eb04fa09e439d87350df618443fb81a90e71007e1e580250a8e0aac0f8829f03b601ac1878019003e0f3c174851f0a5209f413c80b90e6a1bec3738d49106201b420140b983b60ba42d9806b05560c3c0f5838304fa09e42b7873512162d746a4402583b60c3c012832f01720ba446840b9861e076c197886d055607c429e8ded03d60f2c1c483cf070a14cc16b851d0ad60d1c6a486bd056a0b4c1738c93072a02e43c386010f0902e61c18387038e166c27586970dca02e417885a3082d0e563a786010ea10bc63bd86010ef902e605c85bd0e290b5e15581f10a7a37b40ed832f00d60c3c1e58389079e0e141a585c717821af41ba82b505ce324c67a82790e7e1c4405c874283b7076c12182d683b7076c16bc2d70e6e0aac13e806a853f009400c8cfe83b707ac14f81db047e3a2c37f429f83b601ac16b82ab03d60e241c2853d0ec609e42b78573053e1d040e084eb0d8e1b2c0fe86990d221d945e087030ed61494302875b0ec20eb4220805d0e25076e122822b00d60b5c15581f107120e0c0128019079e0e143a482f10a7a1d8c0ed81c704f2230c58588c713d234e4587884514850bc61e5854305ae1da415581f103d60e0c00c801f070a1bfc306876108820bc42948713072a01b402e8990853f07ac1c483cf053e3a2c37f87030a7a1e342da8d3880d70f2c035854300d60e0c18788d911ae0b5c15581f103d60f2c1c4802500320f3c6498b5d08561d8c2188afb03b61b4c2e38b830e0510c60e081c70f1a1d22215c383061e235c46c8b5d06f22cb41e783cb0712324c03582d7055607c42a3822b125a0e0c59f85d5070a2cec012801905d230342998afb0a1210b44bd8b3d1d5204c415386950d020c5a035c383061e236446b8025070e307c035853d195901ae1c1830f11ae23641c38c1f070a2cec16b842b00d60e563b481eb0dfe147c30687650ec20e54218875e80d70c3c15581f1070610cc1d4838516760f4c00c801f167a0eac4bd806b00da0b9c41886cd030510ae0f582d7061e0e0c178843911ae23641c38c1f09f20f4c1e58389004a006400f80230a921c24385834b180210ac17486c3086a0dec12a832d092227e438d81070a3110e61c1830f11ae23641c38c1f03d60f2c29485490e2e10ae18781eb07960e0c1e7833306f23a1c565825518e227e454a810f0e3d0cce0d4842a85e31d6c29486fe85af0aac0f8830f03d60d5c16b82f1066610e421986ff0c1e14a43b8443387062cf41c1838516760eac219443985ae0f2c2a14433885a25ea199c2d70796150c187838305e20b5c1ab82ab03e207ac00c801f0dfe14a4199806d12f6183c1a9c7010ee10cce0f582d706ae1bfc1c184410e7a1d34307878285e30a0415542d7861e07ac1c182d705e20a7c2d2833306a62dd42e3870686a723641af88f4866700941998f0c85e30aac0f8830f03d60e0c1a982f1080610cc21c8b5d11ae))) (q (q (ReplayFast.packedGroup 6 0xa9c50d8e8b0bb2203218ecdbf1b5a1ef443a826907f60f0410b8dad0ad615a414785f30a2e0d5c07381930d32054c18e46bb87f60f0410b8dad1baa2f540a982570ad615a414785f30a2e0c7407386988d530fec1e08dbf1b5a26f443a821717a22f3c3708dd517aa273c0a9825708ca15ac2b485f30a2e039c34c8c5302120c740a88325051d1a6600a8dde863b314c18e81508d2b36b46df85259eaa2862276cd3d02a23ce216cc01d1a7d018e056817b05b2018c02742d589da24da031c063126624e47998d83126e05440928415013e0a9c158879880c70eac0238b570d3e1a8c5e886930c423aa42928509005e018c0f882d5013e26f45ea82571e890b66027869507c209342a385490b4201942668d1509de10d416c8949132e113c7938633024a2cca34ac04f1a2a0b64348cf51133105ee056817b1b5a0f466df8a1482f702b40bd8d1f142905ee027869107c209342a48d1502f62c3c4ca8a65005e0eac1e88e2e886b0fec21a86088d233454248462388ea1872276cdeb0d42316409584ed1289174e1fd8a2a89530d7442f40ad8952013c0568dbf0ba618564fc860d8ae6286a2e9c3c11b7e0f9401b853d0ba62934026860d01be20fc09d8c4515291836026812b0c1a2d0424fc49f0c2336f46dc8419081603640bc460d87c20f5454a80b30dde0554035cd8500d5174e29e84cd00ca00dc1f08dbf07ca174c12a883f0a8e1524085813b09f213bc2ef8597009a18243068d7d089e0e12306cc45155118261fd8e2917ca0db22e9cdbf0a7a13341f28ed50256165c02683ed0ba618162b98ba08ba70f841ea8c450ae62ab22dec2451665165e2b98a6a8a9b15cc58a453d9b7e158a0bdc4d1173902b61f2859708ee14f44fc89351b060c241d580ad081617540bd453d899a16f41dd83d909f60e3c014854d0a7a11e22a6c54d126516f649c853d13d1165e68a8563099a165c57d897b005e153606e854c8b2f34542cb853d0b3715cc4cd459785b225b22b1cb3f0ae62e7229ecb570c460b9a254c4a91b7e14f42a9c89d168514f66df85358ae214be2b98ba28a5b08b415385d9062d14ae2b68a6a8a5315c4589451985de3b9a254c04f095214642948b57128615c449a45298d4618842948e7b126914a629583ab0a5114ae35186210a4a0b9c294c5711285149659c89328a333d8451644a9809e345424884a916ae13ac4bd44a9809e34543518621095239ec4bd44a98d46188402784a905ce13aa254c96d075612a2275c571133112a63518621167225b2248cf63173511e62b9894488ef27fc2b98a2e88ab15cc51a444180ee379221ec4e7014f09147308d170875013e02780a712c236fc56d436787f610c217dc2fb16110cce08b8a8281c70fec54240cd8f4a3d243cc409985f2089a027c04f1a3e0332027c04f014e038c4ae404f819a20ac04c859506ce0334053803100fa18ac35b8dbf07b213ec6c189650a86102c097830b0baa259c199848080330064027443b80322b1a21cc019110d10de00c8e5c886b00646fe4433803237e2218c01918e50f5600c8be086f7006461e436d80320f52013c019004d0d9e06680a71b7e0dea04cc099014e24c4071cdbf019b029c4af836d019a038c51f838915c63b7c10b8adf1166092c0328e030c4a2f445ea8257051e0d9c1b58bf908610c76232831d18a510c610b8c99002e07ba0e2c2511c9d038e04c89da819b029c0668d0112bd03361f28099014e0db44ed8abf15aa1c745e48f47054e28fc314804d0c7e35d40e283dd01c6032406680be81c73d1c314863f0c5a1994153823304e62634273810d000a003c0d980e3017d071651f809913b62b5455f871d1e8e0f945e4804d1aea054c31586b70c5a1a14153823302a22b7c0e283ff15ca17647988af9062a2b8454182ef18d90a8e00c82a28807007469e41c587ca071461943ad95c202ac1a5ce1f1a5d02661a580370132349a1a5c099014e37044af40998696347c1a58099014e257a1a5c0a5075a02946df834a87a70bbc11243ad9b7e2b2a1c2cb330c650b2e1a882cb04e10b16162822686f725a44ae4375833a372a194c88f0ac90a5e017804707021a7c14e869f082e1a4c2d78ea8834316dc78340a7852e0e14053832903423b7c1ba8d1f005e0f941d58ad504660dec6194375852e20ac1ba89da83430a5c1ba8385014e0ca41d583ad07a60684628862508ea20ac51f41a187a60eb402d809f045608cc20181a109f63d4a201cd1f147d0f4e4158ae2875b016c04f89b50476278c0d084fb13b50a5e1d683850652100c2a783e5075628fc45888ad15be105c20081c58e9a2b920d0c02f008e0eac2a284750c3a018c0f88291052e095c0d08e330c6a19e475485570f8607143f7437586ea36a41e9437586ea0f4a216c11715110dd600c80a707be0e14017832907ca0eac1ca82a3085a0dd4200442d849a15241e88a3e88570eac23a869e882f01d4017804707ca0eac1c086a10d3e1a8c5e886930c422f546ea8ea91c02018c0f38343019e07e432c867b0c9a1b5c28684df078e3854229816887a70eb419480a7070a100c01783e5075609341f0854915be28fc20b83d18032011c1d5869f0d463a241e5862107a20fec2b185c700c607c41e9440395be0ca41f283ab0806105e20084cb15c9100e34f8bd10d262b8c78f8a3e87a7) (ReplayFast.packedGroup 6 0x328c027807900c6093c06f8123027a00dc5a7822b1cce12a42c1417b839a066c0bd8a4c8b07328c09e83c1100507360e6819b0b2d073604183bf02f5066e0418077027a3a440418077027a359c03c839300c605ec0cd41a9898a2d020cdc08300ee06a40c6813d048a20a4620837d0336029c46c8d368353020c03b813d1d22073403b8083009a0f9409e83df048a06a4052808a839b01dc041813d1a1506a609e8ca31ace0914620837d02a6023c31a86210ae6266c4448b1482f7020c03b813d08be2fdc62e80a480a306e45e18c8b01fe0bf4013805104e1020e03c839302f6020c066cd67026a06a2041c079072607341d5817b010634546948994810701e41c9817b010602b604d830d01362152046c2a70199020e03c839302f634a4041864d05aa0732041c64d00f20e4c0e6817b1a5201341d583e501060c0c12a86c3002e088c056822704ae046405582ef17ba2f34684408387c20eac4bd839312da01341f283810fce08b409882a7048a020c3cb87b7026a0ac42c187a681070f844b68035048a023404187ff056216a42a3408d848a0f8404686ab026a2552326c1cd07522d9a0e6c1cd00ee19343728a648c9b193403b8079072617e40bd46e580f20e4c372817a839b01e41c9817b00ee04d465381cc8db70bfc202416997a21a4c0b441cd80ee04d468586db00ee04d437a805b1aca005c6e5825717aa18d43108877039a2c3a37ac6db167e016c0e646db80ee1b6c372c03f026a359236dc3e100ee1f7c0e689948da7396c031469587be17a412a854880ef01dc0d4869480ef01dc366c1430d830f7c1228d65002e1aa675d8ac880ef345403c839302f634a4354899507c21b0403b46cb861a10be7a68017049a344a03bc6a9154e01dc055842f03522c3a217cb3f005a10bc17381b10c3a372c5e8825717aa2992363c26911911aa6363824d07c201e41c986a902f51b1e0d4864c8d87050441f46ab848a236a326cd150c9914ee5e8869317aa125c12c84df0a1a1b4429d464d80f20e4c0bd8d29039905a66ea8bd5092e38d41a181e7019e05a4355864c8cdb2efc336850c8d830934354c09b061a395a353c24515910d2e026834a812f025c6934695872601e403144eb8ae626ca0e6c079072605ec0e6847c86eb04d463b41cd82fe091427581cd0d520dd20e6c1cd0a9a2bea0e6c07507ca0a5c20084cb0166029c27382e703ee18745e88bd504ae09dc6e581b1039913ae4bd84eb00820f842a3854909de13e421a8997097e113c6a687fd0d4202b40988b328ba709a41d98bc50acd141e14b8d4c87a30d9c2f543838db63532195c4bd19550b561d5894882f705ec680806282f7018c1958e5b07a2013c1c185d307ca05ec67885071a3609441d4840b05a9174e49c804d07562d5c353869f16e2285a1e8c04f0706018c72d83e507a22d5c6f589390752141a1e8c6a30c42018c72d804f1cf624ba1c1c0631cb60e0c1e8893e8707018c1958e5b1382013c1d5804d0706187473c438397a23a2479385d28657018c16180630706340404f8a190ae20cac4fc43839a022fc41c180a4815b02b44aa40eb88ca2822031c04f00c603ac34a85b1054620ac50d8a1709a2057479386370caa1b044508a068d830d84643469580c603ac34a882b1ea904fe22f813e8d7b20ac4fc469590562862311c45f06f517fe44e8a02827f04fc60945b1905626f20bac56d138d03ae03180eb02e916b622f836c842736a452640eb809e03ac15185ad0bfe36a43118f270c6618dc3238655042636b436c8a5f12a9084e0ae84c7042600dc2d8899a84273a0c2548213032516c62d880a51c12292c09189888c4736a415189971b5a18145a045ff805e0eac02686a71b520eac151804d07ca36d406e8e79155237bc30e81530796190c64b45ad809a36a4588815d1e4e18d431b86210caa2c5473c896d006e36b47418afb160a15060918e0881d716b407585408b5b013c2a082a30db234545338645146d15066d4847d8b2e29320bac17500c50bd65898dbf12e905d62ff82f508fa01946d6824d07be36a442980a70a9213bc2ee8c93182a05d41fe447d809e15046d482450b5a00dc756847d1c46042c254857101662a5426886ef02aa20422a0cda9133236b46d480371d062db42a082451aca388c0858aab17461bbc0aa84d105490dd62b88afa85eb17fc027806507561a541ba82f5075601343118c8e85eb00bc1ef8d15121a36d406e898d15560bd409e8b9f09a634da1bac3ab00b602941ba86a98c6222721bac04d0a82222430e8bd117aa095c1ba44a9895202cc1b080de81d736b407589488b5b15c42d8417589a620ec1ef8431048a3a9c2d685dd135e00840df8d7b0b260b3c16481751de91a566d48b130c2315b458a45ff8bfe15b468a8a6a8bff36a453445b19b5225ea2a0cd15168510c62f18bd684bf184412f44059baa2f540a98257170109be112822704de09b40738f0e872f0fec1b6843108090c76007834082f7013443841798b5e16c41cb40ad84822622031c0ad02f6018c6d6804f1b7e20d434a8dbf1b5a26f426683e500ca0f0418e8a17089e0574793825f0c6618dc20c8c590d7e12842a0840b02f203643de8dbc8a83113c23d85ff14350c761e08dbf1b5a26f44f482170d52193c3de8c45139e0f5418e824b0a7e150450381510a72)) (q (ReplayFast.packedGroup 6 0x6dc11e8b5b1b7e07844c2423d905603ea0f0c3ab07ca0d3c1eb41b7816a22720dac65b0d2623aa07dc0b50036154a05ac571003614bc2b880b501f6006c6df846b09d503ee00d8529016a006c2b883e505ea20ac1d58b2707ae132c59540cf88b6123205ac01b0ae201dc22a401b816a006c526801b016a165a05dc1f1050239dc03640b5905602d400d80cf14a636fc02083bb0176360c1ec84fb061210541c780170de610d452a40bb877612fc22780bb006633c40ec822b1b321ae205dc3e5017625aa067cdbf003602d407d80cf036a11ac6b0862b0d6e01041dd81b7077607820dac041077608f42658b29119a06d4608828d1b060f642318017082a1bcc304423d8ae60f944bb83ab07ad033e00d80b5019e03ee524846b129d033e1dd84bf089e033c6b080ed8c561adc0ec40cf8ae60f944bb80bb87560f3a05ac01b00ee26f4415801b00ee185403b89b9077601dc0208dbf016a360c1ec84fb061210541c780170de610d44e140b5877602d41dd80771382113c25f81d90d6a18841738478816b01dc4f78dbf089e12fc49981d90756169a00dc0cf016a0efc05d801b01da0a8c5a040ed80360efc1c980ed009e0f7407d80331aee15cc5d083d5155903b600d83bf07ca03ec6b086250352181200dc041009a0e4c24c80ed0036283c027401b877e2bec01988d9078201dc07484d904261a2c03e862517a237540a9884308be04e464e810502d6006a076c3bf072603b40278f270ae61bb431940ed80820f041df804d01d2136444f8573162a35843128bd11baa34bc0a980ed1559006e00d8c1684270f7426c85e9028a34dc2a141a987f601345e8869317ba375412b81530ad2330465240ed88be04e464e810502d61a6417e80ec81c7038c4cb40fb85462c42067c077016a02ec067882b15f625ec01783ab016603ec1158ebb0d1503ee1f28c3301c606a2067c82b019e11ac2cd40cf9056153205dc077016a1af403b882b0c1902d605a853d019d02d605a80bb019e03ec6df8b4107f6236446a804d00ee0f941c983c11c0618945e8869317ba375412b81530ad615a42f985090a22145c073839d083202f426b84a7009e028c0898849152a066e6298f4b021103ee05a80bb019e36fc57d80fb0c4a380a07dc0b3009a00cc1788a9507262f446ea8f2702a6013c0cd862b0d6e03ec0d3c1331e61066e31c80fb966e037a05ac0cf017602d46df804d00ea0f941c080fb1ac200cc11785730c5a18943428bd117ba375412b8153174204bc06d8aad08ca2dbc20283e305de0a9c13d831081f7033c6df854c81b7114c07d80ab01b5061e23486da816b02ec24c80cf009a153c1c98dbf016a0ea40c3819b0c4a35842a6419b809a0f945e88bdd1baa34bc0a9857304ae2c545568d61006608bc59b862d07c61994342827b04f204cc1538311199e07220c3c04f0252127a05dc0cf00ee02ec6df89f8817702ec0674165873a106405ec4b5089216fc0d340bb8ae601dc6df8a1a816b12fc227804d00ea0f941c0840107061a8434f8c590cbe2f443498bdd1baa125c12c825b02ca14ec2d784df0af215fc2e1850d08f611fc36786d70d2e19ec27480bb017a02d430b861903ea09dc00240cf80ee01040678187033626044bd896b09f60f6467880330a8608ac03e85d50c561adc1dd8d83119e102c0db84828337061c0678041009a0f940cd897310ba26546b08033045e0f6427d86250a862f443498bdd1baa095c278821307520e2c1c78d0d002e172c114421387ca30cc0718e35093626b20cdc187019e066c1d483ff0ae625dc6b0862b0d6e266c0f0c3d909f60c241c585d5081604bc24141d987b213ec18487dd071506de1ec84fb06120e2c1c785a3002e1bcc21a84ae8337295c1f284010ae625dc019822f01c612ba0c3c0cf00ee11e449a40cf809a01d42a783e507020eac0cd802b030e042c60c8d9b03c235d431286290b5e078c5e88693053a18845ee8e0100c20d0c13c80cf1535061e0cd802b075601dc050854f07ca0e4c0db81d9167e33c4115818683b30eac026846b161e33c41158d4118a2073613c8d20836f0eac1f281b706a60a8401583ab009a01d41f283810d421a7c35182970c4e2f4414e8621117a09d20dbc3930542013c01583ab009a0f940db81cd080212f46558627058231440b4827d1e51073635086a30c4e1884628827d189106de6a684bf0d3e30cc5e88d1083370eac2a7807707ca0e4c031817f0336279c4ff886710d6105c1a9419b80ee11dc2a7839300c605fc0db8573033506de1d5804d00ea0f941c08877005e07dc14b861f0c3a208c6a68bd10d2605a45ee839b1c02057c220825909be14ec286857d0d361b520cdc07713e9061e62881871866189c195804e8107380c313809080ef396c03c8393010601da0bdc6691b5d020e04180790726050c031407780c601dc659808280ef01dc0bd819b075625ec1c980790106328c03181cd049e06da0e6c077033605ec1c98083075625ec651804f00f2018c12780df02460f7c10981cd027a2a54055834b08662d020e6c19b02f601dc1c9807901060eac4bd8ca3039906de0dc823d006e08440ec86830a020ab40db82b704e2088a0e6ce4300c505ee0bd80768337020c03c83930336328c369419b80ee0eac2cd817b87523a7c041407780ee020c0bd81cd0726) (ReplayFast.packedGroup 6 0x2f443498bd51baa0e6c0b381e709be19b20c0c0ab022e0312031c18101060e4c032806302fe006c0d38195041e08f41398a0502fe06d4127c4fb07b20eec1c780171b0610543798435061106d61d5807707ca220c4428a35036a28b211ec3ab00ee0f94439886f142a105c20084cb1435083e03b8d1f054628620dac417099610020cac01b00ca06520d3c18101060eac00d839300ca018c03b81a709ae26f44e083bb1b063ccc20a89bb05620a9c41c84cb138d069e03280770b6106060c0807501060eac1c9806500c605fc03b83e5034e083c51581b5052e10042658a32836b01dc0da420f8106006c1c9806500c605fc03b820f049e285403b817f049e28b41848cf107560f946c1823d082a1314601840107961a7a127c0750756141a11ec3ab00ee08f46a68a2e847b01d40bf8077052e28ba107cd1f075601dc50a842b1a99069e032801b00ee069c00fc1810106006c1c9806500c601dc1398a05105621d410981ef139e007c54441ef84e6281426c83dd027234dc4c641b58ada28ca0bac07702e9060603281810035069e68f8a16832b347c03b8f54830301dc68f89bc82d309a46924083803601941c9806300ee32bc68f893880cb006c03280831a3e3d3c0bf8a4312da0f040b48b0f0252044c546818116221194587804d00ee0f940188e031aea18940a98bd117aa095c5b7846509d90606026817f0932097a0b4ca4313a62c4458a82a301f715b45894083832a020a079c145091d020e032801b04e623044628a4301e62c3c07d896d0756020a07dc39301f6013a079c06500360e4c0278a4301e608ac46288c1118e09cc5028caf12da13641d5802b0122189c03d810b11dd03ee657801a81e7019446288c1003609cc3b98caf12d9038e072857a80cb065403240c9897e113c0ec406581f60194019801b04e60f941c980e30756060402780c9045608cc07981a70802353426584ab036a2e8c0b481f11dfd05a66cd820f023a05a430e41b5875601cc1f283810f8e189c03d846f078e15542a88bd50de20e6a0d3c07308560a5a079c2330726060402783ab006601cc1f28b6906de2e742b68b9b046e3c447898aa7036207c46cd882301e62a82071c01b01f6019401981b501c608ac11981ef04e628140268381034e262411b8955023a114c05586c683df08ac1398a050d22069e1c98217195e0f04791804f1be218945e88bd504ae34f4112828f003a005c0de823c81c700cc03b83e5072601f4312862717a21a845ea825703de038c0278d771bd60ea41398a05047634f4112801d002e06f4127809f12aa0a4c148823705fa0596172837681c707bc019807d0c4a2f446ea815317aa095c31586b70d26038c1d48caf10a609cc502804d07ca34f40de81bf034e265c26b831b07f617cc5f580e50a1205920d3c04d05e2255459b8989034e266a0f7c03300fa18945e88bd50c4e1a8403b83e5072607bc0278deb0752095c1398a05047634f4112801d002e06f40df851d049e266404f85590f7d093e10b8f23051e08f61a2898e83df32bc34841b5806601dc4ca8caf036a1ef403d41b580660e4c657804f1aee2a9c1e08217120e09cc50280770c4a2f447938bd51baa2e6412b815308ca12441fd85690ad6145c2f980e70d32314c08487d30d75065668f801a81f7006c68f8065003603ec0ca82a114c906562958273140a22444a48a690327085c11d82691a7a0ecc147801d002e0d140f740fb80ca006c1c9804f01f60eac1f28a6514d6132c1eb40fb995e2522032c0fb0036064c119822b00ca0e4c0278033032a06046bb882b047a0f7461681b511ea2a7410b82691932089400e801705fa07ba11ec2331dbe3cec5b641e1887236920cac82b0329070e76f8b6c832b3b7c52c4193806601f43128bd101f60e4c027801b07ba20ac0c981811aee3c9c5ea8dd504ae054c0ca899712aa0f5434841b78ada26620cac82b042e0f040db8edf054600cc03e862b0caa2e84554886909a2117c0938361032a0a9c06c8ed30d323d620dbc3c110560f74019807d0c5619543168665036e134c2188edf038613442b68b6d024e0d841588195054e0364419828b104d070e1f1823b1b4a34f415384e70362073a0dbcba1035315b45cf4193905600cc07d8393009e006c1f2819305aa30cc268882b14d5064e4158193061e29ac2b682a314d1064e1e08217105600cc03e862b0caa18b434284c71dbe29ac52c812706c2064c0ca815302ae036451b869908be146408440fb8036347c0d4801b01f601341398a05070206dc064822b07ba13640e181450fad070e26c8233045600cc03988f51b4a34dc08581391832366c54e862503863c220dbc033036e038e65783e5186601f43128bd11baa1a4c71a849b08ea038c4cc41a98036347c1d5801b035206de1158233195e06d675d89888353006c07d803300fa18941d58273140a0f9465784d910a6266c0da8999042606a44c48997054e04b435684c512aa04e4175880908260ac20daccaf1ea1000e153812d00050326026803300e60e0403e86af1a82189423a81f903e62f44349829d17aa375424b8343019216bc13140fb803603ec1398a0500660f94415889114d615b4534821314b208cc61984c50546299a07dc01b075632bc4158948816b0e040da401b803602d407d80770bfd03ee07d80b50036))))) (q (q (q (ReplayFast.packedGroup 6 0x13241f64085800a023400d817515e62ae45128155006e3a0c0424175800a02340a7c177003600940a7408589e605dc03083790f56206405180850ff6048c199414f914203a603083790f56206412280a281b7277c7048a28804b0574012408d8782006c26c80e91946227c512887b13a2084c22b8163015605d42794077827e13ca002c00500ee036c0ca807280ef001406d80e900e613641df80cb011a006c1e0889f006201dc5c98b0d14c627dc1098b9709e60d7c09682a7010218b4312868517a21ba41888aa505de117c2024077845608c403b40db800a01cc046801b077e2b7453182a3172601340ae8d7d0c6e19540908e09172d032e1518072811b006c0028b3d077e01ca03bcebb09e5001600d8005167a20ac039400580ee01cc00d8005011a264a002c04700ee0014117807307ba006c4158add14c610cc1318b92800b01cc00d80051056264a046c22f00660c242ea85e9135613cc096835f054e02047398316800b01dc039801b03ee08bc1ee882b13ee241410984f3172e0d7c153812d0f2218b43328685000a0c5c2738d1c80ef01cc00d83dd1056032c6958b0c80e7006c04b807316a22e446788dbf061226942ea8a7700ee08fc58f4077845600c400d81f7048613cc09682a7010218b431286650d0a2f440e483151bb22f52039c09700e6006c1c0828b009a04bc70180310c4a18a43158bd10d6e2f5403b8b3d03f60f641848a9707aa17540f18b5280ef0a2c04b8e030c4a2f445ea8257006204bc026807900e6006c1c08279014201dc0c381c1045e036c5528cf10612090c2ea84f3029e02320c3c031009a01cc1c08bc3161a2a44678822b01b501de14580971c061894097862b0d6e01dc0f3801b17a22f5412b818701ee13cc12f830919ea360a12fc01b05b5079e5e88bd504ae1a4c02683ef07f615a428484d703ce0e7203bc279012e0a2c0978e030c4a2f445ea862b0caa01341f7807900360a340db8cf1045608fc03b825e851b0f541ec828d172d09e600d828b012e380c3128bd117aa04bc12b862b0d6e18b43428031009a01cc1c08dbf17862c3411780db154a03dc279827905b72e4c7988b9684f3006c232840504f22e5a03bc24300ed09e61778e6c80ef028c2798151054e1e5c13c8076852f0f542328c530212054424583250a890a2e04b8e030c561adc097801b0516298c51d830908a6065e2ea8196851b264c71e8adc8517025c701862b0d6e04bc00d8a6307b20c241ea85d514f2078e22781979eae1202065c4fd09f62c3204bc01b012e288c68a8b90812f0a5c00d80970196065c68a8b3c832f006c0cb81e3048a33c45c987fd1549078e1f0801b07f60d9c714836d1a2a1184146419787c2396c026801b07aa0a2c0cb8135048a029c12084f909e60ac40988e44832f34540db4107802e3592065c01b10f6028406589d10ffa28941278a128197006c43d887d009a284c1ec84fb06120f540f18a2505860eec6c189ed071e105400a80170de634342ef85c90b9628a427982b10212041c26082a7032e1f3a04bc29705b600dc04b801b019636fc02683ef154a311456e40cb806e0f846df801b105e0f540f584f302622cf456e80cb17250b6e6df82d58036284a15ac5eb19ea16142bd42a184860a842a3846708d2307a150c13718250a7612182f704dd0a5e00d827b1a2a298a146c901183e029a145c01b1a2a2c3213dc01b137d09de41789be84eb00cc6bb4263806223c212fc97115820ad45904211858237c4541411380362b040898a9083f7095c5e780ab189e333c30d41e3927a277c4098a2483a7013400d8d7d0dde2ae20e6c135085d06de4c98add10262e4a0dac141194d032e26183ec8123190c6454077814605443ca81d30f31018627984a919122b3a00dc01b0586032c03081b500ee00ac02383ab00e6006c0e083e507021894314862717a21a4c14e862117aa05e462482790121018600d807700c2032c0da83ab07ca1894349839b008e18a43108c49042207c4284847d09fa0cb42ed41b5819601dc628822b00c233f400d41a7865e261205ac57109d5018605a80cb036a158c03b80b5019604bc1d58077183201840e68d9a8197069c4cd81b7034e006c0658e9512f5032e0d3859a816b299403b826304be09cc097806180ee00ac02383ab00e6006c0e083e51832189431486270d2618843508e01073631240308d4d03c60b6c06581fb0cce07f45ff841b0b02114405a850c84c7069c4a4425f94ca01dc097856300ee0f9412f83ab1832189c3508401099629aa12fc1a70b3625ea12dc7b107fa0dea12cc12f173508f6094812716fd084627e83a2841f0f7475041e7883238320bac117003d01de03b801b1d2a05d20cac0e907ba13f4108854707821e4c1288b830731059e25f8f0480ef059c03b89f902ce01dc306417582ea01dc4e2801b032a34040da8942832b05d403b8194834f340400d4175834e0cbc0ba81b58036082c47085db075613f41f28bc31916095c1918b8317aa14cc31a85090cf20e6a0d3c07702ce006c6808938832b115450141678586006a07bc2431cbd020e1ec8c7880cb0f641ea406384d20ecc21a84b2803f03dc6ea401b803601dc0328063032a27cc4f4801f04e62814127401f80ee018c03289f101060eac00d827307ca06544db8075003e27bc6a683830d3e) (q (ReplayFast.packedGroup 6 0x9146b28549010a3a0c711848703c60de4254817703262082042c0a307c2053c0208067048a152405384f9006e35940858dad009e36fc0028b3b010a06dc07c4085809e175459d8245010a21a4116835d05620a9c1bc8824810b09140ae84c701962d92033c3c11b5a0f841fd82a307aa0d9c714836d08c2023460f82550b1e02141e885bf029a081c29c8067194103e626d8bb902ee0cc40c9881b04fe2082065c22d06ba31f4328864f0d022f4418981991c55028e02080050146032c0ba40a3800a053c02080a301960632051c005009e01046df83c102ce032c051811304863aec0f383fb1c520a7413782ef167635842b981870c4a2ad45e780f883cf090c75d8005167608bc26d87ba832705540ae8ab282270104065804f02260a8c1bc84a9030e04a40a8879c822700cc02080cb022601f431586550952078c0f3857307c6064c5d741e781be2d2c0c9c15d1dc9059e002804110f2064c002816683c713442638bae832b28445c58b8f006606520e9c2b906e507265d58065171106de01b81ea829f180c0a7419984ae0f4a0cac5d91391053e0028dbf029e2e1a0c6cafd0ae62c720a7c0051b7e053c0b44187969215cc5d64097854e04b404b4175949e15cc53a4169967615cc5c7416793f605962b98a20829f02740b44113846608bc06f40e980760ef42078bde81af1a8462c8166817b0a9c31c810d063218a204cc2430131025e10c80c480ef090c70c82a080c704c41af85d918be1a1c296400580c6001400d8a9f00ee298a03fc6d9012d01de026806307c2001412685490a8e16841398a0509de10d454f8dad003601dc76f81b5017901de026806307c2001412685490a8e16841398a0509de10d454f8dad003601dc03f80bd836e2e4203fc063000a329c09a807280ef018c1f08005049a15242a385a104e6281427786d900ed018e0028e9500fe006c0028063049633c4509407f800a018c11b8063017a00141258cf100fd02f605e800500c63b7c1258cf104e6281400d83ef009a03a40898033042218943158bd10d261adc6ea8bd504ae053c0a981a107f63a242b4856b0752142428b85f3073a106406b809f0522148c2a28e610baa12d425e8af91549035e10b80e7051e0dac70e80d705a1053e6ea80250036074c57940e980362bc458f8275156d02f600280631dbe092c678801b1d92298c5c880e9017a18944c9802b05822a92074c00506de092c13483b31e26190c6b885670a46345a031c00500c6347c16a4063800a347c00d806314c5032e10b83c11e46064a031c063019603a40028273140a09a411d81a10766064c17e809f1e420594149411189f60f646c183bb071e005400b86f30b4634342e58d3a81d3006c279812d01d202f43128eb081d3001411d83b305fe03a41e486431ae103a611d898d181e1522031c01b07ba032c03189bf009a10cc51284f301d2277c6be815d0c6e1954514812301fb1324770406380c620ac03fc01b14c5018e00d8f0b000a347c00d84f300c608cc58640638196006c279800504e6281403f862d0c4a1a145e88bd504ae117c1ee823b1b4a10142a484f909de0bbc2ea80630626148c6c940e9800a09cc502845f027205ac1ee82690476369469e87a30a9213e427781bd05fa018c2db852305a20dc414740cb80e6001205ec69317a200141fd8e2904e628141f7804d1d1237545ea83a902a6095c2b4856b0a12145c28885f3073a106426b80e5017901ce134823b0ba60ecc5e28d710cfa01cc68b409787ba263419c823b09f213bc2a480778766018c13480738602363a002c0731cb6032c002801b00ee277c51289fd00e6025c4df804d1afa057431b865509fa0e8c514854109e501de002801b144a001400d887b10fa01cc04b83dd09b226fc03b89d1027234d46954077809a115c05581631a5e18cc323884f01f901ce03b807281b70fec1b6846101b502161f083fb06da38a41b383c1183e02142c784a507a233d42df844681b70fec71483e1087e0914046c367183e151a042c367183e0ad42a14077800a006c03b8085137e225444980db08be26fc09e8a4714a209dc73380371d5a29040f584f3054e0d7409180871c72201a043c3dd056216ac2f18494810b01dc00d8a5107ba01dc0428433003629e4046894d148228ec53e80dd06c6021a046c00500ee1b3413d408580ee001400d827b006e3a0c27983dd0866328c5208a47147605dc53c8157045a03a203bc005003601dc4fe8085011a237c46a80db848a04f41ee808b014a136443f4085803601dc1ee800513fa10cc5a9804d152e34bc3198647010a1a541ee82450d822b240a180a5033902166518a5f159d01de1ee808500ee036c09e8111014a358a088c01b09b204f40c68245014e31044148d37193a16cc2da89290332166206dc82b000a0b5203bc08507ba0f54002801b00ee02345124077810a0134002801b00ee023601b84a280ef21f443d808d13be05746be86370caa036c0918076811b117c1ee84d902721a3469b8493081a104c2a385dd0b26087c379408587ba001400d82a3010a023411585491d761774279822d13da1b044e687a6811b0a8c415801b1726001415180851056053c00d808d0d9a2892046c2d500361b040858143127a2a244e84085800a006c046808504563aec279822d15822c845488b250222) (ReplayFast.packedGroup 6 0x26460f40e387f2145437385651c522fcc6e383b51afe33742e084210b8a14c460f828505be17342e385cf197214fc183407d823a228408e803300ca019c62680a100fa08ac1178b5112fe29440718a9705ee089c00e8dc681c7011417880e280fb00cc1fc85150dce38a45f98257000a01f43128bd10226161c12183b50a2a1efc2a786df1afe046c0f882810a6e0ba43dc411b8f5a046c16f82ed03fa1edc37187c0823b0194279851517e6095c3448067000a313405086390c4a2f44089811d03ee264a08ec6390c5a19cc11982570a9e09b4141835f0aea1b74368811b0f661efc10d82df043a1f4418287da8237143c28581b309ba2f2a089c97f14a201145ee83f301c731a45a940cb992a0202064c3d90a86261c1c54065800a019406580c910562c2a065c06500ce001407180c91276044c4be80050195044e00280671dbe262c11986390c56195400280671dbe262c4a5885713460a8c4d08111009e07bc35689568223057409380fc81c7019400280e3019220ac50840e380ca019c064811101c620ac002816881c7347c76f800501c623fc53087e70c7218945e888bb170a2a8c0f7804e81c700bc089882b14c2038c59d411387ce3b7c08d81131865046e262882b171d0446002806501920442089c22b046633c45b24111854620ac5c540e3808a350a064c06507f214542b286e7086d0196033800500ca03244b7868912d90326032800501922c643448b0e8193019400280c913d61a244f440c980ca00140158111148a0fac0718b1b097e2c2c678822b18a230cc31583a90d6e0322071c0e3161504460328111089e12fc1f383f917e61a2428a825714861594089866e82231a246348b1080cb019c032811d02221a244ca411182be046c08e80650082053c0b0811117e61a2412b8b3f117e19ba088c3f907520e7c088416182c213143448b9c829f04740a7806482bf04740328c6902bd0586717869f17a23554337415f8d122e620a7c68914c904760af811b00ca019c08e816307d60fe40b084bf089e2fcc28a82570aca17b46e383b50086053c66e416187d62fcc12b81651ac218945e8816117b90596634898282c70fe44a385151ac2159431285ed0cee0ed46348cdd12a210641f38df6810b0fac042411182222fca0afc11b006601941fc804102c612641f384bf089e2fcc344851504ae38a42b285ed02ca31340af8a4d0d1e18cc31b86270d7e18e425080df108601dc565415f87ce00cc6b0822f0c4a057c6194165889e12fc1f38df11bce18940afc3a90cee057c66e4163823601945f9868904ae058c735866e82c731a453341618086371a08dc06502361a2450a415f8832127208dc06502be1a2408d415f80ce01941fc892f07d62fcc28a82570aca17b46348dc7076a25040218cdd097e113c0a7ce3308321f6208fc017071904766268064823726f408d8c69142d046e02283eb07f212fc2278bf30a2a095c2b28bdd022717b431b8bd10d7e1a7c24e8d4d08320ea466e41118a2a1b7c1358e211afe2ef42e085c481f3047c37440ed819625f2071c041049d01960208067000a01940b28d610c4a2f445e780e3133e29bc48d83eb1776054c5c48309049e04445d58b7b1561038e002806701960104071811b1ac218ac35b862517a201041f5857317761a3c0a9825703422e3c184824f1b0617540888ab30816045479e40e39ac2189c3508d4d075215cc31586b701922e3a065c57313450196002806502ce2d22032c067000a032c03280ed008203e40a780050082044c0af879b023a114c31586b702c2038c1278a6081c70fec3cd862b0d6e18945e88453023a0ea40198041000a0fac0228d7502aa1a3c0278257034215a42b585f30be2058c5c785170a22132c65880e282c70fec2b585f107b233c418484fb04962b620b0cb8b032e0c220afcaa3049e2aca089c0411342093c4c840f9808203e4089814f9676093c5a541138082044c08dca61049e29c2089c0330082153c1f5804502261e6c08e86250c4e366c6ba8bcf0d4207e40f9815f02c23acc71784cb0aee1b7432c88fd049e2472089cd1f154503e64c88d1f12f903b61f38005006603b44cf8a6f16922ac45c4804502c635d408d8f3316e503b6002803301da0ea407c844f097e044c3cd811d0c4a18ac37486b703b22982089caa319e20c2411585d5108d03e64ab8b35129503b625f83e71a9a30cc350822b0c4e0b046788aa280cb001407680f9167601945a540f9800a07240198d1f14c226440898b8b07d6011403e862d0c4a18a431586270d0a2f4431086b70d421a3c12b8b8f099638bc1d480f9049604bc0a7809f009e318c148414f89ae04dc40240f987f615ac2f885f30ad2144428b88ff00822e3c5b281330bb22ff420580e3009e0d8411d8ee90765038e26b80e281db001401983e701f22d2459d84bf089e03b207cc3e7000a00cc0b3814f01f2013c530899102eb011415541679a3e2e220a7c3e70932001401984bf089e03e40898c33025e211c5c781950c1e1f9c1b7813704962002089c233046e2d9207cc44f097e0f9c01980ed99e630cc03e83a901d9032e4fd8d1f1421019e3018066810b37c46f3862507523a8a033c0670109028e6118e8c810b36fc0028b8680cf36fc0028a61014636b4002818d029e01040518067006e36b41f0804f000a))) (q (ReplayFast.packedGroup 6 0xa46de80d9077101be09489c9010a175476e4067819a15bc0378067167903ee153880e819b01bc046c005172901c65018a2d00c62832037c067000a15b42b98b4280cf02b40338a1300ce00142b68a1880cf32bc1398a0500ce0f740378005120a08ec6d281e10a9213bc27c83fd0bba164c270810680df00140d480051cc6019c08e808d098a033407d856d0066085c04e8b6d046630cc1d4807105c20a9c09687cf00de1e62066c56d07ba26645348b1316da00bc31c86250c522f4431f8189019a13640a9868d193a102c05482a7025a031208ec3dd0bd205141258ad719c5019e6578066823717640c640ed8bfa3a4c1124067826e2e445098993023a2e4c531811b089e019c02284f305e2092c0768aa51c3237d46824137811a001409b856d173e2db45cd899914322c4c2ec8133005e272209bc0051cc602342b68b9f173629a44cc8a19162600bc02282f1155604dc47482590f15046e5c88a13023a2e4c2ec844f00ce0632076cb91025e284a066cb9f14d2266445d8aaa811b03340b1800502c2023401c8c8b047e2f0c1a6820304e231846a382b90b520c8c156408d82c200140b185f50142322c11f8bc3069a080c13882b902ca053c04680b319fa322c2e5823f01da303c58181d681db08fc6458e51064e046c076414f847e322c2ce84fd1b4a053c0eb4165863e21b20b0cecb0416058c12486750bb6322c0a7c5cb064617aa033c02b132501965d984c11769008e0ed8202800b0194033800509fa05940a78c8b047e2f0c011883d03ad057e1ee86a8821f01e4087407f8b2201fa06ac3b501a9035e11e89b080ab015468140af87ba10c2048cef9115101fe2c4895a80e70ed4272400580ca0b0c0328d01000901be0d1819f00dd001604882a301220fec714807300ca396c03380a1000a059c27e818701ae08045c781610be602bc0ef815f037208fc03f89af002a05bc0b941618aca149c04640d780e6019427e80d7015e15845e140d780ca396c03380a1000a059c06b808d171d0246002816700ca396c03380d70142024206bc073015f019411f806509fa393c2a38d1707ba07a42b2852705c6075a039c06504a206ec27e800502ce061c68b81611c5239841d18e5b00ce02840ca841f00e6064c10081df015e05bc0b9814b0fd6035c59d417382e60a5a0b7c4d701ca05bc0d7419580ca00140b38e5b00ce02840ca8091971e0244046419580ca071427e82511a2e0ca42938065032713f412881c503ae0c8c645418d8266341203fcc8b15a601fa0c3c041122d05a60278ae682cf059463483f90a2a0ca20b2c06502c708fc727415782ae299c57081551551055e0128a3f02ae28da0b0ce290a8a17942cf407380e617cc25d415f82be183c30987f082bf1f8430587e2829f0c7c645411d972213045c9411b8fd204544ea4113822613042658b5282272d642628b50820f298c50989931726038455240f99afe109c16840ed8f2e09f43ca40d7965e1e5a046c08d0c26181c3f9408d8fc218043f2407f837208fc0ee407386aa0d442b540679d2a01960398067000a0194122811280fb0cfc19e82dd180d01ce03283e1197231a406b406780ce01f4002807300ca0234076869500fd0236002807d00e60194046816900e601940338a0a811b0a8c65486d9153e013c04680e38c8a2a8a06dc645147102365c58ab303a229c203ec06500e61a54032804100e601f403383e11972179c22e83e1048a0b143d38017014a050c6b2407d87c232e41fc82a3049a15247148c930a362182039c065000a01cc03e8255011a33c4585408d80ca01f412a804107c232e404680d680fb01cc020806500ce001403e8b1912de2c1c52280db1636091404640db808a0fac06d869f17a203e45ee8b85151e095c0278245044604d408340db9a9a0ea45b38b0a80e70104032807304aa036c046c3e107f60db42308e290119036e032807304aa019c00280e301b633c44c840e380ca01cc12a800501b6038c6788b8881c7036c032807304aa00146788169036a013c5c5810114c1036e03283e11972035e1fc851510c101ce03e806500ce0014039899f01b6001403380651342264427d8b6706120e441d485d50816035a039c06500e6036e1f080da80e701f4032800501c601cc08d8d151711046e0328d150235035e06b8d4c8237001403283e1171612fc59d8245045a151c2a484f90baa046c158804f02620a9c72287b70346209a039c00500fa01940398a9f171101ce039806507c209342a485d5000a01f40718a9f023617e4027411b82562e2c0f286b117a22e1453040e39a2a2d9203ec07d00ca0f8465c80e3003a1a9a071c3f90a2a15941d385cd080d03265f684b9026a029203ec06507c232e423483f91c5201042338c1f014e0196032800500fa2c5c3448b0c80fb0324450800500ca01f4033899d019213cc0718b47014207dc5c3830919e2178c1588ba9054e0d7c3d787c905661c62064c065000a01f40648243022503260328067000a01f44ce80e3168e07dc50e8ba5045e31443148621005e29b471283a90c561adc48c891709e604cc5c383d9061213ec278838b0192168c1cb844f174d038e032807d01c5044e6788b8681c7001468f8b8680fb0194033807d10f60fe428a86e71c5231344fe8dc7076a00746bf8cdd01c6170421084f30a62) (q (ReplayFast.packedGroup 6 0xa4c10a81708053281402a8d1f0056006c0b7890d171a01cc5cf8029174505be015817d003605bc4488a6114d601cc000416f803606540008b8f122a2e840b780e1155906566d18f66805729940be8195008a0fac00d8b89005623b46e284d708462a9c08a801d121235d4312815317a212dc3378dc304ae08a20cac001173905f650a801b1422368c0ca41758b963432082c16d0209034e6238dff04ce034a09bc5b9026d05c61a2837681a7034c0be414f8246362202ac00500aa069c02a814f000a006c44e8b4c829f001402a814f1686015444e414f80aa2204002814f02e2083444c889d16bd05c63ea89b91136272a0a7c3d9140a1f340b88a0111ce29540a7802b008a083475284fb002a35740978d751a1a10540a9817482e33a94205830b0bfd01de5e8815d00ee04ca07cc50309ea005c1d080990b25031e0aa80c681d70fdc0754007800e0a7a03bc5551c55015e1d883f71c96108c26b839f00ae01dc0b885d101f1015668f8054832f0f8c014886880ef0fdc26b8e4b196e004c5b54067800a29ca02ac0671ea2015405680670712015403380770a5601141f48c450ada2ab203bc077009e0f843e6819380022b9203bc56d0a56011400d812501ba36f45c78077174106361268e7f187d019e0338999003631344c84133889e2232033c055015a019a08ec1cd194d019e02a801b000a2b8c5348b8d099a0fac0cc83e1049a29a45718dc500261a94085806700ef0f843e640679556114c1c28db280ab01547aa80551432006c6268a1080ab01dc02a819300ce047404f86111e7604cc31c856d0c4a2f4400d8b8f14d6371416c866e826718e42b6862517a208cc535854f0cde095c11d82250bfa156c3e1411d8036184479d81330c7218942b68b8f0ada2f3c5e8811d07ee135c6e28423003a38345358aad0cde114c63d8c4a823b19dc5e8856d07d200ac1da8a6b174219bc25f844f1392095c2ea855b047634f476e849d003a374208dc23b0449019e00d802b00aa064c0c6800514d22e345b683eb008a04cc31c8d750c4a054c5e8866f04ae019c0cb811d173e100c6e24067803600145c6802b1746132c08d8067089a135c65b419980022e8a0cbc00515c506360028b1280ab015403bc0050d2101560c98a05031a0fa402a8df30ada18945e88bcf14d61b84337825701ee2ab202ac611071214ac02a879b0ada245403b8aac80ab01141b7824b07d2006c312862917a21884337808f0ada095c0a9828f03e2072c06c818b044600845c78215040a015448a82d0831b065c0bf809f000a06320cbc01b032e00145c6419780562814002824b121a29a4571804500ee2aac3cd82f10c4a2e7c5e8866f04ae088c00e8dc48327064c0cc801b0ada065c5c741998036065c74a8b8c832f0ed410587931706176a0c9ce950a4a065c0bf8e95013e064c0c6c999031a29a20cbce950a4a065c7a881970712380c3128bd10ada082c1b78efd04ae19bc53541979d2a2664701862514d22f443378257197906560008a1a832705fc2b6809f14d6266c0c6c4cd01ba1e3c1ab8e030c5218843128bd100620114337829500bd06262c3824301ee0bdc1138021037a06fc1388ebf05920adc1a88b6f1a760f342f28f3f0a9505d617f8d3a816304ac2618174803306e4645803905fe006405881ff1a8d01466b3803900a205320bac15d054a157205ec031017905ce153812d017d05be1ee84d902720bac2708ec11a6e104c6af414580362e22046cdbf011a05146e68066811b36fc0468005028a05bc00d856d169905be59e808d9b7e02320b3c5df0a9105962058ea6811b05940a2856f011905962b9814482c70d640fa828282c3006c50f414f87d629fa0a2cdbf016600145cb8571174504ee05581171a4504de2db83a4823b00ac0ba411384623142088c2b904e1035e09187f4817b04b405e4065800220ac06680050052035c089856f00c9035e06b85d5019a00140008029022215bc09b844f023a08ac68a884713f9047667880008223035c2ea8005000200a45d9844f19e208ac0028d15108e289a074c0e909fe020a06bc309000100a60668001000a15cc2b683090baa00a44158b5a8053006c5a68881041a280c0148abc819b347c000408584760dfc6d2400180022e4c0008005035100060428001000a035a042c0cd010a000476f84f3022236b44c98123023904460008085019a3b7c2798a13024e298c08886510c4e3b2c7a38b0c826f2ecc2b78b50820f302c08840cd810a000406684f3000a2e4406b812b020e36b44c9811d94c605745c28d8501f9041e5c8812b14263cc435c86570222298a066c001000a033406bcb3d0ade2e52066c24b00ce136c04284c9000200145ca8b910bde0fc406683e114ba04947a0881502762a92066c005172a0fc42f78b9109b613245098129031617ec40a8335161a00cc509844f14c6057475c8df0810b019c56e80018ae6021400084c500ce00142b68a1915c62d0c6d6899901ba29a40228d890246070a042c067000200142b683e7098a29a450c8b9b15c62d0c0ae8dad133222ac5dd40018ada0004033800515c629a45a188a116da044409386510c4e3d1c7658b12800315b403380050002035c5718a6916da2e6c08886b31e6100060028ae314d22d0c5cd801b02ba092c0948b8d1d1e266410b806f0002) (ReplayFast.packedGroup 6 0x1b1400ccc8b05fa0062003c00700c108260038ed8840f001c6144205800e1e82101c0071e1508060038eda83ff001c42c41fd800e216a0fdc007114d07e600384f283eb001c43d41f3800e289a0f8c007124107be0038af483d7001c49e41e9800e277a0f3c00713a107960038a2883c7001c49441e1800e249a0efc0071245077600388b683b7001c59e41d9800e2d520ebc00716a1075600388de83a3001c51141cd800e28920e4c00715e5071600389a68387001c4c941bb800e240a0dbc007170d06d60038b908367001c5cb41af800e2b720d6c00714c506a60038904834f001c5ca41a3800e2ed20d0c0071351067e0038bb28333001c5db4197800e2d4a0cac007159d064e0038af6831f001c552418d800e2aea0c4c007152105f60038ab882f7001c4ac4175800e2aba0b8c007152d05ae003899c82c3001c50e4157800e2d1a0a7c007123105160038ba8826f001c4d24129800e26aa093c00712c50476003897e8223001c586410f800e2c82082c00715fd037e003897081b7001c56040d1800e2c7a04ec00713d901de0038b2280df001c4654067800e284a028c00713f90126003887c8083001c53d402b800e29f200dc00714a1004e17782570235001e00d802b000e0014068801300ce37340008a808057001c068852a800f004c68080068047322c5e1805103720036190802303a9001e0068007000a034429a8b42801b003404e802b000a001c00d80d100262e345898dcd00662e7c11d806e8057001c00280d117360664002800701a2006c6d18b8c801b004c6d68007000a034401580131b5a001c00280da800f15c42b680b30082037c068856d013a001c019800d1be2189403b8ba0801b03440068f62800f010406f800d013a034458780071621010606880130ada006c6e68b8e801b043c020856d013a006c1f580d111422c540828ba11226243c1f1803302ba049c024800d1ae901260ae8075024e18e46ba86250c5601240258bd10cee19540498ee504c215542ad835b0839043e2b8856d0166037e0098dad0ada043a020c56d0ae202cc05784d30026373406f807908b20f742b6809d003605fc020898d11423cd448f84ef1a6e17742448593083e39340a440df8ada15c404e801b002637345108dad01be2bf2087c0d11435037e00980371d06037c0bf84d3015e0ac415380b306f212a42688832820b034400984c709a22e3c6e68ba0813b027400280d1072903ae1f08d650f9a0532072c1551ae902fe0c78653017d036e6e68160813b004c046809d01b5038e1048039197608d444540db8026326c04640d588be096a068cdbf002502d607480b90bbe0bea03dc4b116dd0156657808c800f01dc0948625000e01ea014c09905f202440de8ebf0675004e014801301a20152009c013000a02d401440719d9e1232027c11116ed004e00980291102036a009c029009e010406d83b1041a13ec7528013002e357409b80d50082036c1618be901c620ac00282730ae201c2071c3b1041a004c09b84fb1aba005c1ec8ea50612151c1158c510c4a2f44337825702ea08a206dc0050a69035604c8d0c809f00140148571009d01c651889f300e228d2068c5710051030e72881888113322c5e1837b069a351202ac01b000a15cc5d8404f8ae62a0201fc10505fa1ec401084d502da3bd409c845902d634f413280e505a20dc40d6402b800228d2014c03f005600a44bd80551302006c46e897c807f00a40d3802b800a00a42a9802b1b5200a402a801b16922204015c82b000a00a402a89ff14a600ac161803f16b2294c00d8b4911c6281458084fb1d4a08346ae8189002e037c31c862517a22de412b8d91045100fe00d80eb169100ae4ff801b1692281454c802b00ae03845ac402b9532043c56881551d1d00a60148d1f0056006c4c8402b9a3e00a4626869080530154014802b011200fc0a283df02f610cc09e8143009e006c0718b8a807f030c068866b009e006c01f82391c46111406d8a70818728146d4801b123600fc1ed82390766234c02781d101862ac2068c01b14dd0226626802b805200ac68a801b1ece2e32015c02900aa22041f0811d005629a40228ca915c6037406a8b9f0d2a131c0a78b6c805732a4044813d11ca091c0ab8a3f049a310406e837d184603440154157827a23940c980dd02ae18dc32a816f02ba131c0c8812311ca1a540cb416f80022e820abc0451c66095c0c64089995203540ab8089146e05bc51f408987d201145dd86330c6a18f43108089048e042c0b88d4f1ce905c61d68a82811305c40448b110c8a2a32044c69501ba011404484c70c8a36240918a9c81132aa4044886882e3011454183ad022e3d4a08ec3e1110229945cd8045023a2b7c0b880dd0f9a2e6434e8d89024609045b44171823a2b7c1f58aa71b6618dc35f817117322d145ce417187d6047456f8aa71b6618dc32a815515be09346e28013187e042c5ce80dd0e9a064208ec09b061a04720b7c64514cd00ae6548a3f049a00ac22f813d1c46004c796816f0bd23d6c1078edd08523bc20b7ca4314b2021c06b402b995228fc51b86451b46299a014c0051a3e01540be80290056006c5cd8a69171a2b8c0b781211d1d05be0a9815d034a2e7a015c02b11423d8a015c52b02fa027c79d8389024e30643128bd10cde095c11d8291044a)))) (q (q (ReplayFast.packedGroup 6 0x4fc0da405f847600cc0188d77031e0134090800300f218b431286650d0a2f445ea8d7d011e095c0b781531a7a046c07b8465004206c417781f9020608cc153815106820c541ee8dda80a700cc02a81110076070c0d4812107ea000c0188053076e37340b7815d0476087402f8633012635f412b800b1a7a046c00b8c3b0c5a189433286e9031e03dc17e81f901ce08cc1538d9d00d9017e0b780310c4e191c701820314be06d4069818e80ab00ec01981c30242000c03c8cfb00aa07e402f81b700a60edc6e68d8102de03640ae8de30c6618dc31386470caa380c52f8191036a063c25e8f5a80bf33ec78c4055806633ec02a8f19036d0156181803b0066070c001807900a60edc0718d80807700cc01d80550c4a2f4402ec1cb1a1e076a02ac03b0006314461d8236807700cc0e5803b0222000c0d780dd07ea01e402d809f006208ec02a8e03040622840da4055808a18943148bd10c421a3c47c805e8077000c03c838680670b0c019800300ba01540268033006200ec23683bf082207fc0fe80df02d608341d781c5025203e40fc8107040500ee02a803b006600c46df804d00860fd409b816b1be2392c31281c517a219dc261844f02ba04cc2af8de280ab00ec1fa8033000600c402a80db01be01bc0908077077e06240688df11aea18940a98bd117ba095c10c40558066000c02a805d9b7e049a02ac03b07ea00cc1ec8031024201dc02a83bf082205ec09f81f9040608cc153862d0252098c3428361038a369c18b4055807601741dd805480bb00ec1fa80770066000c03c807300b901de090803101c901ce121803b07ea00cc72f825717ba18cc3138e031b7e04da02ec2430b0e052c0bd81fb010603a42ef82f900f9015609083f507b2000c018807903f205441018233054e084c31686250d0a2f445e783c317c6023c5ee8153030a095c18882ef02360b4c0b8403b8066001400181ef124a07840d080831d5e0ef401d83bf09ce01dc5ef819f0816031c1e280bd031a068c0fc80b91b7601ec05a4033800a000c01880451a3e0b0c02a812101ba00cc03b81d903ee032a019c0031a3e015406e82c3008a0f64002805d020a20ac0eb80c71ada05c41d480c3006501760018d1f00aa0374161804517c6084431986271c0620ac0684055800a07bc0ca83f5046100ce10981f8800700cc00181f91e66000c0fc8033037a0154022805d00e62f8c31986271c060b0c0e7405d80aa06f40e0800303f200cc1dd8005008a360c08a805d17c608bc68c405d83aa047a001c0330776015402d807906060384078862d0c52199431f80fb014201cc6c182c307b20a9c119840b082a000c04b82b100b903ee68f803281e318e468f807281c306f402a804517c62f4c089407385860412019c1bd07ea0154019812f1c0633a4316862502a61a145e88bcf1a1e1a3c12b81db19f634f411d811b022206c41778c4f031e0b5c0fc8233054e33940864033806606f4002805513ee06a40da81b707ba1364039816f01c2063c09c845f1eb63b040fc85f5036604b40bc85ef0222021c07d4033800a01541c98033093203841fe81b50c46063a019c1bd07ea015401986290c6a1a3c0da816f19f630d40b98110806718fc0198031036a05bc0c783dd09b23d6c0b6868d03f206cc10a840b025a05e406282a7022100ce31f8381037a0154022803100ea02ac30d81b101e20ea40d481b502de0f7426c8c35036607e40bc8111054e00cc31c818101b21894205844308962f4421285c11a1e085c0ed4179837a2df42b781da81e300c402a804500ea0e04055861b053606c40788679037a0fd40bc81b502de0f7461a81f9030618c40af81da8307060c08882bf16fa076a0dec005037a18a431f862d0cca01540d381e11b060b0c68f83bb0816047c03b81d903f207dc04b41cf8a2603420e5c005034d06f60028e03033e06f40fc8639034e32d403b41bd986a015426c8f5b0a26063c070816e823f161c121840f012200a468684ff1ab606fc0f64029848610542ef8099005206f454582ae81f30f641c680f90715015602a81cb0386090c678409184860f641118091023d072e02a81c3058607e4096805503860f6400281a10062037c1538233039608e431c862d0c4a18a43328bd10c7e1bac5f1816b001600241d781cf095a03120e5c0551a3e070a023c1c3022206dc0fb8047039501a6046833700d1091e62281fa841b04dc3d4816a80bb01743e5406b80d63752012c20d0049032e11780cb039504560618114847b10b40b84239811a047211bc595032908d62058db6801b322c5e181b9001a013a0f6c84103d9074e3dc81d30f69082e375820b109508360aa820c846309742ca86c881a7034c73841678496059a101c1f9040620b2115cd87177508a604681c2809f08fc6458bc3037235a41a6804e843f08ec56440978466025a10bc337042d058e116816280cb1264032407f8b1a01fa10ec1bd1ab1086e2778c90812f00c404b42199df2254a10bc23b044635646614025804a0722109c2330c7218b431486650c7e000e00184ad0425085605480ab193a063a109c31d0065057e11d815e82e718e40fc4033806605ca06bc13d03f2083c06b41d39d7e0d1c0e94211805e01140fb8d52841f0f7c15885a50b563152106c15d02f902fe0aa80ab017d082e0aa817480c3) (q (ReplayFast.packedGroup 6 0x2da007c00f000a00240018e5b03a207d40f9804907ba0fd411f80110046007c27e854a804708fc27b8da4803f022411f85e30bba21342c98c1509c23d741fe4011837208fc1ee804903ea17a472880990022079c60a801f00463a9c25e81e9039a25e40f2402389b203ca00fcc15019e30542828070803b162c67c401189ee0e8a007c00901a220ac088400d839a01940f2400b80a215bc0f240098012000c0f2802d003a15bc0008d1f00a1002600480ad001600440048dad0386003400740119a3e0022007c10102dd00260048011032a00340cb8101023a00dc0ae81d5140a007c0fc801d07ea11b41228d65029a003c0498257044a076c17f80e8801f04c431b865501fa02ca004c011003e07e400280090076007406d80b1001a043a004c01d04ba004400f81f9000a08b400480a500160d7412281d2801734540d74009801200340e4806303250026116801d0012190431d866517a22f8c0058022801300d4153835d025600dc116801d04ba0fd4007865d0cc619845e88bcf0caa18bc3388be31096056437083170622058c14180430012012c0ad85d705320bcc062867f08e6196405d83bd0375003e1168029001e008a014c035054e0d74095822d07c20074062802300162f8c3198681062e11c423985bc804710f41a040118052007c0fc80390022008c09d801c8023004468a816e807304d46b38029011a007c0fc8005048a359406480171b96210413882b9055204c472281108053023400f81f9047200440cb823d048a03240ed401f803a007c12e8029048200e4541800d1172072201cc1410482007c12a84b9002205bc00e825d1172063a014c241001a05fc00e801f004a212c3198647001a05fc0128209000a332c0be81fb020208040c78eaf077a047c66b401f8482007c08e817103aa00340cb88b903b6095c1de8090803f003400f8197028204040ca401f84aa12e40ed401d800a069c0028003003d0036016801107c200e40068029007a1f3400e804500b609141fa80a5019206746e5825717ba18d431081af00b6076c06e8046803b00b40088d15035e00b468a83e1003a00f43e68f35014e091423281f908da06dc60782ff044e0084084815300d606ca01ec011005a0074236803c805300440168039001a00742368029007b0534013c24507c230fc756808b002e009a014c011005a00e4006801d03f200a409380db1b5a04c40ca822d007900a6016800d0052013c68a8110809f00b46d68039001a00740fc8053045a013a029c01d03f200b46d6812b002200f6003802d1b5a00f4027cd1503b500f600e81f9054e00b41f087cd048a00cc68a81b680671bac31985490d023c72014c02d1a2a070a00ec02d07ea0914120801d006612640148043009a00f422981551996192c31b884b1b8a055c6d6816a807b01540ba402984820fd40028247188a05ec0c783bd012236b421f8cd7005203a2019c011024e036c5418dcd006a28f40b4401d805a09141fa801100b6011401e80db005e00745f681ae803b00440168241150602ac08c845303ba10fc1f08005014a062c00e8257009e2f740538f3502ce12f43198bfb0c8e33ac0d7815309fe107c25b401d848a372c464801d070200ca027c2411506046422983e104ae2f7479a86330baa3a1201ec02d048200b402283f5188a008e68a818e801b00b4002802304a62fc46b3803d18ca322c0068321050e1a0a013c21f0149008e0168011000a11b46b3814d04a62fc401e8c65191606e4011800d01d6099414380ff16ee009c15d8058807300b468a81ca8047091475680371b5a008a016c003005a36fc033402d8006019c7ab8003000a07cc00881eb03d20fd406e8125009e000c00281f3002207ac0f483f5008a31140f380dd005a019c092846d00a6030431d8bd11a3e00e2029c4650152066a027c1530456133c0f24039800a000c0f980511a1e1bac00ac1eb1b9a0582008c011007200140018015003f34540f940159a2a01a400a8d1f014100561ec83bb09f60e3c00a8003058602746c1841503ea015c0b0806909ae001400f8be703f20ac41538d1f00060274028825d03ee1ebc0e387c4803f000c161809d1b060eec024800508da079c10384530156347c0288211003e03640a9811f035500e60088069000634540f540118022000c1f080668023000c033803903b608a402e802d0c66191c122804f031e02ac0088c4e809f04d46208374807700f4027401185de00446458110802301140e5800300ce01d431883a9048a089c0d8801d002216ec1c081b68073000c033809b0d9604d47088374806737140b44031899225e200cc40d1eb9000e00180310066014c02f8019045e00e40d78121010218945e886eb0ade051201cc003006606bc0298019045e017c01d8033000600c409080810c4a2f440e18dcd00e5006600c8033022100660018033035e35e40dc805300be00ec5f186eb008601b4030818702d6053c01c8019004d0186036805f00a600ec019800300c201bc03b406183ba22d4030812680ef15740f881df00c20712039c1af0aba05ba036c05f00a6212c375803b0066000c012806d00df37340e1406d841605a202fc0050066069a029c033000a069c0298003006606ba02ac17b1b9a05f2029c3f5140a00cc01881db00aa044402981b71aee063c02f8e030406) (ReplayFast.packedGroup 4 0x1400181f307ea00240e88031039a3734753823503d500060078009000234540da400187c200140008007048a10fc6b2808b18823ab400b80a50446210413882cd09b20044696868d01aa086c60a401189b209146b28017087e0f842f0801d135e38b2003c1c1028e007c122801103f204f40a1810b00020f8400282a7000e06340b8822d06ba008c019802506d205d2003c14703f20a9c01a81c1003e0914008813d028600040aa8023004e0de4003881c804f001416581771b960da40d8836502ad008e116835d102e0d24412401f984e3d242c74011828e07e409e8143021600041f0800503de065454182a704ba08b40558d5103920da40b48245000e00ca000c01f002232a41268273140a064c0ee84b90002134c6358d371a2d00466548dad00223b7c00281a1005e03740cc8023038207e4153812306c202fc0c6820f01ae0b1c4034023800a042c0a3813d03f206341538361017d0046002801f1142004200fc147027a0f84002821f004206fc79a8273140a32a46d685e30bba121424384890876007c2c982cf057a03bc718401f80fe102421083fc802307e409182a7049a09cc5028ca907c20704352808b1882005c013820f044234b469e821d014e17dc14382891e6a168440788070aae0d8440581e30a3e1484271859309c2))) (q (q (ReplayFast.packedGroup 3 0x18d43248095002603d2008c003008a013400a400d80060032003c00303ca033400181e5000e079c0aa817f0012074422c801103f20d8410281f90012000c0e881c10292021c1538807114a1fe2008c00900063b7c0e840078012000c0e8845f000e012400281f506f60ff400c83dd0109001e0bf8009000607441ee8005000e07e40088017039a05742d6823b01da07941b08003039a00140f981e50bde07e40e082a7003a309c7a48ecc803b20dc051881e802f0f743e64011800600240e881e71b46000c0f28003039a00140f983f50061001e004800303a20f742f481e50022001c0f340118006002409f81d0800f) (ReplayFast.packedGroup 2 0x7d401f8003001a054c00481d1034a05841c0800703d230d40fc82a7002202bc01a83dd009207d403a81e70156057c01081b1037e185c03f85930c7617740b28180801b000c00481d1000e07a40fa800d186a07e401a80111b4605841c0803f03ce004c0d8815e8027001400181f307ea01d405581170c36)) (q (ReplayFast.packedGroup 1 0x24003856f000a00040204009800200aa003c0010035000e0d68001801e0004001800503e6002c00181e5000e01940e640078012000c0e8800703d2) (ReplayFast.packedGroup 0 0x31a3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23319 : (runProg 6 (evenMask 217) (s23319,get4 s23319 0) p23319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h38 h56 h71 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s23319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5091,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1019 116),Z6977,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R (R Z2033 u8 8) u38 38),(R u56 Z3269 56)⟩,⟨⟨(R Z272 u38 38),Z6082,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u56 Z1219 56),(R (R Z7172 u71 71) u128 128),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R Z2354 u38 38),Z3599⟩,⟨⟨(R Z665 u69 69),(R (R Z6538 u34 34) u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1496,Z7506,Z1496,Z1496⟩,(R u116 Z2582 116),(R Z4012 u8 8)⟩,⟨⟨Z778,Z6823,Z778,Z778⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7722 u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2926 57),Z4664⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5261,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z7008 u128 128),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u108 Z2198 108),Z3353⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z6254 u34 34),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7352 u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2406,Z3690⟩,⟨⟨(R u10 Z682 10),(R Z6610 u104 104),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1532,(R Z7541 u104 104),Z1532,Z1532⟩,(R u116 Z2676 116),Z4184⟩,⟨⟨Z817,Z6851,Z817,Z817⟩,⟨Z1813,(R (R Z7762 u34 34) u128 128),Z1813,Z1813⟩,(R u121 Z2977 121),(R Z4759 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5737,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1129 85),(R (R Z7074 u71 71) u104 104),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u108 Z2268 108),Z3418⟩,⟨⟨(R u10 Z481 10),(R Z6361 u34 34),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1384 91),(R Z7403 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2438,Z3756⟩,⟨⟨Z711,Z6726,Z711,Z711⟩,⟨(R u27 Z1554 27),(R Z7647 u34 34),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u118 Z2799 118),Z4380⟩,⟨⟨Z883,(R Z6895 u71 71),Z883,Z883⟩,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z3098 108) 116),(R Z4810 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6038,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1168,(R (R Z7128 u34 34) u71 71),Z1168,Z1168⟩,(R u101 Z2313 101),Z3491⟩,⟨⟨(R u10 Z579 10),Z6470,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1423 91),(R Z7448 u34 34),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2503 57),Z3854⟩,⟨⟨Z738,Z6784,Z738,Z738⟩,⟨Z1622,(R Z7681 u128 128),Z1622,Z1622⟩,Z2850,Z4528⟩,⟨⟨(R u27 Z941 27),Z6940,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u118 (R u101 Z1941 101) 118),Z3194,(R Z4856 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5120,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1027,(R Z6984 u104 104),Z1027,Z1027⟩,Z2112,Z3274⟩,⟨⟨(R Z296 u69 69),(R Z6114 u71 71),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1235,Z7301,Z1235,Z1235⟩,Z2374,Z3613⟩,⟨⟨(R Z670 u69 69),(R Z6550 u34 34),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1505,(R Z7514 u104 104),Z1505,Z1505⟩,Z2594,(R Z4040 u8 8)⟩,⟨⟨Z787,(R Z6829 u34 34),Z787,Z787⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7735 u34 34),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2937 121),Z4700⟩⟩,⟨⟨⟨Z35,Z5441,Z35,Z35⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R Z7015 u104 104) u128 128),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u108 Z2250 108),Z3375⟩,⟨⟨Z406,Z6296,Z406,Z406⟩,⟨(R Z1354 u74 74),(R Z7357 u34 34),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2414,Z3716⟩,⟨⟨Z686,(R (R Z6628 u104 104) u128 128),Z686,Z686⟩,⟨Z1537,(R Z7560 u128 128),Z1537,Z1537⟩,(R u116 Z2687 116),Z4272⟩,⟨⟨Z823,(R Z6861 u104 104),Z823,Z823⟩,⟨Z1818,(R (R Z7775 u104 104) u128 128),Z1818,Z1818⟩,(R u121 Z2981 121),(R Z4772 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5958 u71 71),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u118 Z1134 118),(R Z7089 u71 71),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u108 Z2274 108),Z3445⟩,⟨⟨(R u27 Z518 27),Z6366,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),Z7423,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2445,Z3776⟩,⟨⟨(R Z718 u74 74),(R (R Z6738 u34 34) u71 71),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1585 91),Z7654,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R u118 (R Z2803 u117 117) 118) u120 120),Z4428⟩,⟨⟨Z904,Z6917,Z904,Z904⟩,(R u101 Z1889 101),(R u121 Z3137 121),(R Z4827 u8 8)⟩⟩,⟨⟨⟨Z189,Z6054,Z189,Z189⟩,⟨(R u85 Z1178 85),(R (R Z7135 u34 34) u71 71),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u101 Z2322 101),Z3512⟩,⟨⟨(R u108 Z609 108),Z6486,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1427 91),Z7455,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R (R Z2562 u34 34) u52 52) u54 54),Z3861⟩,⟨⟨Z747,Z6791,Z747,Z747⟩,⟨Z1640,(R Z7691 u34 34),Z1640,Z1640⟩,(R (R Z2855 u117 117) u120 120),Z4548⟩,⟨⟨(R u91 Z967 91),(R Z6949 u34 34),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1961 37),(R u118 Z3204 118),(R Z4869 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5138,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1031 116),(R Z6992 u34 34),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u108 Z2154 108),(R u56 Z3281 56)⟩,⟨⟨(R Z323 u8 8),(R (R Z6132 u34 34) u71 71),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1250 u120 120),(R Z7312 u104 104),(R Z1250 u120 120),(R Z1250 u120 120)⟩,Z2378,Z3620⟩,⟨⟨Z674,(R (R Z6566 u34 34) u128 128),Z674,Z674⟩,⟨Z1521,(R Z7526 u34 34),Z1521,Z1521⟩,(R u116 Z2621 116),Z4068⟩,⟨⟨(R Z799 u8 8),(R Z6839 u34 34),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1763,(R (R Z7742 u34 34) u104 104),Z1763,Z1763⟩,(R u121 Z2944 121),(R Z4738 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5462,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1109,Z7029,Z1109,Z1109⟩,(R u108 Z2255 108),Z3382⟩,⟨⟨(R u65 Z450 65),(R Z6311 u34 34),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1358 u74 74),Z7364,(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2428,Z3742⟩,⟨⟨(R u10 Z690 10),Z6716,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1542,(R Z7635 u104 104),Z1542,Z1542⟩,(R (R u116 Z2694 116) u120 120),Z4308⟩,⟨⟨Z830,(R Z6877 u128 128),Z830,Z830⟩,⟨(R u116 Z1847 116),(R Z7796 u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5990 u34 34),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1139 118),(R (R Z7110 u71 71) u104 104),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u37 Z2281 37),Z3470⟩,⟨⟨(R u91 Z544 91),Z6450,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1393 91),Z7428,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2455,Z3787⟩,⟨⟨(R Z723 u74 74),(R Z6743 u71 71),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1596 91),(R Z7661 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 Z2807 56),Z4468⟩,⟨⟨Z909,(R Z6924 u104 104),Z909,Z909⟩,(R u101 Z1895 101),(R u121 Z3150 121),(R Z4833 u8 8)⟩⟩,⟨⟨⟨Z193,(R Z6062 u34 34),Z193,Z193⟩,⟨(R Z1199 u71 71),(R Z7140 u71 71),(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2335,Z3547⟩,⟨⟨Z618,(R Z6492 u128 128),Z618,Z618⟩,⟨Z1470,(R Z7462 u104 104),Z1470,Z1470⟩,(R u116 Z2570 116),Z3879⟩,⟨⟨Z760,(R Z6798 u104 104),Z760,Z760⟩,⟨Z1649,(R Z7697 u104 104),Z1649,Z1649⟩,(R u56 Z2869 56),Z4584⟩,⟨⟨Z989,Z6954,Z989,Z989⟩,(R u37 Z1972 37),Z3251,(R Z4901 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1035 116),(R Z6999 u34 34),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2170,Z3319⟩,⟨⟨Z391,(R Z6150 u71 71),Z391,Z391⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7337,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2382,Z3658⟩,⟨⟨(R u10 Z678 10),(R Z6572 u104 104),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1527,Z7533,Z1527,Z1527⟩,(R u116 Z2630 116),Z4140⟩,⟨⟨Z811,(R Z6846 u34 34),Z811,Z811⟩,⟨Z1787,(R Z7754 u34 34),Z1787,Z1787⟩,(R u57 Z2953 57),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1124 85),(R Z7059 u71 71),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u108 Z2263 108),Z3390⟩,⟨⟨(R u10 Z475 10),(R Z6346 u128 128),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1380 91),(R Z7372 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2433,Z3749⟩,⟨⟨Z701,(R Z6721 u34 34),Z701,Z701⟩,⟨Z1547,(R Z7642 u128 128),Z1547,Z1547⟩,(R (R u116 Z2699 116) u120 120),Z4344⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6889 u71 71),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u116 Z1854 116),(R Z7836 u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z5998 u104 104),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1154,(R (R Z7118 u34 34) u71 71),Z1154,Z1154⟩,(R u101 Z2304 101),Z3479⟩,⟨⟨Z565,(R Z6456 u34 34),Z565,Z565⟩,⟨(R u27 Z1401 27),(R Z7443 u128 128),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u108 Z2474 108),Z3805⟩,⟨⟨Z729,(R Z6771 u104 104),Z729,Z729⟩,⟨Z1617,Z7673,Z1617,Z1617⟩,(R u56 Z2813 56),Z4496⟩,⟨⟨Z932,Z6934,Z932,Z932⟩,(R u118 (R u101 Z1937 101) 118),Z3174,(R Z4842 u8 8)⟩⟩,⟨⟨⟨Z247,Z6068,Z247,Z247⟩,⟨(R u56 Z1208 56),(R (R Z7147 u71 71) u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2348,Z3577⟩,⟨⟨Z642,(R Z6532 u128 128),Z642,Z642⟩,⟨(R u85 Z1482 85),Z7477,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u118 (R u116 Z2578 116) 118),(R Z3988 u8 8)⟩,⟨⟨Z773,Z6818,Z773,Z773⟩,⟨(R Z1656 u128 128),(R Z7707 u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u57 Z2915 57),Z4604⟩,⟨⟨Z1003,(R Z6972 u34 34),Z1003,Z1003⟩,(R u101 Z1996 101),(R Z3260 u128 128),Z5060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5092,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1021,Z6980,Z1021,Z1021⟩,(R u57 Z2067 57),Z3271⟩,⟨⟨Z284,Z6093,Z284,Z284⟩,⟨(R Z1222 u8 8),Z7295,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R Z2355 u38 38),Z3602⟩,⟨⟨(R Z666 u69 69),(R (R Z6539 u34 34) u104 104),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1500,(R Z7511 u128 128),Z1500,Z1500⟩,(R u118 Z2584 118),(R Z4016 u8 8)⟩,⟨⟨Z781,Z6824,Z781,Z781⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7726 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2931 121),Z4668⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5431,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z7010 u104 104),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R u108 Z2201 108),Z3359⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z6256 u34 34),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7353 u34 34),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2407,Z3691⟩,⟨⟨(R u10 Z683 10),(R Z6612 u104 104),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1533,(R Z7544 u104 104),Z1533,Z1533⟩,(R u116 Z2677 116),Z4212⟩,⟨⟨Z818,(R Z6855 u128 128),Z818,Z818⟩,⟨Z1814,(R (R Z7768 u34 34) u128 128),Z1814,Z1814⟩,(R u121 Z2978 121),(R Z4761 u8 8)⟩⟩,⟨⟨⟨Z88,Z5751,Z88,Z88⟩,⟨(R u118 (R u85 Z1130 85) 118),(R (R Z7085 u34 34) u71 71),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R u108 Z2271 108),Z3436⟩,⟨⟨(R u10 Z482 10),(R Z6362 u34 34),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1385 91),Z7405,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2439,Z3757⟩,⟨⟨Z712,Z6729,Z712,Z712⟩,⟨(R u27 Z1570 27),(R Z7650 u34 34),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R u118 (R Z2800 u117 117) 118) u120 120),Z4388⟩,⟨⟨Z884,(R Z6896 u71 71),Z884,Z884⟩,(R u37 Z1879 37),(R u57 Z3110 57),(R Z4812 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6040,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1170 u21 21),(R (R (R Z7129 u34 34) u71 71) u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u101 Z2316 101),Z3493⟩,⟨⟨(R Z590 u44 44),Z6472,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1424 91),(R Z7451 u34 34),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2516 121),Z3858⟩,⟨⟨Z739,(R Z6785 u104 104),Z739,Z739⟩,⟨Z1626,(R Z7687 u128 128),Z1626,Z1626⟩,Z2852,Z4532⟩,⟨⟨(R u27 Z945 27),Z6944,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1958,(R u118 Z3201 118),(R Z4857 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5122,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 Z1028 116),Z6986,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2117,(R u56 Z3275 56)⟩,⟨⟨(R Z297 u69 69),(R Z6122 u71 71),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1238,(R Z7306 u128 128),Z1238,Z1238⟩,Z2375,Z3614⟩,⟨⟨Z671,(R Z6562 u34 34),Z671,Z671⟩,⟨Z1506,(R Z7522 u34 34),Z1506,Z1506⟩,(R Z2615 u52 52),(R Z4044 u8 8)⟩,⟨⟨Z790,Z6830,Z790,Z790⟩,⟨Z1759,(R Z7736 u34 34),Z1759,Z1759⟩,(R u121 Z2939 121),Z4724⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5443,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z7022,Z1095,Z1095⟩,(R u108 Z2251 108),Z3376⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z6302,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1355,(R Z7360 u34 34),Z1355,Z1355⟩,Z2418,Z3719⟩,⟨⟨Z687,(R Z6710 u128 128),Z687,Z687⟩,⟨Z1539,(R Z7566 u128 128),Z1539,Z1539⟩,(R u116 Z2688 116),Z4280⟩,⟨⟨Z825,(R (R Z6862 u104 104) u128 128),Z825,Z825⟩,⟨Z1825,Z7782,Z1825,Z1825⟩,(R u121 Z2982 121),(R Z4773 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5974,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u118 Z1136 118),(R Z7107 u71 71),(R u118 Z1136 118),(R u118 Z1136 118)⟩,(R u108 Z2275 108),Z3446⟩,⟨⟨(R u27 Z522 27),(R Z6372 u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),(R Z7424 u34 34),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2449,Z3782⟩,⟨⟨(R Z719 u74 74),(R Z6739 u71 71),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1586 91),Z7655,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u118 (R Z2804 u117 117) 118),Z4432⟩,⟨⟨Z905,Z6920,Z905,Z905⟩,(R u101 Z1890 101),(R u121 Z3138 121),(R Z4828 u8 8)⟩⟩,⟨⟨⟨Z190,Z6055,Z190,Z190⟩,⟨Z1183,(R (R (R Z7136 u34 34) u71 71) u128 128),Z1183,Z1183⟩,Z2325,Z3539⟩,⟨⟨(R u108 Z610 108),(R Z6489 u128 128),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1428 91),Z7456,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R (R Z2564 u34 34) u52 52) u54 54),Z3866⟩,⟨⟨Z751,Z6794,Z751,Z751⟩,⟨Z1643,(R Z7692 u34 34),Z1643,Z1643⟩,(R (R Z2856 u117 117) u120 120),Z4552⟩,⟨⟨(R u91 Z971 91),Z6950,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u37 Z1962 37),(R Z3207 u128 128),(R Z4874 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5141,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z6993 u34 34) u104 104),Z1032,Z1032⟩,(R u108 Z2155 108),(R u56 Z3282 56)⟩,⟨⟨(R Z324 u8 8),(R (R Z6138 u71 71) u104 104),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1251 u120 120),Z7332,(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2379,Z3642⟩,⟨⟨Z675,(R (R Z6567 u34 34) u128 128),Z675,Z675⟩,⟨Z1524,(R Z7529 u34 34),Z1524,Z1524⟩,(R u116 Z2623 116),Z4080⟩,⟨⟨(R Z801 u8 8),(R (R Z6840 u34 34) u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1765,(R (R Z7743 u34 34) u104 104),Z1765,Z1765⟩,(R u121 Z2945 121),(R Z4741 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5601,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R Z7030 u128 128),Z1112,Z1112⟩,(R u108 Z2260 108),Z3384⟩,⟨⟨(R u10 Z460 10),(R Z6312 u34 34),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u27 Z1377 27),Z7365,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2429,Z3743⟩,⟨⟨Z691,Z6717,Z691,Z691⟩,⟨Z1544,Z7637,Z1544,Z1544⟩,(R (R u116 Z2695 116) u120 120),Z4312⟩,⟨⟨(R u1 Z833 1),(R Z6883 u128 128),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1848,(R Z7806 u104 104),Z1848,Z1848⟩,(R u121 (R u91 Z3029 91) 121),(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5992 u34 34),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 Z1140 118),(R Z7112 u71 71),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u37 Z2285 37),Z3471⟩,⟨⟨(R u91 Z550 91),Z6451,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,(R Z7433 u128 128),Z1394,Z1394⟩,(R u108 Z2462 108),Z3789⟩,⟨⟨Z724,Z6768,Z724,Z724⟩,⟨(R u91 Z1597 91),(R Z7662 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 Z2808 56),Z4476⟩,⟨⟨Z920,Z6926,Z920,Z920⟩,(R u101 Z1898 101),(R Z3155 u117 117),(R Z4835 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6063 u34 34),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,(R Z7143 u71 71),Z1201,Z1201⟩,Z2341,Z3550⟩,⟨⟨Z619,(R Z6494 u34 34),Z619,Z619⟩,⟨(R Z1473 u21 21),(R Z7463 u104 104),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u116 Z2571 116),Z3881⟩,⟨⟨Z763,Z6800,Z763,Z763⟩,⟨Z1653,Z7699,Z1653,Z1653⟩,(R u56 Z2879 56),Z4588⟩,⟨⟨Z992,Z6957,Z992,Z992⟩,(R u37 Z1973 37),Z3257,(R Z4902 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5215,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,(R (R Z7000 u34 34) u128 128),Z1036,Z1036⟩,(R Z2193 u44 44),Z3321⟩,⟨⟨Z393,Z6246,Z393,Z393⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7342 u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2389,Z3661⟩,⟨⟨Z679,Z6580,Z679,Z679⟩,⟨Z1528,Z7534,Z1528,Z1528⟩,Z2632,Z4152⟩,⟨⟨Z812,(R (R Z6847 u34 34) u128 128),Z812,Z812⟩,⟨Z1788,(R Z7757 u34 34),Z1788,Z1788⟩,(R u57 Z2955 57),(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R (R Z7060 u71 71) u104 104),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R u108 Z2265 108),Z3412⟩,⟨⟨(R u10 Z477 10),Z6354,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨(R u91 Z1381 91),(R Z7375 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2434,Z3750⟩,⟨⟨Z705,Z6722,Z705,Z705⟩,⟨Z1548,(R Z7643 u34 34),Z1548,Z1548⟩,(R (R Z2722 u21 21) u54 54),Z4360⟩,⟨⟨(R u65 Z866 65),(R Z6890 u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u116 (R u108 Z1858 108) 116),(R Z3074 u52 52),(R Z4803 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z6000 u104 104),Z141,Z141⟩,⟨Z1156,(R (R Z7120 u71 71) u104 104),Z1156,Z1156⟩,(R u101 Z2307 101),Z3483⟩,⟨⟨(R u10 Z567 10),Z6458,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u27 Z1402 27),(R Z7444 u34 34),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R Z2485 u104 104) u128 128),Z3823⟩,⟨⟨Z732,Z6773,Z732,Z732⟩,⟨Z1618,Z7676,Z1618,Z1618⟩,(R u56 Z2815 56),Z4516⟩,⟨⟨Z933,(R Z6936 u34 34),Z933,Z933⟩,(R u101 Z1938 101),Z3181,(R Z4844 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z6070 u104 104),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u56 Z1210 56),(R (R Z7150 u71 71) u104 104),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R Z2350 u38 38),Z3579⟩,⟨⟨Z643,(R Z6534 u34 34),Z643,Z643⟩,⟨Z1483,(R Z7502 u34 34),Z1483,Z1483⟩,(R u118 (R u116 Z2579 116) 118),(R Z3992 u8 8)⟩,⟨⟨(R Z774 u71 71),(R Z6819 u34 34),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1657 u128 128),(R Z7710 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u57 Z2916 57),Z4612⟩,⟨⟨(R Z1011 u52 52),Z6973,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1998 101),(R Z3262 u128 128),Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5095,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 Z1022 116),(R Z6981 u128 128),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u121 Z2096 121),(R u56 Z3272 56)⟩,⟨⟨Z287,Z6095,Z287,Z287⟩,⟨Z1232,(R Z7297 u34 34),Z1232,Z1232⟩,Z2365,Z3603⟩,⟨⟨(R Z668 u69 69),(R (R Z6540 u34 34) u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1501,(R Z7512 u34 34),Z1501,Z1501⟩,(R u118 Z2585 118),(R Z4020 u8 8)⟩,⟨⟨Z783,Z6827,Z783,Z783⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z7732 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2932 121),Z4684⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5432,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z7011 u104 104),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u108 Z2203 108),Z3372⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z6262 u104 104),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7354 u34 34) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2409,Z3692⟩,⟨⟨(R u10 Z684 10),(R Z6622 u104 104),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1534,(R (R Z7545 u104 104) u128 128),Z1534,Z1534⟩,(R u116 Z2681 116),Z4244⟩,⟨⟨Z819,(R Z6857 u104 104),Z819,Z819⟩,⟨Z1815,(R Z7770 u104 104),Z1815,Z1815⟩,(R u121 Z2979 121),(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5851,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z7086 u71 71),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R u108 Z2272 108),Z3441⟩,⟨⟨(R u10 Z484 10),(R Z6363 u34 34),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1387 91),Z7406,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2443,Z3763⟩,⟨⟨Z713,(R Z6730 u128 128),Z713,Z713⟩,⟨(R u91 Z1580 91),(R (R Z7651 u34 34) u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R u118 (R Z2801 u117 117) 118) u120 120),Z4412⟩,⟨⟨Z896,(R Z6899 u71 71),Z896,Z896⟩,(R u37 Z1881 37),(R u57 Z3112 57),(R Z4813 u8 8)⟩⟩,⟨⟨⟨Z174,Z6046,Z174,Z174⟩,⟨(R u85 Z1175 85),(R (R Z7131 u34 34) u71 71),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u101 Z2317 101),Z3495⟩,⟨⟨(R u108 Z598 108),Z6474,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1425 91),(R (R Z7452 u34 34) u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2537 u117 117),Z3859⟩,⟨⟨Z742,Z6787,Z742,Z742⟩,⟨Z1628,(R Z7688 u34 34),Z1628,Z1628⟩,(R (R Z2853 u117 117) u120 120),Z4536⟩,⟨⟨(R u27 Z951 27),(R Z6945 u128 128),(R u27 Z951 27),(R u27 Z951 27)⟩,(R u37 Z1959 37),(R u118 Z3202 118),(R Z4858 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5125,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1029,Z6990,Z1029,Z1029⟩,(R u108 Z2144 108),(R u56 Z3278 56)⟩,⟨⟨(R Z298 u69 69),(R Z6126 u71 71),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1241,(R Z7310 u34 34),Z1241,Z1241⟩,Z2376,Z3616⟩,⟨⟨(R u10 Z672 10),(R Z6564 u34 34),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1507,(R (R Z7523 u34 34) u104 104),Z1507,Z1507⟩,(R Z2616 u52 52),Z4052⟩,⟨⟨Z796,(R Z6831 u104 104),Z796,Z796⟩,⟨Z1760,(R Z7739 u34 34),Z1760,Z1760⟩,(R u121 Z2940 121),Z4728⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5452,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1106,Z7025,Z1106,Z1106⟩,(R u108 Z2252 108),Z3378⟩,⟨⟨(R u65 Z443 65),(R Z6309 u34 34),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1356 u74 74),(R (R Z7361 u34 34) u128 128),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2420,Z3722⟩,⟨⟨(R u10 Z688 10),(R Z6712 u128 128),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1540,(R Z7633 u34 34),Z1540,Z1540⟩,(R u116 Z2689 116),Z4288⟩,⟨⟨Z826,Z6869,Z826,Z826⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z7786 u128 128),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4784 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5982,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u118 Z1137 118),(R (R Z7108 u34 34) u71 71),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2276,Z3463⟩,⟨⟨(R u27 Z524 27),(R Z6400 u128 128),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1391 91),Z7425,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2450,Z3784⟩,⟨⟨(R Z720 u74 74),(R (R Z6740 u71 71) u104 104),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1590 91),Z7658,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R u118 Z2805 118) u120 120),Z4444⟩,⟨⟨Z906,Z6921,Z906,Z906⟩,(R u101 Z1891 101),(R u121 Z3143 121),(R Z4829 u8 8)⟩⟩,⟨⟨⟨Z191,Z6058,Z191,Z191⟩,⟨(R u85 Z1187 85),(R (R Z7137 u71 71) u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2329,Z3543⟩,⟨⟨(R u108 Z611 108),(R Z6490 u128 128),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1429 91),Z7459,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R (R Z2567 u34 34) u52 52) u54 54),Z3868⟩,⟨⟨Z754,(R Z6796 u34 34),Z754,Z754⟩,⟨Z1644,(R Z7695 u34 34),Z1644,Z1644⟩,(R u56 Z2867 56),Z4556⟩,⟨⟨(R u91 Z980 91),(R Z6951 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z1969 37),Z3211,(R Z4887 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5177,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1033 116),(R Z6995 u34 34),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u108 Z2157 108),(R u56 Z3284 56)⟩,⟨⟨Z326,(R (R Z6140 u71 71) u104 104),Z326,Z326⟩,⟨(R Z1252 u120 120),(R Z7333 u34 34),(R Z1252 u120 120),(R Z1252 u120 120)⟩,Z2380,Z3644⟩,⟨⟨(R u10 Z676 10),(R (R Z6568 u34 34) u128 128),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1525,(R (R Z7530 u34 34) u128 128),Z1525,Z1525⟩,(R u116 Z2626 116),Z4112⟩,⟨⟨(R Z803 u8 8),(R Z6842 u34 34),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1773,(R (R Z7746 u34 34) u104 104),Z1773,Z1773⟩,(R u57 Z2949 57),(R Z4752 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5606,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 Z1122 85),(R Z7036 u128 128),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u108 Z2261 108),Z3385⟩,⟨⟨(R u10 Z466 10),(R Z6318 u104 104),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u91 Z1378 91),(R Z7369 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2430,Z3745⟩,⟨⟨Z699,Z6719,Z699,Z699⟩,⟨Z1545,Z7638,Z1545,Z1545⟩,(R (R u116 Z2696 116) u120 120),Z4316⟩,⟨⟨(R Z852 u21 21),(R Z6886 u71 71),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z7810 u104 104),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4799 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5994,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u118 Z1141 118),(R Z7113 u71 71),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u37 Z2287 37),Z3472⟩,⟨⟨(R u91 Z557 91),Z6452,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),(R Z7434 u34 34),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2465,Z3791⟩,⟨⟨Z726,(R Z6769 u34 34),Z726,Z726⟩,⟨(R u91 Z1598 91),(R Z7665 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2810 56),Z4484⟩,⟨⟨Z930,(R Z6931 u128 128),Z930,Z930⟩,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3158,(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6064 u34 34),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1202,(R (R Z7144 u71 71) u128 128),Z1202,Z1202⟩,Z2342,Z3572⟩,⟨⟨Z639,(R Z6496 u34 34),Z639,Z639⟩,⟨(R u85 Z1475 85),(R Z7466 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u118 Z2573 118),(R Z3976 u8 8)⟩,⟨⟨(R Z771 u71 71),Z6804,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1654 u128 128),(R Z7704 u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u56 (R (R Z2880 u52 52) u54 54) 56),Z4592⟩,⟨⟨Z1000,(R Z6958 u128 128),Z1000,Z1000⟩,(R u37 Z1974 37),(R Z3258 u128 128),Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5236,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1070 85),(R Z7001 u104 104),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2194 u44 44),Z3351⟩,⟨⟨Z396,Z6250,Z396,Z396⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7343 u34 34),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2403,Z3663⟩,⟨⟨Z680,Z6583,Z680,Z680⟩,⟨Z1529,(R Z7538 u128 128),Z1529,Z1529⟩,Z2646,Z4156⟩,⟨⟨Z813,(R Z6848 u104 104),Z813,Z813⟩,⟨Z1791,(R (R Z7758 u34 34) u128 128),Z1791,Z1791⟩,(R u121 Z2973 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1127 85),(R Z7068 u71 71),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u108 Z2266 108),Z3413⟩,⟨⟨(R u10 Z478 10),Z6355,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1382 91),(R Z7387 u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2435,Z3752⟩,⟨⟨Z706,(R Z6723 u104 104),Z706,Z706⟩,⟨Z1550,(R (R Z7644 u34 34) u104 104),Z1550,Z1550⟩,(R u118 Z2797 118),Z4368⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6891 u34 34) u71 71),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u108 Z1859 108),(R (R Z3076 u44 44) u52 52),(R Z4806 u8 8)⟩⟩,⟨⟨⟨Z161,Z6008,Z161,Z161⟩,⟨Z1158,(R Z7126 u71 71),Z1158,Z1158⟩,(R u101 Z2310 101),Z3488⟩,⟨⟨(R u10 Z576 10),(R Z6462 u104 104),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1421 91),(R (R Z7445 u34 34) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2490 57),Z3828⟩,⟨⟨Z733,Z6781,Z733,Z733⟩,⟨Z1620,(R Z7677 u128 128),Z1620,Z1620⟩,Z2819,Z4520⟩,⟨⟨Z934,Z6937,Z934,Z934⟩,(R u118 (R u101 Z1939 101) 118),(R u118 Z3192 118),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z6072 u104 104),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u56 Z1214 56),(R (R (R Z7151 u71 71) u104 104) u128 128),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R Z2351 u38 38),Z3589⟩,⟨⟨Z644,(R Z6535 u34 34),Z644,Z644⟩,⟨(R u85 Z1487 85),Z7503,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u118 (R u116 Z2580 116) 118),(R Z4000 u8 8)⟩,⟨⟨(R Z775 u71 71),Z6820,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1658 u128 128),(R (R Z7711 u104 104) u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u57 Z2924 57),Z4620⟩,⟨⟨(R Z1014 u52 52),(R Z6974 u104 104),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R (R Z2009 u71 71) u104 104),Z3263,Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5116,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 Z1025 116),(R Z6982 u34 34),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u121 Z2102 121),(R u56 Z3273 56)⟩,⟨⟨(R Z295 u69 69),(R Z6106 u71 71),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1233,(R Z7299 u104 104),Z1233,Z1233⟩,Z2371,Z3604⟩,⟨⟨(R Z669 u69 69),(R Z6548 u34 34),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1504,Z7513,Z1504,Z1504⟩,(R u118 Z2586 118),(R Z4024 u8 8)⟩,⟨⟨Z784,(R Z6828 u128 128),Z784,Z784⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7733 u34 34) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2934 121),Z4692⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5436,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z7014 u104 104),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u108 Z2205 108),Z3373⟩,⟨⟨(R Z405 u104 104),(R Z6264 u104 104),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u10 Z1324 10),(R Z7356 u34 34),(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2411,Z3696⟩,⟨⟨Z685,(R Z6624 u104 104),Z685,Z685⟩,⟨Z1536,Z7555,Z1536,Z1536⟩,(R u116 Z2682 116),Z4264⟩,⟨⟨Z820,(R Z6858 u104 104),Z820,Z820⟩,⟨Z1817,(R Z7771 u104 104),Z1817,Z1817⟩,(R u121 Z2980 121),(R Z4771 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5954,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,(R (R Z7087 u71 71) u104 104),Z1133,Z1133⟩,(R u108 Z2273 108),Z3443⟩,⟨⟨(R u10 Z485 10),(R Z6364 u34 34),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1388 91),(R Z7410 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2444,Z3775⟩,⟨⟨Z717,(R Z6736 u71 71),Z717,Z717⟩,⟨(R u91 Z1584 91),(R Z7652 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R u118 (R Z2802 u117 117) 118) u120 120),Z4420⟩,⟨⟨Z898,(R (R Z6900 u71 71) u128 128),Z898,Z898⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z3132 121),(R Z4826 u8 8)⟩⟩,⟨⟨⟨Z184,Z6053,Z184,Z184⟩,⟨(R u85 Z1176 85),(R (R Z7132 u34 34) u71 71),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2320 101),Z3508⟩,⟨⟨(R u108 Z600 108),Z6476,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1426 91),(R Z7453 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2541,Z3860⟩,⟨⟨Z744,Z6788,Z744,Z744⟩,⟨Z1634,(R (R Z7689 u34 34) u104 104),Z1634,Z1634⟩,(R (R Z2854 u117 117) u120 120),Z4544⟩,⟨⟨(R u27 Z954 27),Z6947,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1960 37),Z3203,(R Z4861 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5126,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1030 116),(R Z6991 u128 128),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z2145 108),(R u56 Z3279 56)⟩,⟨⟨(R Z322 u8 8),(R (R Z6130 u34 34) u71 71),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1249 u120 120),Z7311,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2377,Z3619⟩,⟨⟨Z673,(R (R Z6565 u34 34) u128 128),Z673,Z673⟩,⟨Z1513,(R Z7525 u34 34),Z1513,Z1513⟩,(R Z2619 u52 52),Z4060⟩,⟨⟨(R Z798 u8 8),(R Z6838 u128 128),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1761,(R (R Z7740 u34 34) u128 128),Z1761,Z1761⟩,(R u121 Z2941 121),(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5457,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,(R Z7026 u128 128),Z1107,Z1107⟩,(R u108 Z2254 108),Z3380⟩,⟨⟨(R u65 Z447 65),(R Z6310 u34 34),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1357 u74 74),(R Z7362 u104 104),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2427,Z3724⟩,⟨⟨(R u10 Z689 10),(R Z6713 u71 71),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1541,Z7634,Z1541,Z1541⟩,(R u116 Z2693 116),Z4304⟩,⟨⟨Z828,(R Z6873 u128 128),Z828,Z828⟩,⟨(R u108 Z1846 108),(R Z7790 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4786 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5986,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,(R Z7109 u71 71),Z1138,Z1138⟩,(R u37 Z2278 37),Z3469⟩,⟨⟨(R u27 Z531 27),Z6449,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1392 91),(R Z7426 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2451,Z3786⟩,⟨⟨(R Z722 u74 74),(R Z6742 u71 71),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1592 91),(R Z7659 u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2806,Z4460⟩,⟨⟨Z908,(R Z6922 u34 34),Z908,Z908⟩,(R u101 Z1894 101),(R u121 Z3144 121),(R Z4831 u8 8)⟩⟩,⟨⟨⟨Z192,(R Z6061 u34 34),Z192,Z192⟩,⟨(R u85 Z1189 85),(R Z7139 u71 71),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2333,Z3545⟩,⟨⟨(R Z612 u74 74),(R Z6491 u128 128),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1447,(R Z7460 u128 128),Z1447,Z1447⟩,(R u118 (R u116 Z2568 116) 118),Z3875⟩,⟨⟨Z757,Z6797,Z757,Z757⟩,⟨Z1646,(R (R Z7696 u34 34) u128 128),Z1646,Z1646⟩,(R u56 Z2868 56),Z4564⟩,⟨⟨Z985,Z6953,Z985,Z985⟩,(R u37 Z1971 37),Z3219,(R Z4893 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5209,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1034 116),(R Z6996 u34 34),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z2168 u74 74),Z3317⟩,⟨⟨Z390,(R Z6146 u71 71),Z390,Z390⟩,⟨(R Z1253 u120 120),(R Z7335 u104 104),(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2381,Z3645⟩,⟨⟨(R u10 Z677 10),(R Z6570 u104 104),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1526,(R Z7531 u104 104),Z1526,Z1526⟩,(R u116 Z2627 116),Z4116⟩,⟨⟨Z807,(R Z6843 u34 34),Z807,Z807⟩,⟨Z1786,(R (R (R Z7747 u34 34) u104 104) u128 128),Z1786,Z1786⟩,(R u57 Z2950 57),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5607,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1123 85),(R (R Z7058 u34 34) u71 71),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u108 Z2262 108),Z3386⟩,⟨⟨(R u10 Z471 10),(R Z6320 u104 104),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1379 91),(R Z7371 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2431,Z3746⟩,⟨⟨Z700,Z6720,Z700,Z700⟩,⟨Z1546,Z7641,Z1546,Z1546⟩,(R (R u116 Z2698 116) u120 120),Z4328⟩,⟨⟨(R u65 Z859 65),(R Z6887 u71 71),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u108 Z1853 108),(R (R Z7817 u104 104) u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5996,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R (R Z7117 u71 71) u128 128),Z1148,Z1148⟩,(R u37 Z2291 37),Z3475⟩,⟨⟨Z560,(R Z6454 u34 34),Z560,Z560⟩,⟨(R u27 Z1398 27),Z7442,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u108 Z2468 108),Z3792⟩,⟨⟨Z728,Z6770,Z728,Z728⟩,⟨Z1606,(R (R Z7666 u104 104) u128 128),Z1606,Z1606⟩,(R u56 Z2811 56),Z4488⟩,⟨⟨Z931,Z6932,Z931,Z931⟩,(R u101 Z1936 101),Z3168,(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6066,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u56 Z1205 56),(R (R Z7146 u71 71) u104 104),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2345,Z3575⟩,⟨⟨Z640,(R Z6530 u128 128),Z640,Z640⟩,⟨(R u85 Z1481 85),(R (R Z7467 u104 104) u128 128),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u118 Z2574 118),(R Z3980 u8 8)⟩,⟨⟨(R Z772 u71 71),(R Z6805 u128 128),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1655 u128 128),(R Z7706 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u56 (R (R Z2881 u52 52) u54 54) 56),Z4596⟩,⟨⟨Z1001,Z6971,Z1001,Z1001⟩,(R u101 Z1995 101),(R Z3259 u128 128),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5246,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1073 85),Z7007,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u108 Z2197 108),Z3352⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z6252,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7347,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2404,Z3689⟩,⟨⟨Z681,(R Z6600 u128 128),Z681,Z681⟩,⟨Z1530,(R Z7540 u104 104),Z1530,Z1530⟩,(R u116 Z2675 116),Z4180⟩,⟨⟨Z816,Z6850,Z816,Z816⟩,⟨Z1812,(R Z7761 u34 34),Z1812,Z1812⟩,(R u121 Z2976 121),(R Z4758 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5736,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R (R Z7072 u34 34) u71 71),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R u108 Z2267 108),Z3415⟩,⟨⟨(R u10 Z480 10),Z6358,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1383 91),(R Z7401 u34 34),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2437,Z3754⟩,⟨⟨Z707,Z6725,Z707,Z707⟩,⟨Z1551,(R Z7646 u34 34),Z1551,Z1551⟩,(R u118 Z2798 118),Z4372⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6893 u71 71) u104 104),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u116 Z1860 116),(R u116 (R u108 Z3092 108) 116),(R Z4808 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z6030 u71 71),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1167,(R (R Z7127 u71 71) u128 128),Z1167,Z1167⟩,(R u101 Z2311 101),Z3489⟩,⟨⟨(R u10 Z577 10),(R Z6464 u104 104),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1422 91),(R Z7447 u34 34),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2499 57),Z3830⟩,⟨⟨Z735,(R Z6783 u34 34),Z735,Z735⟩,⟨Z1621,Z7680,Z1621,Z1621⟩,Z2821,Z4524⟩,⟨⟨Z935,(R Z6938 u104 104),Z935,Z935⟩,(R u101 Z1940 101),(R u118 Z3193 118),(R Z4853 u8 8)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6078,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u56 Z1216 56),(R Z7165 u71 71),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R Z2353 u38 38),Z3593⟩,⟨⟨Z650,(R Z6536 u34 34),Z650,Z650⟩,⟨(R u85 Z1493 85),(R Z7504 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u116 Z2581 116),(R Z4008 u8 8)⟩,⟨⟨Z777,(R Z6821 u104 104),Z777,Z777⟩,⟨Z1659,Z7721,Z1659,Z1659⟩,(R u57 Z2925 57),Z4640⟩,⟨⟨Z1018,Z6976,Z1018,Z1018⟩,(R u56 Z2028 56),(R u56 Z3266 56),Z5089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23319 ok23319)
