import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s35170 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490079) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 1026919680415924276) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806208975238511067168) (lf 9298167915131978907694) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13134604257418382180388) (lf 738675003700232206) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 918820095354028164) (lf 3277145) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1417261) (lf 1080981571400237142) (lf 1417261) (lf 1417261)) (node (lf 7315529805) (lf 9372081028500401651824) (lf 7315529805) (lf 7315529805)) (node (lf 110016824881924623630434348) (lf 8707583860102396117012) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14429708439) (lf 1026904287253135384) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 9297933718055750565916) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167561) (lf 1112479278651703328) (lf 5839167561) (lf 5839167561)) (node (lf 2056403) (lf 990879885126402080) (lf 2056403) (lf 2056403))) (node (node (lf 18144022454295) (lf 878300894658461736) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416622745) (lf 9297942731852075089960) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 8781316788803793485836) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2089087))) (node (node (node (lf 1204363) (lf 3359023) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855876) (lf 1026927929907249210) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115943860034904130) (lf 9150593972437638709312) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870067985174806694) (lf 1062937480237678606) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088333) (lf 3457381) (lf 5436088333) (lf 5436088333)) (node (lf 15906250925) (lf 1035953271707844708) (lf 15906250925) (lf 15906250925)) (node (lf 6375989319) (lf 891811141905858572) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 999880487445594132) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 864776894858919964) (lf 50031738724379) (lf 50031738724379)) (node (lf 483379) (lf 7822320292945868685340) (lf 483379) (lf 483379)) (node (lf 8120967193) (lf 98418102403120) (lf 8120967193) (lf 8120967193)) (node (lf 7852433461) (lf 1062939679261229092) (lf 7852433461) (lf 7852433461))) (node (node (lf 855771900802187414) (lf 1135014319756378152) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953542829) (lf 7379481350381815316524) (lf 12953542829) (lf 12953542829)) (node (lf 9371954918371161194702) (lf 8781370831999322030092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8523751521))) (node (node (node (lf 1351813) (lf 3391803) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 1080971125838446656) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 9371909869724328706120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369576617) (lf 1071953475719790606) (lf 15369576617) (lf 15369576617))) (node (node (lf 29139004497941) (lf 3342703) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403519221927) (lf 1135039060579942512) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 98418102239246) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 8117360110635189665818) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129505521691) (lf 1135014318951071772) (lf 51129505521691) (lf 51129505521691)) (node (lf 9002839869819446395028) (lf 9150593952646429409308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846135515) (lf 135805658841156) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 1071953475719954480) (lf 2040055) (lf 2040055))) (node (node (lf 6509830173) (lf 1080958477897957420) (lf 6509830173) (lf 6509830173)) (node (lf 16980025517) (lf 9150485875051465343020) (lf 16980025517) (lf 16980025517)) (node (lf 6510338081) (lf 891789696731480076) (lf 6510338081) (lf 6510338081)) (lf 3227907))) (node (node (node (lf 13490266265) (lf 3342661) (lf 13490266265) (lf 13490266265)) (node (lf 11879653541) (lf 1135017070347386952) (lf 11879653541) (lf 11879653541)) (node (lf 1794253) (lf 9298185950421209350228) (lf 1794253) (lf 1794253)) (node (lf 15906726115) (lf 999920069864292366) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362477615) (lf 6346436651858344083484) (lf 4362477615) (lf 4362477615)) (node (lf 120960574963860) (lf 806234503185203220) (lf 120960574963860) (lf 120960574963860)) (node (lf 13577312605488510795824) (lf 8707601881097975398432) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10537361557) (lf 1008893187278503966) (lf 10537361557) (lf 10537361557)) (node (lf 2023591) (lf 9297933719155262193694) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726983196) (lf 891789696731037708) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17114816731) (lf 122052099571780) (lf 17114816731) (lf 17114816731))) (node (node (lf 1008911880453079196) (lf 1026916381881040942) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341883) (lf 9150611975841031946284) (lf 8523341883) (lf 8523341883)) (node (lf 15101296800) (lf 8781641047976964751372) (lf 15101296800) (lf 15101296800)) (lf 3440913)))) (node (node (node (node (lf 286739) (lf 3326245) (lf 286739) (lf 286739)) (node (lf 88255274414894044026257412) (lf 1116999922052169780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953526449) (lf 9371954894725486215220) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 84667764260878) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080497671) (lf 3244381) (lf 2080497671) (lf 2080497671)) (node (lf 3020201997) (lf 1026943869671735392) (lf 3020201997) (lf 3020201997)) (node (lf 5167947789) (lf 135799081385996) (lf 5167947789) (lf 5167947789)) (node (lf 139104127639725) (lf 8117306064141126238228) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330428900450345598996) (lf 1134990678310223896) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751766697) (lf 8855220867485170778140) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967255) (lf 891811143248035872) (lf 8120967255) (lf 8120967255)) (node (lf 1728691) (lf 8191345248612301635616) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915351) (lf 954855489308098600) (lf 52228882915351) (lf 52228882915351)) (node (lf 16711688377) (lf 7896161319033439420456) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 693631312992616460) (lf 53332690001951) (lf 53332690001951)) (lf 140203773386943))) (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 1135009370007896122) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115943859833552900) (lf 9298239982621621616704) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504023721) (lf 891802890870751246) (lf 15504023721) (lf 15504023721))) (node (node (lf 1225023082331373582) (lf 3457383) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 130303739076749) (lf 1117018065000661092) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 135799081926668) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 6051252716781923729434) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404368998033204142098) (lf 954848892238331932) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466515) (lf 8265096193911231774748) (lf 1466515) (lf 1466515)) (node (lf 12691900407449651839000) (lf 135801497845808) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 16712114357) (lf 990882084149657636) (lf 16712114357) (lf 16712114357))) (node (node (lf 999903581619609750) (lf 810742500255236140) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12550840477) (lf 9150368781461153497132) (lf 12550840477) (lf 12550840477)) (node (lf 9371954918370892693662) (lf 738667310071709708) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 8389599329))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 1333091880732508196) (lf 1135014321366990912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436416071) (lf 9371981927318366765128) (lf 5436416071) (lf 5436416071)) (node (lf 16711753897) (lf 122052099473422) (lf 16711753897) (lf 16711753897))) (node (node (lf 83418980732527781374738436) (lf 3391859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130853696299174) (lf 1135043458626453624) (lf 130853696299174) (lf 130853696299174)) (node (lf 14698586323) (lf 7986511886) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 990876586591420442) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888187405) (lf 878296495940796446) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515699) (lf 9150666010240467468316) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 135804584968272) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 990888681219424304) (lf 2039929) (lf 2039929))) (node (node (lf 87046201075363972919820312) (lf 1135001673426501676) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1135012671697354924) (lf 8412670155297269645356) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 6510321745) (lf 1062926485121695756) (lf 6510321745) (lf 6510321745)) (lf 3514795))) (node (node (node (lf 900812294652477572) (lf 3260743) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 12416589993) (lf 1008922877850550356) (lf 12416589993) (lf 12416589993)) (node (lf 1794255) (lf 9150621006130030886998) (lf 1794255) (lf 1794255)) (node (lf 1126030764565946594) (lf 5903651739295679725588) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7822230220957885309060) (lf 711652313336627224) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 8264898035527627112476) (lf 3288703017) (lf 3288703017)) (node (lf 134155184283796) (lf 98416223453204) (lf 134155184283796) (lf 134155184283796)) (node (lf 16175177905) (lf 792721500716531744) (lf 16175177905) (lf 16175177905))) (node (node (lf 14832345243) (lf 1035935127282958366) (lf 14832345243) (lf 14832345243)) (node (lf 4362543157) (lf 8855446048566051340318) (lf 4362543157) (lf 4362543157)) (node (lf 123709890978005) (lf 1062926485121253388) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615725) (lf 1071986461069115460) (lf 8389615725) (lf 8389615725))) (node (node (lf 303139) (lf 1080971124630487086) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 9372062976718496792620) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 693635708220506126) (lf 15369789603) (lf 15369789603)) (lf 3277077)))) (node (node (node (node (lf 1138821) (lf 3457321) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 864793392365174842) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194036617376) (lf 9298113878533520130106) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365639) (lf 1071941381091704846) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9961593105864873598982) (lf 3162463) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 59926672416805) (lf 1080987068958376032) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906611405) (lf 806232303625043980) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 792714903646765076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805780629) (lf 878288799225069596) (lf 10805780629) (lf 10805780629)) (node (lf 864788446912544936) (lf 8855247889082935050268) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120885273) (lf 1112510064977739808) (lf 8120885273) (lf 8120885273)) (node (lf 8121131109) (lf 792723699739787300) (lf 8121131109) (lf 8121131109))) (node (node (lf 86441664369572614550765582) (lf 1008913530189774888) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9150449853405299277976) (lf 9150539916047970631720) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 6051252709085342334988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1148553160883421374))) (node (node (node (lf 1409392645) (lf 3522869) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 954870336271843392) (lf 11342766215) (lf 11342766215)) (node (lf 56629748359175) (lf 9372081002112122585152) (lf 56629748359175) (lf 56629748359175)) (node (lf 16711999689) (lf 1062939679260966926) (lf 16711999689) (lf 16711999689))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 1144039662764933220) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1112518859728715788) (lf 16040845519) (lf 16040845519)) (node (lf 110621361574202983892762670) (lf 720660608143589402) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6862900449933387776138) (lf 1008913529384468508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 93091568007182266614972436) (lf 9298113862040845713436) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8255152219) (lf 1062947930162167856) (lf 8255152219) (lf 8255152219)) (node (lf 16443547861) (lf 8191345250811324891172) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214846493) (lf 878307491996762156) (lf 2214846493) (lf 2214846493)) (node (lf 16980074653) (lf 7896044227642150830124) (lf 16980074653) (lf 16980074653)) (node (lf 53332690051153) (lf 8781388846397831544844) (lf 53332690051153) (lf 53332690051153)) (lf 8389402689))) (node (node (node (lf 1237127) (lf 3473729) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 963880284506996808) (lf 97318121824421) (lf 97318121824421)) (node (lf 745549) (lf 8265105231896812109908) (lf 745549) (lf 745549)) (node (lf 1117019166727536808) (lf 990900775847247886) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1450033) (lf 1144052856904466556) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 12013142030) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 999883785980477466) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10477894764999764770828) (lf 878300893987373086) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 2023609) (lf 9372062967922403770396) (lf 2023609) (lf 2023609)) (node (lf 51133398294557) (lf 135805658841168) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 8191345257408394657840) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954585) (lf 878300895061114926) (lf 123705863954585) (lf 123705863954585)) (node (lf 1135012671294636188) (lf 8265105209906579554348) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 6510223393) (lf 8707754992490189996044) (lf 6510223393) (lf 6510223393)) (lf 3195149))) (node (node (node (lf 1269899) (lf 3260747) (lf 1269899) (lf 1269899)) (node (lf 3959791651) (lf 1080980471888609364) (lf 3959791651) (lf 3959791651)) (node (lf 1925315) (lf 9298240000213807661152) (lf 1925315) (lf 1925315)) (node (lf 62129722662957) (lf 693635711844433940) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5838725143) (lf 878297595049787416) (lf 5838725143) (lf 5838725143)) (node (lf 7583703085) (lf 7379472334386467536924) (lf 7583703085) (lf 7583703085)) (node (lf 122609976631495) (lf 1112477079225761818) (lf 122609976631495) (lf 122609976631495)) (node (lf 111830139851395718072385586) (lf 891800691847757856) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805813389) (lf 1134993976845107230) (lf 10805813389) (lf 10805813389)) (node (lf 4362543145) (lf 7895981175048344272936) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218701) (lf 6051198665889813790732) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347548) (lf 1071965570347958342) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1017911383462019235) (lf 1135014320159031342) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325087) (lf 8412553062806469427246) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520101) (lf 81368424022030) (lf 59930162520101) (lf 59930162520101)) (lf 3162395)))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 963877535123947578) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 8412670166292385923136) (lf 1630403) (lf 1630403)) (node (lf 15504007367) (lf 891800691847462926) (lf 15504007367) (lf 15504007367))) (node (node (lf 3288604687) (lf 3342687) (lf 3288604687) (lf 3288604687)) (node (lf 11879686309) (lf 1135030264486920288) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 806241099718197260) (lf 5436465223) (lf 5436465223)) (node (lf 8855504637150434525356) (lf 1062930883168206868) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269787) (lf 783712106397941788) (lf 1269787) (lf 1269787)) (node (lf 1080969475564880040) (lf 9297996768450533867548) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5704851481) (lf 98417297096740) (lf 5704851481) (lf 5704851481)) (node (lf 8389566549) (lf 891802890871013412) (lf 8389566549) (lf 8389566549))) (node (node (lf 122606352326807) (lf 1080956278874701864) (lf 122606352326807) (lf 122606352326807)) (node (lf 16845889723) (lf 9150593959243499175976) (lf 16845889723) (lf 16845889723)) (node (lf 123710025162911) (lf 720652911562194956) (lf 123710025162911) (lf 123710025162911)) (lf 8523849793))) (node (node (node (lf 4630683653) (lf 3473719) (lf 4630683653) (lf 4630683653)) (node (lf 11745419399) (lf 1026926277485690944) (lf 11745419399) (lf 11745419399)) (node (lf 127008023060679) (lf 9150539933640156676168) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175112393) (lf 96762392346638) (lf 16175112393) (lf 16175112393))) (node (node (lf 14161240211) (lf 3162479) (lf 14161240211) (lf 14161240211)) (node (lf 61026184060943) (lf 1144040762276560998) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223433) (lf 98417028366350) (lf 6510223433) (lf 6510223433)) (node (lf 131407411994799) (lf 738675005847797786) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618172539877081226) (lf 1080971123422527516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101716973625493) (lf 9298122869240100470812) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376087579) (lf 12013142084) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 96762392510512) (lf 991351) (lf 991351))) (node (node (lf 4362346527) (lf 1008900883859898412) (lf 4362346527) (lf 4362346527)) (node (lf 12953428125) (lf 7822320301741961707564) (lf 12953428125) (lf 12953428125)) (node (lf 794719) (lf 8117360102938608271372) (lf 794719) (lf 794719)) (lf 7584096321))) (node (node (node (lf 11342651527) (lf 3195205) (lf 11342651527) (lf 11342651527)) (node (lf 11879653543) (lf 1035937878545055816) (lf 11879653543) (lf 11879653543)) (node (lf 876635) (lf 9150593983432754987092) (lf 876635) (lf 876635)) (node (lf 7449976939) (lf 120952453726222) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695688749) (lf 8265096191712208519192) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995510293) (lf 129754385448974) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584194641) (lf 6493992592248802672672) (lf 7584194641) (lf 7584194641))) (node (node (lf 88521223397517) (lf 878307491057238046) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564839) (lf 7895981169550786134046) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 720652908340822028) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 108857020432452) (lf 16980599019) (lf 16980599019))) (node (node (lf 123708011454621) (lf 900827139535339566) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592287) (lf 9371909854331165917228) (lf 4362592287) (lf 4362592287)) (node (lf 15101313244) (lf 1062926485121794060) (lf 15101313244) (lf 15101313244)) (lf 3326221))) (node (node (node (lf 3020136461) (lf 3211601) (lf 3020136461) (lf 3020136461)) (node (lf 1342130966160048162) (lf 1144030866671910996) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8634058124478226382986) (lf 9372081019704308629600) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 59930162339885) (lf 720657308803399700) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14429659287) (lf 900827138058944536) (lf 14429659287) (lf 14429659287)) (node (lf 7583834161) (lf 8412490002516081475612) (lf 7583834161) (lf 7583834161)) (node (lf 1108003719927611542) (lf 98416626106394) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007219) (lf 1071944679626932256) (lf 2007219) (lf 2007219))) (node (node (lf 121506572181645) (lf 774711504212951080) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639529) (lf 9297933724652820332584) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 666609716033650700) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980549869) (lf 1071977664975962192) (lf 16980549869) (lf 16980549869))) (node (node (lf 55528357404707) (lf 954870335466537012) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325151) (lf 8412670156396781273134) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426180) (lf 999880487445102606) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391773))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 1026927929504596020) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575601) (lf 8486529190285791756334) (lf 12953575601) (lf 12953575601)) (node (lf 15906676963) (lf 792718200033984526) (lf 15906676963) (lf 15906676963))) (node (node (lf 918828891447050372) (lf 3539291) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288703013) (lf 1117010368419266646) (lf 3288703013) (lf 3288703013)) (node (lf 5436448781) (lf 9372081032898448162936) (lf 5436448781) (lf 5436448781)) (node (lf 110016824868412175078228012) (lf 6493992585651732906004) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7895918115861830975622) (lf 1026927927625547800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 9371720694350722990108) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885333) (lf 806241101060374560) (lf 8120885333) (lf 8120885333)) (node (lf 2056371) (lf 999887084515360800) (lf 2056371) (lf 2056371))) (node (node (lf 18144022454287) (lf 878304193193394216) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 9371729708147047514152) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976408625308) (lf 5903651734897633214476) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8523735135))) (node (node (node (lf 1335435) (lf 3440943) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1080971125435793466) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 9298167925027583557696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175128805) (lf 1071944679626637326) (lf 16175128805) (lf 16175128805))) (node (node (lf 5436219405) (lf 3539301) (lf 5436219405) (lf 5436219405)) (node (lf 130304007577741) (lf 1080989264223535204) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 76971183071244) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 1062930883168305172) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 32437673615379) (lf 878307490923020316) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482931) (lf 8265042150715703230492) (lf 1482931) (lf 1482931)) (node (lf 8120770585) (lf 135801497747504) (lf 8120770585) (lf 8120770585)) (node (lf 16980582645) (lf 1071946878650187812) (lf 16980582645) (lf 16980582645))) (node (node (lf 999887088878043286) (lf 1144021519011135528) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12953542813) (lf 7822203208151649861676) (lf 12953542813) (lf 12953542813)) (node (lf 8265145767599913156766) (lf 6493992581253686394892) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8523751489))) (node (node (node (lf 10000375941) (lf 3440955) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061861) (lf 1116998270033264704) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 9298167929425630068808) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 108856349327374) (lf 16712081609) (lf 16712081609))) (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458762415) (lf 1144046256076603504) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 135801497583630) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 8191147086930162090010) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944730714125) (lf 1144021518205829148) (lf 15944730714125) (lf 15944730714125)) (node (lf 466983) (lf 9298167905236374257692) (lf 466983) (lf 466983)) (node (lf 14832853147) (lf 108863664291910) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 891809488611885104) (lf 2089207) (lf 2089207))) (node (node (lf 4362346521) (lf 1080971124496269356) (lf 4362346521) (lf 4362346521)) (node (lf 16980025501) (lf 9371846803936382615596) (lf 16980025501) (lf 16980025501)) (node (lf 6510321745) (lf 76971183210508) (lf 6510321745) (lf 6510321745)) (lf 3293443))) (node (node (node (lf 92369178378372) (lf 3162439) (lf 92369178378372) (lf 92369178378372)) (node (lf 12416524453) (lf 1144024269602144328) (lf 12416524453) (lf 12416524453)) (node (lf 1925325) (lf 9298239993616737894484) (lf 1925325) (lf 1925325)) (node (lf 16846266603) (lf 1062970465587003406) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822230220957885309074) (lf 3211649) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62126769446959) (lf 6420223628153316507676) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364884) (lf 1112479277846396948) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194349) (lf 8781388857392947822624) (lf 16175194349) (lf 16175194349))) (node (node (lf 121506572230805) (lf 1008913529518686238) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023575) (lf 9371720695450234617886) (lf 2023575) (lf 2023575)) (node (lf 105181121531399715726917660) (lf 76971182768140) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17114816699) (lf 129749620490308) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008911880453079192) (lf 1026927929101942830) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228243487) (lf 9150666019036560490540) (lf 4228243487) (lf 4228243487)) (node (lf 1859683) (lf 8707863078881247084556) (lf 1859683) (lf 1859683)) (lf 3457297)))) (node (node (node (node (lf 548883) (lf 3375401) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 1135006071473012788) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953526433) (lf 8855464075059188760628) (lf 12953526433) (lf 12953526433)) (node (lf 16443547813) (lf 990876586591076366) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239495) (lf 3277149) (lf 3154239495) (lf 3154239495)) (node (lf 7315234853) (lf 1026943873429831776) (lf 7315234853) (lf 7315234853)) (node (lf 7315628109) (lf 806225706555179020) (lf 7315628109) (lf 7315628109)) (node (lf 139104396091621) (lf 8191093040436098662420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520954929301) (lf 1135014318682636312) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 9150368772665060474908) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510272537) (lf 98417028759584) (lf 6510272537) (lf 6510272537)) (node (lf 9224480056518695862450) (lf 8707854082677108604960) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52228882915343) (lf 954870334661230632) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416524441) (lf 8265096200508301541416) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 693631313797922828) (lf 69825498701855) (lf 69825498701855)) (lf 1148555360443678942))) (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 6912532487) (lf 1135014320964337722) (lf 6912532487) (lf 6912532487)) (node (lf 1630279) (lf 9372026958916594040896) (lf 1630279) (lf 1630279)) (node (lf 16712081639) (lf 90165322481678) (lf 16712081639) (lf 16712081639))) (node (node (lf 1225023082331373580) (lf 3539303) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 15906218125) (lf 1135032459752079460) (lf 15906218125) (lf 15906218125)) (node (lf 7449731087) (lf 1112510063635562508) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567834702) (lf 6493974574551758274586) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10404369013426501156891) (lf 954870333855924252) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1482805) (lf 8412670146501176623132) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 990890336124108848) (lf 1794139) (lf 1794139)) (node (lf 16980549861) (lf 999889283538616356) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581552459926) (lf 878300894926897196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980074677) (lf 9297942734051098345516) (lf 16980074677) (lf 16980074677)) (node (lf 9371950412022486253726) (lf 8117306059743079727116) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8389599297))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 1333096278779019300) (lf 1144019867797536832) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 5436416069) (lf 9372026963314640552008) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664420122824) (lf 129749620391950) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 83418980840616371656237074) (lf 3424627) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 130854635831471) (lf 1144050654123114616) (lf 130854635831471) (lf 130854635831471)) (node (lf 14295916691) (lf 16576446478) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 1062934181703090202) (lf 1974385) (lf 1974385))) (node (node (lf 51129505521685) (lf 783713205909569566) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564857) (lf 9298239962830412316700) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 129754385449040) (lf 14698569883) (lf 14698569883)) (node (lf 136905708437688) (lf 999895880608383024) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 106113677910173) (lf 1135014320024813612) (lf 106113677910173) (lf 106113677910173)) (node (lf 1135012671697354908) (lf 9150539918246993887276) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 53332555735073) (lf 1071933684510654476) (lf 53332555735073) (lf 53332555735073)) (lf 3547567))) (node (node (node (lf 109962438312070) (lf 3293511) (lf 109962438312070) (lf 109962438312070)) (node (lf 1450153) (lf 1026937272601968724) (lf 1450153) (lf 1450153)) (node (lf 1925327) (lf 8855464099248444571744) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 6493947549655459119124) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 878288798956634136) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 9297915703657241051164) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 1062947928283119636) (lf 1761367) (lf 1761367)) (node (lf 132507124990128) (lf 8117360113933724549152) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 88521223348365) (lf 1080971123556745246) (lf 88521223348365) (lf 88521223348365)) (node (lf 3825639465) (lf 9298167906335885885470) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928845) (lf 1071933684510212108) (lf 123709890928845) (lf 123709890928845)) (node (lf 68727732019293) (lf 990900775847329862) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11208532131) (lf 1116988374428614702) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 9372080991117006307372) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 720657306387382286) (lf 15504007331) (lf 15504007331)) (lf 3326229)))) (node (node (node (node (lf 1204357) (lf 3522857) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 878307492936286266) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 9298167921729048674362) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 738678302235164686) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2214715405) (lf 3211615) (lf 2214715405) (lf 2214715405)) (node (lf 59926672416781) (lf 1117015862219309152) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738445) (lf 1112477078286237708) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 8117360107336654782484) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393365) (lf 756690503801831452) (lf 12416393365) (lf 12416393365)) (node (lf 8855301943827497320616) (lf 9150395794262824747036) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967253) (lf 1112511164489383968) (lf 8120967253) (lf 8120967253)) (node (lf 8121131093) (lf 8117360116132747804708) (lf 8121131093) (lf 8121131093))) (node (node (lf 88521357615255) (lf 1026913083346157608) (lf 88521357615255) (lf 88521357615255)) (node (lf 1531963) (lf 9298113868637915480104) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 6493974566855176880140) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8523849849))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 963877535526600768) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848834) (lf 7896161336625625464904) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711999657) (lf 1071946878649925646) (lf 16711999657) (lf 16711999657))) (node (node (lf 10403094675) (lf 3260781) (lf 10403094675) (lf 10403094675)) (node (lf 3288719375) (lf 1080990367493259366) (lf 3288719375) (lf 3288719375)) (node (lf 130856783569094) (lf 1071955127001006092) (lf 130856783569094) (lf 130856783569094)) (node (lf 140203907735783) (lf 8117288053041151606810) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8043492070650799079562) (lf 1026906486276390940) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11363716796102272647188) (lf 9371900838335818137628) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869851) (lf 1112518862144634928) (lf 6241869851) (lf 6241869851)) (node (lf 16443547829) (lf 8707854084876131860516) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342749213) (lf 900827139401121836) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953493677) (lf 9150422824656682041388) (lf 12953493677) (lf 12953493677)) (node (lf 6510338141) (lf 792710504794947596) (lf 6510338141) (lf 6510338141)) (lf 8121098337))) (node (node (node (lf 1368199) (lf 3506497) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 1008916280780783688) (lf 11342766245) (lf 11342766245)) (node (lf 876621) (lf 9150548947436481200212) (lf 876621) (lf 876621)) (node (lf 1117024664419893416) (lf 999907975236206606) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189365801) (lf 7822122132363240767512) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820741) (lf 16576544782) (lf 6241820741) (lf 6241820741)) (node (lf 7584211025) (lf 1062934181703188506) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164982626875818004) (lf 837756401438113822) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564851) (lf 9372080982320913285148) (lf 1564851) (lf 1564851)) (node (lf 68725718605853) (lf 1112518865097424988) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523833403) (lf 8707854091473201627184) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454623) (lf 837765197531136046) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 8855401020266358947884) (lf 1564735) (lf 1564735)) (node (lf 794657) (lf 8781541968785162420236) (lf 794657) (lf 794657)) (lf 3244301))) (node (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (node (lf 7181131821) (lf 1117009268907638868) (lf 7181131821) (lf 7181131821)) (node (lf 1925339) (lf 9372026976508780085344) (lf 1925339) (lf 1925339)) (node (lf 68727060930605) (lf 8117261028144852451348) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893331) (lf 878300893584719896) (lf 10268893331) (lf 10268893331)) (node (lf 4362477609) (lf 7822194192156302082076) (lf 4362477609) (lf 4362477609)) (node (lf 122609976533143) (lf 806241100657721370) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023669) (lf 87966299488288) (lf 2023669) (lf 2023669))) (node (node (lf 121506840682637) (lf 1135014319085289502) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 8264916056523206393896) (lf 4362543129) (lf 4362543129)) (node (lf 123709890863261) (lf 6493920523659648335884) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980599021) (lf 8781650087062056714310) (lf 16980599021) (lf 16980599021))) (node (node (lf 1351717) (lf 1144021519413788718) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9150422825756193669166) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918533) (lf 891794094777597966) (lf 64328745918533) (lf 64328745918533)) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 1008908580441292858) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 8855392024062220468288) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 87966299193358) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436088335) (lf 3514795) (lf 5436088335) (lf 5436088335)) (node (lf 97318390243469) (lf 1144037459983581280) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1112485874379390988) (lf 6376005711) (lf 6376005711)) (node (lf 9298240007368015970476) (lf 891794095449096212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 17044376608787) (lf 878297595318222876) (lf 17044376608787) (lf 17044376608787)) (node (lf 1080969475564863656) (lf 9371783744745506291740) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120868889) (lf 135800692441124) (lf 8120868889) (lf 8120868889)) (node (lf 8389566517) (lf 90165322743844) (lf 8389566517) (lf 8389566517))) (node (node (lf 122608365609119) (lf 1080971124227833896) (lf 122608365609119) (lf 122608365609119)) (node (lf 16845856923) (lf 9298167911833444024360) (lf 16845856923) (lf 16845856923)) (node (lf 123710025097375) (lf 8117288045344570212364) (lf 123710025097375) (lf 123710025097375)) (lf 8523817073))) (node (node (node (lf 4630814725) (lf 3506487) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 1026927930309902400) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 9298113886230101524552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175112361) (lf 990888681219162126) (lf 16175112361) (lf 16175112361))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154436111) (lf 1117024658312331376) (lf 3154436111) (lf 3154436111)) (node (lf 7583965257) (lf 135800423710734) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485231) (lf 738675006653104154) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 1116978478823964700) (lf 1286173) (lf 1286173)) (node (lf 12148056213) (lf 9371909845535072895004) (lf 12148056213) (lf 12148056213)) (node (lf 104576584825608357357961242) (lf 16576544836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040503) (lf 990888681219326000) (lf 1040503) (lf 1040503))) (node (node (lf 2214830105) (lf 1008913530458210348) (lf 2214830105) (lf 2214830105)) (node (lf 16980123821) (lf 7896107278036934131756) (lf 16980123821) (lf 16980123821)) (node (lf 6510338081) (lf 8191147079233580695564) (lf 6510338081) (lf 6510338081)) (lf 14167666970339759226976))) (node (node (node (lf 13490135175) (lf 3227973) (lf 13490135175) (lf 13490135175)) (node (lf 1384615) (lf 1080973871060746312) (lf 1384615) (lf 1384615)) (node (lf 12175328519692063703106) (lf 9298167936022699835476) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 893035) (lf 122052099571726) (lf 893035) (lf 893035))) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 7895918118056491204636) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785941) (lf 135805524606990) (lf 121510330785941) (lf 121510330785941)) (node (lf 7584194609) (lf 738678304382681120) (lf 7584194609) (lf 7584194609))) (node (node (lf 10805813403) (lf 900827138461597726) (lf 10805813403) (lf 10805813403)) (node (lf 1564823) (lf 8264916051025648255006) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 738667307118739468) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 990900775847247940) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454617) (lf 954870335063883822) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523358271) (lf 9298167914032467279916) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095008) (lf 1071933684510752780) (lf 123709958095008) (lf 123709958095008)) (lf 3162383))) (node (node (node (lf 5167751181) (lf 3244369) (lf 5167751181) (lf 5167751181)) (node (lf 1342130966965370924) (lf 1008923977362178134) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1679437) (lf 9150666049822886068324) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 7305631310497920057364) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671546515) (lf 954870333587488792) (lf 10671546515) (lf 10671546515)) (node (lf 91882494649641645491191848) (lf 8486276978811053899804) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1108007568553853078) (lf 84670381948954) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 891800692518862880) (lf 2023651) (lf 2023651))) (node (node (lf 14832345237) (lf 878296496611885096) (lf 14832345237) (lf 14832345237)) (node (lf 8120639513) (lf 9371720700947792756776) (lf 8120639513) (lf 8120639513)) (node (lf 8265136760400524181660) (lf 8117234002149041668108) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980549853) (lf 1062971565098647632) (lf 16980549853) (lf 16980549853))) (node (node (lf 55528894275619) (lf 963877534721294388) (lf 55528894275619) (lf 55528894275619)) (node (lf 9371810785588751483038) (lf 8855392014166615818286) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604257418382426148) (lf 1062930883167813646) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490077))))) (node (node (node (node (node (lf 286727) (lf 3227941) (lf 286727) (lf 286727)) (node (lf 55528894275589) (lf 1035935128759353396) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953575585) (lf 9298185929530488422446) (lf 12953575585) (lf 12953575585)) (node (lf 15369789605) (lf 84666958954510) (lf 15369789605) (lf 15369789605))) (node (node (lf 918828892453707914) (lf 3178845) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288702989) (lf 1135024766928781398) (lf 3288702989) (lf 3288702989)) (node (lf 6241755205) (lf 12013461584) (lf 6241755205) (lf 6241755205)) (node (lf 110016824881924623227781164) (lf 738671707312914452) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1253401) (lf 1080971123154092056) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 7379481341585722294300) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839167513) (lf 1112485875721568288) (lf 5839167513) (lf 5839167513)) (node (lf 1859795) (lf 1062937480238071840) (lf 1859795) (lf 1859795))) (node (node (lf 52229017165851) (lf 878307491728326696) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 7822320299542938452008) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 6051225687487578062860) (lf 1826911) (lf 1826911)) (lf 115457101795695841518534718))) (node (node (node (lf 1597579) (lf 3178801) (lf 1597579) (lf 1597579)) (node (lf 3154452519) (lf 1116994971498381370) (lf 3154452519) (lf 3154452519)) (node (lf 97926681079912863791333380) (lf 9371954901322555981888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16711999717) (lf 792723697592205326) (lf 16711999717) (lf 16711999717))) (node (node (lf 5436219425) (lf 3359079) (lf 5436219425) (lf 5436219425)) (node (lf 11611185293) (lf 1080989267981631588) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 98415686582284) (lf 5302181903) (lf 5302181903)) (node (lf 62129856897071) (lf 1071938082557263892) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 50031738740763) (lf 900805696709787676) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532083) (lf 9298059818845317169180) (lf 1532083) (lf 1532083)) (node (lf 12691900407449786155080) (lf 891811144321777712) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 16712114405) (lf 891802891542118436) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140627843104918) (lf 783720902490964012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980123835) (lf 8264925065921484406828) (lf 16980123835) (lf 16980123835)) (node (lf 9371954918371161194654) (lf 738667309266403340) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8523620417))) (node (node (node (lf 11074117765) (lf 3506491) (lf 11074117765) (lf 11074117765)) (node (lf 10920724719606218145828) (lf 1116999922857476160) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120453701) (lf 9371954905720602493000) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081577) (lf 5369266190) (lf 16712081577) (lf 16712081577))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465417232550) (lf 1144046259834699888) (lf 104465417232550) (lf 104465417232550)) (node (lf 6107603027) (lf 4563820558) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762365821102) (lf 8781442897289941483546) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129237069845) (lf 878294296917508126) (lf 51129237069845) (lf 51129237069845)) (node (lf 319511) (lf 9371954881531346681884) (lf 319511) (lf 319511)) (node (lf 14967070931) (lf 135802974240838) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 8191246178216592326704) (lf 2023655) (lf 2023655))) (node (node (lf 6509830169) (lf 1116987274916986924) (lf 6509830169) (lf 6509830169)) (node (lf 16979959965) (lf 7896161321232462676012) (lf 16979959965) (lf 16979959965)) (node (lf 794717) (lf 990868890010025996) (lf 794717) (lf 794717)) (lf 3318163))) (node (node (node (lf 109961364422788) (lf 3211591) (lf 109961364422788) (lf 109961364422788)) (node (lf 12416524453) (lf 963886881576763476) (lf 12416524453) (lf 12416524453)) (node (lf 1679499) (lf 9298167937122211463254) (lf 1679499) (lf 1679499)) (node (lf 16040943843) (lf 1062971565098647566) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230218758660702340) (lf 125353654517827) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7583703087) (lf 7379454319987958022172) (lf 7583703087) (lf 7583703087)) (node (lf 134154714497172) (lf 98416223354900) (lf 134154714497172) (lf 134154714497172)) (node (lf 132507192107185) (lf 792721499911225376) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537361549) (lf 1026907585788018718) (lf 10537361549) (lf 10537361549)) (node (lf 9076653869361316282518) (lf 9371846796239801221150) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121517887267174711324) (lf 990868890009583628) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9372081034554964132026) (lf 130849266335812) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1008911880453062808) (lf 1035935128356700206) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341855) (lf 9372026947921477763116) (lf 8523341855) (lf 8523341855)) (node (lf 6913040483) (lf 8781650055176219508748) (lf 6913040483) (lf 6913040483)) (lf 3178773)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408169) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 1135014320561684532) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953460897) (lf 9371846811632964010042) (lf 12953460897) (lf 12953460897)) (node (lf 1099008066820260004) (lf 999883785980035086) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3154370575) (lf 3293533) (lf 3154370575) (lf 3154370575)) (node (lf 7315234829) (lf 1035951072684589152) (lf 7315234829) (lf 7315234829)) (node (lf 6241755149) (lf 1112470481216372748) (lf 6241755149) (lf 6241755149)) (node (lf 132507057823949) (lf 8707601874500905631764) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10268893333) (lf 1144021517937393688) (lf 10268893333) (lf 10268893333)) (node (lf 132504104607917) (lf 9297942725255005323292) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120885321) (lf 135800424103968) (lf 8120885321) (lf 8120885321)) (node (lf 2007157) (lf 8781641058972081029152) (lf 2007157) (lf 2007157))) (node (node (lf 86440483642843358226989070) (lf 963877533915988008) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16711622825) (lf 8412670153098246389800) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 8117261023746805940236) (lf 69825364418591) (lf 69825364418591)) (lf 1148555360443678910))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 1144021520219095098) (lf 11342766243) (lf 11342766243)) (node (lf 56630151028807) (lf 9298276011418640646208) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175128777) (lf 990882084149297166) (lf 16175128777) (lf 16175128777))) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (node (lf 1062946280693858444) (lf 1135032463510175844) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 1112511163147206668) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 720660607338283034) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10404369013426366930962) (lf 963877533110681628) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11363716797751741530148) (lf 8855392004271011168284) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376104027) (lf 999897535378866224) (lf 6376104027) (lf 6376104027)) (node (lf 16980549845) (lf 1062939679261327396) (lf 16980549845) (lf 16980549845))) (node (node (lf 1318945) (lf 837764098019508268) (lf 1318945) (lf 1318945)) (node (lf 12550774941) (lf 9371729710346070769708) (lf 12550774941) (lf 12550774941)) (node (lf 1843297) (lf 8191093036038052151308) (lf 1843297) (lf 1843297)) (lf 8389533793))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 1333096279248805926) (lf 1144021520621748288) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1646791) (lf 9372062992111659581512) (lf 1646791) (lf 1646791)) (node (lf 1117024664420122792) (lf 130849266237454) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 83418980840614172431630340) (lf 3539315) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1071961176731410598) (lf 1144050657881211000) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 108863664209934) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 891797393983979546) (lf 7584211053) (lf 7584211053))) (node (node (lf 51129505521677) (lf 878297595452440606) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515687) (lf 9372026939125384740892) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 135805524607056) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 1062946276331094064) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954589) (lf 1144021519279570988) (lf 123705863954589) (lf 123705863954589)) (node (lf 1135012671697289372) (lf 9298113870836938735660) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 6510321697) (lf 891789697402585100) (lf 6510321697) (lf 6510321697)) (lf 3383707))) (node (node (node (lf 109962438312068) (lf 3162443) (lf 109962438312068) (lf 109962438312068)) (node (lf 1515689) (lf 1026937276360065108) (lf 1515689) (lf 1515689)) (node (lf 1695883) (lf 9298185957018279116896) (lf 1695883) (lf 1695883)) (node (lf 68726792478821) (lf 693635711039127572) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 2080579607) (lf 878294296514854936) (lf 2080579607) (lf 2080579607)) (node (lf 4362477613) (lf 6420241642551826022428) (lf 4362477613) (lf 4362477613)) (node (lf 6376054855) (lf 1112518860265586708) (lf 6376054855) (lf 6376054855)) (node (lf 958563) (lf 8707655924293503942688) (lf 958563) (lf 958563))) (node (node (lf 10805813397) (lf 1116979578335592478) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 6420241649148895789096) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 5682263784414951669772) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389501021) (lf 999907975236288582) (lf 8389501021) (lf 8389501021))) (node (node (lf 15235063971) (lf 1116999921649516590) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 7822230230848925761582) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 738671705165299726) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 900827140340645946) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 9371846814931498893376) (lf 565315) (lf 565315)) (node (lf 13208400238163494748198) (lf 792721498568917006) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288457229) (lf 3277151) (lf 3288457229) (lf 3288457229)) (node (lf 59926403915789) (lf 1117015865977405536) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 806234502648332300) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007368016167116) (lf 81369229721620) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12416458905) (lf 878294296783290396) (lf 12416458905) (lf 12416458905)) (node (lf 1080961229026328744) (lf 9297969746852769595420) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510256153) (lf 1062947929088426016) (lf 6510256153) (lf 6510256153)) (node (lf 8121131061) (lf 8707655926492527198244) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014166282395) (lf 1026927928699289640) (lf 105014166282395) (lf 105014166282395)) (node (lf 11585104751532957909018) (lf 8265105207707556298792) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424395685918) (lf 720652910756888588) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8523849841))) (node (node (node (lf 4630618117) (lf 3408183) (lf 4630618117) (lf 4630618117)) (node (lf 11745419427) (lf 1008911878976176192) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 8265096218100487585864) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503794345) (lf 96761587040270) (lf 15503794345) (lf 15503794345))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 1117019164512288870) (lf 7449485359) (lf 7449485359)) (node (lf 7583965263) (lf 1112519959240359948) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058031) (lf 8707583863400931000346) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043618172539944263818) (lf 1026927927893983260) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622757) (lf 8265105201110486532124) (lf 12416622757) (lf 12416622757)) (node (lf 6376087635) (lf 108863664209988) (lf 6376087635) (lf 6376087635)) (node (lf 16443416757) (lf 8781650068370359042084) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749209) (lf 954870334929666092) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953493661) (lf 9297996777246626889772) (lf 12953493661) (lf 12953493661)) (node (lf 53332690051105) (lf 7305703363693911605260) (lf 53332690051105) (lf 53332690051105)) (lf 8121098305))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 11342766245) (lf 1026930675532202056) (lf 11342766245) (lf 11342766245)) (node (lf 745551) (lf 8412724220483030745172) (lf 745551) (lf 745551)) (node (lf 1117024664285675688) (lf 1062958370958917646) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622125) (lf 6420178589958019465240) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241820693) (lf 120958292295694) (lf 6241820693) (lf 6241820693)) (node (lf 7584210993) (lf 1071941381092147226) (lf 7584210993) (lf 7584210993))) (node (node (lf 10478164982626875817996) (lf 878304192522305566) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1466535) (lf 6346436652957855711262) (lf 1466535) (lf 1466535)) (node (lf 68725987057749) (lf 666609712007069708) (lf 68725987057749) (lf 68725987057749)) (node (lf 8255135803) (lf 8707863098672456384560) (lf 8255135803) (lf 8255135803))) (node (node (lf 106113677893785) (lf 878304193596047406) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 9150548925446248644652) (lf 4362592315) (lf 4362592315)) (node (lf 6510223393) (lf 990868890010124300) (lf 6510223393) (lf 6510223393)) (lf 3260685))) (node (node (node (lf 1946263557) (lf 3342667) (lf 1946263557) (lf 1946263557)) (node (lf 7181131823) (lf 1135023663659057236) (lf 7181131823) (lf 7181131823)) (node (lf 1794187) (lf 9298276029010826690656) (lf 1794187) (lf 1794187)) (node (lf 68726792429645) (lf 6051252713483388846100) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10671562903) (lf 878304192119652376) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446953) (lf 7895981168451274506268) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568553951430) (lf 98416626008090) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056437) (lf 990879885126303776) (lf 2056437) (lf 2056437))) (node (node (lf 14832378013) (lf 1144001176099864606) (lf 14832378013) (lf 14832378013)) (node (lf 8120705081) (lf 8855211866882985787432) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 666609715228344332) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599005) (lf 999920069864292432) (lf 16980599005) (lf 16980599005))) (node (node (lf 29139809902627) (lf 878307492533633076) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819226783) (lf 9371846805035894243374) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918501) (lf 81369229328398) (lf 64328745918501) (lf 64328745918501)) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1008913531397734458) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1859779) (lf 9298113881832055013440) (lf 1859779) (lf 1859779)) (node (lf 16040911015) (lf 990879885126008846) (lf 16040911015) (lf 16040911015))) (node (node (lf 5436219407) (lf 3375461) (lf 5436219407) (lf 5436219407)) (node (lf 130304007577765) (lf 1144037463741677664) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 98415686483980) (lf 7449747535) (lf 7449747535)) (node (lf 9298226494919463764140) (lf 8117459186528457113620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 32437673631771) (lf 878300893853155356) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 7822284264148849655836) (lf 1466419) (lf 1466419)) (node (lf 8120967241) (lf 98417297195044) (lf 8120967241) (lf 8120967241)) (node (lf 7852564565) (lf 990882084149559332) (lf 7852564565) (lf 7852564565))) (node (node (lf 122606218076311) (lf 1116985075893731368) (lf 122606218076311) (lf 122606218076311)) (node (lf 1126004372998078618) (lf 9371954888128416448552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 8191075021639542636556) (lf 140202833862815) (lf 140202833862815)) (lf 8523817057))) (node (node (node (lf 1155205) (lf 3522871) (lf 1155205) (lf 1155205)) (node (lf 15503515783) (lf 1035935129564659776) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 9371900862525073948744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983305) (lf 999895880608120846) (lf 16711983305) (lf 16711983305))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 7449468943) (lf 1117024662070427760) (lf 7449468943) (lf 7449468943)) (node (lf 7584096337) (lf 98417296834574) (lf 7584096337) (lf 7584096337)) (node (lf 140203773452463) (lf 792718201376342042) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236565) (lf 1116999920441557020) (lf 18143888236565) (lf 18143888236565)) (node (lf 16443154597) (lf 8412724189696705167388) (lf 16443154597) (lf 16443154597)) (node (lf 14967087323) (lf 129754385449028) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 999895880608284720) (lf 974951) (lf 974951))) (node (node (lf 35736342732825) (lf 1026915282369413164) (lf 35736342732825) (lf 35736342732825)) (node (lf 16980123805) (lf 8265042159511796252716) (lf 16980123805) (lf 16980123805)) (node (lf 6510338129) (lf 8707655913298387664908) (lf 6510338129) (lf 6510338129)) (lf 3162371))) (node (node (node (lf 11342651525) (lf 3260741) (lf 11342651525) (lf 11342651525)) (node (lf 101716705222821) (lf 1080973874818842696) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695949) (lf 9371954912317672259668) (lf 1695949) (lf 1695949)) (node (lf 909419) (lf 129749620490254) (lf 909419) (lf 909419))) (node (node (lf 117110136348821) (lf 3539325) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719401) (lf 8264852999531353325596) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206549) (lf 130853897093134) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 738678305187987488) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 121506840682651) (lf 954870333990141982) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023615) (lf 8412490003615593103390) (lf 2023615) (lf 2023615)) (node (lf 105181121531399715726983244) (lf 792710503452491788) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980598971) (lf 1062958370958917700) (lf 16980598971) (lf 16980598971))) (node (node (lf 864779649745649816) (lf 1008901983371526190) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4228341807) (lf 9371954890327439704108) (lf 4228341807) (lf 4228341807)) (node (lf 123709958095008) (lf 8191345237617185357836) (lf 123709958095008) (lf 123709958095008)) (lf 3211535))) (node (node (node (lf 9887797121271134789636) (lf 3211609) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1342130966965354530) (lf 1026938372113596502) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436448837) (lf 9298276037806919712880) (lf 5436448837) (lf 5436448837)) (node (lf 110016824881924623630630956) (lf 720657309608706068) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14429642899) (lf 1008889888743620632) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 8855211860285916020764) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 1112511164086730778) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 8117459193125526880288) (lf 2023635) (lf 2023635))) (node (node (lf 14832345229) (lf 783718703467708456) (lf 14832345229) (lf 14832345229)) (node (lf 12953526453) (lf 8264925063722461151272) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344028) (lf 8191020978444014092300) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980484317) (lf 1071978764487606352) (lf 16980484317) (lf 16980484317))) (node (node (lf 29140078370853) (lf 1008905281906409524) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 9298113871936450363438) (lf 1581121) (lf 1581121)) (node (lf 13134568224772871192612) (lf 1071938082556772366) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359007))))) (node (node (node (node (node (lf 548871) (lf 3309861) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1080971125033140276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691323553) (lf 9371846808334429126708) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443613413) (lf 891797393312530446) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980775231620) (lf 3195229) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7315267629) (lf 1144031966183538774) (lf 7315267629) (lf 7315267629)) (node (lf 7315497029) (lf 98415686041612) (lf 7315497029) (lf 7315497029)) (node (lf 139104396091627) (lf 738671708118220820) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2214797333) (lf 1116999920173121560) (lf 2214797333) (lf 2214797333)) (node (lf 132504104607919) (lf 7822203199355556839452) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272585) (lf 98417028661280) (lf 6510272585) (lf 6510272585)) (node (lf 1859763) (lf 1071944679627030560) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165839) (lf 900827139132686376) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526425) (lf 9371846801737359360040) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 6493947545257412608012) (lf 69825498701911) (lf 69825498701911)) (lf 140204578824415))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 6912548903) (lf 1116999922454822970) (lf 6912548903) (lf 6912548903)) (node (lf 97926681115941660810297348) (lf 9150666030031676768320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023753) (lf 90164517175310) (lf 15504023753) (lf 15504023753))) (node (node (lf 1225005489071439884) (lf 3408231) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 15906218149) (lf 1117018061242564708) (lf 15906218149) (lf 15906218149)) (node (lf 7449862223) (lf 76973800554508) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574767) (lf 8707854076080038838292) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 50031738707987) (lf 900827138327379996) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466531) (lf 9371846795140289593372) (lf 1466531) (lf 1466531)) (node (lf 12691792315561036808216) (lf 98418102501424) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 16712114389) (lf 8781541981979301953572) (lf 16712114389) (lf 16712114389))) (node (node (lf 999903581619609754) (lf 878297596391964716) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12550840493) (lf 8412499018511429255212) (lf 12550840493) (lf 12550840493)) (node (lf 9371954918371161129118) (lf 7305649320498383061004) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8389599345))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 10920724719606218145828) (lf 1135012668542779456) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 4899528773) (lf 9371972920119112007752) (lf 4899528773) (lf 4899528773)) (node (lf 16174882985) (lf 120952453627918) (lf 16174882985) (lf 16174882985))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176731410598) (lf 1135043454868357240) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 12013043726) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762097385646) (lf 84667764604954) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51129237069837) (lf 774706006654812190) (lf 51129237069837) (lf 51129237069837)) (node (lf 93696104730989123072213014) (lf 9298185919634883772444) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 120958292295760) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 8707755012281399296048) (lf 2023639) (lf 2023639))) (node (node (lf 6510092321) (lf 1116999921515298860) (lf 6510092321) (lf 6510092321)) (node (lf 864793395117523100) (lf 8265096202707324796972) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 6510321697) (lf 999876089398984716) (lf 6510321697) (lf 6510321697)) (lf 3326211))) (node (node (node (lf 109962438164612) (lf 3227975) (lf 109962438164612) (lf 109962438164612)) (node (lf 1384613) (lf 1008922874092453972) (lf 1384613) (lf 1384613)) (node (lf 1695939) (lf 8855464093750886432854) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 1071986461069115406) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230220957683957892) (lf 878287699444989976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 7822176177757792567324) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364884) (lf 135799618699284) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194289) (lf 7305703374689027883040) (lf 16175194289) (lf 16175194289))) (node (node (lf 121506572230797) (lf 1026927928028200990) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515577) (lf 8265096195010743402526) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715324264476) (lf 999876089398542348) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2072701) (lf 1062970465587003460) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1080959577409585198) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 9298276000423524368428) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 8781713105571002810380) (lf 15504023779) (lf 15504023779)) (lf 3227925)))) (node (node (node (node (lf 1106053) (lf 3424553) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 1144021519816441908) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288670369) (lf 8265096210403906191418) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 1062934181702746126) (lf 1892455) (lf 1892455))) (node (node (lf 5301854223) (lf 3342685) (lf 5301854223) (lf 5301854223)) (node (lf 26941055082509) (lf 1080987065200279648) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315496973) (lf 1112473779751305228) (lf 7315496973) (lf 7315496973)) (node (lf 132507057823917) (lf 792714902841458708) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10805780631) (lf 711654512359882780) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607913) (lf 9371729701549977747484) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839069209) (lf 990890335050367008) (lf 5839069209) (lf 5839069209)) (node (lf 8389599349) (lf 792723698934480932) (lf 8389599349) (lf 8389599349))) (node (node (lf 86441664369572614550798358) (lf 1008898684836642856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711622809) (lf 8855392010868080934952) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 8707556834106585333772) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1148555360443547838))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 900827140743299136) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 9372062987713613070400) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128745) (lf 999889283538255886) (lf 16175128745) (lf 16175128745))) (node (node (lf 1812111379) (lf 3195245) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 1144039659006836836) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1062947927746248716) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567638062) (lf 7305631313796454940698) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 102815008792731) (lf 1008892087766876188) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363716797751741530132) (lf 9150539909450900865052) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6241869907) (lf 1112511165563125808) (lf 6241869907) (lf 6241869907)) (node (lf 16980549813) (lf 1071946878650286116) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022470681) (lf 878304193461829676) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980074669) (lf 7822257251347178405932) (lf 16980074669) (lf 16980074669)) (node (lf 6510338141) (lf 8707601870102859120652) (lf 6510338141) (lf 6510338141)) (lf 8389533761))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 1333096279248805924) (lf 954873085252239432) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 647245) (lf 9372081006510169096264) (lf 647245) (lf 647245)) (node (lf 1080990369708572840) (lf 108857020432398) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130854635823270) (lf 1144052853146370172) (lf 130854635823270) (lf 130854635823270)) (node (lf 8043744303020015894674) (lf 135802974158862) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946257) (lf 990876586591518746) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51129237020685) (lf 810734803673841694) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515671) (lf 9298275991627431346204) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 130853897093200) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 1071953475720052784) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910169) (lf 810743599766863918) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135009372759752860) (lf 9371900847131911159852) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 794705) (lf 8117459182130410602508) (lf 794705) (lf 794705)) (lf 3178765))) (node (node (node (lf 1155211) (lf 3195211) (lf 1155211) (lf 1155211)) (node (lf 3959808045) (lf 1035944475614822484) (lf 3959808045) (lf 3959808045)) (node (lf 1794243) (lf 9150666047623862812768) (lf 1794243) (lf 1794243)) (node (lf 68727060930661) (lf 7305604288900155785236) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5838675991) (lf 878296495538143256) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446957) (lf 6862963500321660567580) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839052823) (lf 806232304564568090) (lf 5839052823) (lf 5839052823)) (node (lf 1007715) (lf 8781442900588476366880) (lf 1007715) (lf 1007715))) (node (node (lf 121506840682645) (lf 1116999920575774750) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639541) (lf 7822194198753371848744) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 5903624713299868942348) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366109) (lf 1062958370958999622) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15235080355) (lf 1135002772938129454) (lf 15235080355) (lf 15235080355)) (node (lf 12819325103) (lf 8412526041208705155118) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 792714901499052046) (lf 1876069) (lf 1876069)) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 954870335869190202) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 16040911075) (lf 87965493886990) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435940877) (lf 3318163) (lf 5435940877) (lf 5435940877)) (node (lf 11068532859376786243596) (lf 1135030260728823904) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 129757137707148) (lf 1112479277309526028) (lf 129757137707148) (lf 129757137707148)) (node (lf 9298240007368016167084) (lf 990873288056537108) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 828750302635278484) (lf 878296495806578716) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080969475564880044) (lf 9150422815860589019164) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8120868937) (lf 806241101328810020) (lf 8120868937) (lf 8120868937)) (node (lf 8389566565) (lf 8781442902787499622436) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326811) (lf 1035935127954047016) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 9150548923247225389096) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862871) (lf 7305631306099873546252) (lf 140202833862871) (lf 140202833862871)) (lf 8523849825))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 1008913531800387648) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 8855392028460266979400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081637) (lf 891809487940616206) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403111059) (lf 3342701) (lf 10403111059) (lf 10403111059)) (node (lf 26941189316623) (lf 1135033563021803622) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965261) (lf 98416222961678) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 8781370839695903424538) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618171440365453450) (lf 1080949681804935196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622741) (lf 8855401011470265925660) (lf 12416622741) (lf 12416622741)) (node (lf 8255168603) (lf 135802974158916) (lf 8255168603) (lf 8255168603)) (node (lf 9298276040562678857908) (lf 891809487940780080) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53328528793625) (lf 963877534184423468) (lf 53328528793625) (lf 53328528793625)) (node (lf 16980123829) (lf 9371783753541599313964) (lf 16980123829) (lf 16980123829)) (node (lf 6510338129) (lf 792710505600253964) (lf 6510338129) (lf 6510338129)) (lf 8120967233))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 11879653543) (lf 1026930679290298440) (lf 11879653543) (lf 11879653543)) (node (lf 876623) (lf 8855446078252865290324) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 1071965570347876366) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3375485) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719405) (lf 9371846792941266337816) (lf 3288719405) (lf 3288719405)) (node (lf 5704818709) (lf 135804584968206) (lf 5704818709) (lf 5704818709)) (node (lf 62129856716849) (lf 8191345245313766752282) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223397525) (lf 864777999202385950) (lf 88521223397525) (lf 88521223397525)) (node (lf 1466519) (lf 7822194193255813709854) (lf 1466519) (lf 1466519)) (node (lf 53332555767837) (lf 693631310173945868) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 8781713125362212110384) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863938201) (lf 878307492130979886) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592303) (lf 9298122878036193493036) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212065) (lf 999876089399083020) (lf 123710025212065) (lf 123710025212065)) (lf 3293453))) (node (node (node (lf 3020005381) (lf 3178833) (lf 3020005381) (lf 3020005381)) (node (lf 1342104577880981538) (lf 1135023667417153620) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1925259) (lf 9372063005305799114848) (lf 1925259) (lf 1925259)) (node (lf 68726792429613) (lf 6493974571253223391252) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10268893319) (lf 878307490654584856) (lf 10268893319) (lf 10268893319)) (node (lf 7583703081) (lf 8264916049926136627228) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553951382) (lf 135800021352474) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007251) (lf 1062937480237973536) (lf 2007251) (lf 2007251))) (node (node (lf 10537312397) (lf 1144021518340046878) (lf 10537312397) (lf 10537312397)) (node (lf 3825541145) (lf 9150359772062875484200) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 7305577262904345001996) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527069) (lf 1062970465587003472) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528088969251) (lf 900827139937992756) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325167) (lf 8265096203806836424750) (lf 17114325167) (lf 17114325167)) (node (lf 59930162274341) (lf 990873288056143886) (lf 59930162274341) (lf 59930162274341)) (lf 3326235)))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1026922978950807610) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 8855446067257749012544) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 999887084514967566) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288604685) (lf 3391845) (lf 3288604685) (lf 3288604685)) (node (lf 11879686285) (lf 1035953267949748324) (lf 11879686285) (lf 11879686285)) (node (lf 5436465167) (lf 135799081828364) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007367613317292) (lf 990873288056635412) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 32437539397651) (lf 878304192388087836) (lf 32437539397651) (lf 32437539397651)) (node (lf 434227) (lf 8265006121918684200988) (lf 434227) (lf 434227)) (node (lf 6510157849) (lf 135800692539428) (lf 6510157849) (lf 6510157849)) (node (lf 7852564533) (lf 999889283538518052) (lf 7852564533) (lf 7852564533))) (node (node (lf 122608365592731) (lf 1116999921246863400) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953542837) (lf 8855464068462118993960) (lf 12953542837) (lf 12953542837)) (node (lf 140202699579551) (lf 8707583855704349605900) (lf 140202699579551) (lf 140202699579551)) (lf 8523817025))) (node (node (node (lf 1220741) (lf 3359035) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 1080969473014235200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 8855401035659521736776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711983273) (lf 1062946276330831886) (lf 16711983273) (lf 16711983273))) (node (node (lf 29139004465171) (lf 3309935) (lf 29139004465171) (lf 29139004465171)) (node (lf 91277957943850287122137102) (lf 1135039056821846128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901350691461298487368) (lf 135800692178958) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762366017742) (lf 792718202181648410) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 18143888236557) (lf 1134992877333479452) (lf 18143888236557) (lf 18143888236557)) (node (lf 16443154581) (lf 8855446047466539712540) (lf 16443154581) (lf 16443154581)) (node (lf 14832853203) (lf 130853897093188) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 1062946276330995760) (lf 974935) (lf 974935))) (node (node (lf 4362346525) (lf 1026927928967725100) (lf 4362346525) (lf 4362346525)) (node (lf 12148121757) (lf 8412616112101741101100) (lf 12148121757) (lf 12148121757)) (node (lf 53332689952801) (lf 8781442889593360089100) (lf 53332689952801) (lf 53332689952801)) (lf 3195139))) (node (node (node (lf 13490135173) (lf 3293509) (lf 13490135173) (lf 13490135173)) (node (lf 11879653541) (lf 1117002671837872200) (lf 11879653541) (lf 11879653541)) (node (lf 1679555) (lf 8855464092651374805076) (lf 1679555) (lf 1679555)) (node (lf 16040960235) (lf 130849266335758) (lf 16040960235) (lf 16040960235))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 9371657643955939688476) (lf 62125695688745) (lf 62125695688745)) (node (lf 134155184283858) (lf 806232304161914900) (lf 134155184283858) (lf 134155184283858)) (node (lf 7583965233) (lf 8117306070738196004896) (lf 7583965233) (lf 7583965233))) (node (node (lf 86322065875085) (lf 963877533244899358) (lf 86322065875085) (lf 86322065875085)) (node (lf 1368215) (lf 9150359766565317345310) (lf 1368215) (lf 1368215)) (node (lf 105180088500219139439820828) (lf 76970377461772) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17114816747) (lf 120952453726276) (lf 17114816747) (lf 17114816747))) (node (node (lf 1008894837821505688) (lf 1008913530592428078) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228341791) (lf 8855464070661142249516) (lf 4228341791) (lf 4228341791)) (node (lf 15101313184) (lf 8707854071681992327180) (lf 15101313184) (lf 15101313184)) (lf 3375377))) (node (node (node (lf 774704907278172292) (lf 3227993) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1342130966965370914) (lf 1026938375871692886) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6241787981) (lf 9372063014101892137072) (lf 6241787981) (lf 6241787981)) (node (lf 110016382146554406048989228) (lf 8117288049742616723476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671546503) (lf 1008913529116033048) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783085) (lf 9150359765465805717532) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272597) (lf 806234503990509600) (lf 6510272597) (lf 6510272597)) (node (lf 2056419) (lf 8707755003485306273824) (lf 2056419) (lf 2056419))) (node (node (lf 1302559) (lf 878297596123529256) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 9150368779262130241576) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811278492) (lf 8707529812508821061644) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1139548161054703836) (lf 1071986461069115472) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 55528357437477) (lf 1008913530995081268) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362477601) (lf 8855446057362144362542) (lf 4362477601) (lf 4362477601)) (node (lf 13134604253569890156580) (lf 720660604922314766) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440927))))))
set_option maxRecDepth 524288 in
private def p35170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40378011003223f40ec81db03a601940318649206a243c7018d5d1232004401080790286412c06f839f0766251c08e89ac923324ec3238936921f40d40ec81d3121e076c038806f0022008448c8d871296037c82581451b72175c6dd818b11d3253c474494b873e0ecc4a3808d023a274a4a3c953129524660e981db03b201c40088021012e01e475f8143028e412c7a480df0bae0ecc7a5818b128d23f6839907708ea119447e874112c215fc48c811120961d2c39389ef13d641ea48cc011003224624f7c06f1b6e36e46d985c909b2299a4f5c071012e3afc7a48f3902861364494496191fa41dc008801903aa246603289098c92018a47ed07708ea11944f58a9b151e20c480a88fd145227bc13789c907720ecc2bf8909039e25c448c808d20f52426505893f0022008448480df157523f64f58a9b151e40544189077002200843d48a1b20ae0ee41d9902113fa25840e780df11fa2aee060904a93d711d4232806f158e2a4c3cb87ad15962aec4189015144a27ac83e857f2042156471d8db913bb025c7a4496180e21ea454d89611062405450d89dd023a0234701507d877209bc4e25021a04224ea83dc0711c0638ec0a385c5125d24660378d5d00e2361c23a846d12e2062c0468dbb13de406c2d3490f921e023448c507980e201bc7018d87012e3afa83bd0631c2a01bc6c99075812e3ba2839c01100320e1c1c2806292a7251c1378952a0e311d423685a720d61682837c8d5115d3ece3a08fb2a0db0e3c7d9506b80e20fac08081a0a0d30fb42084395864204741ca506786420e52832c071069e0d2c0d0497587aa0f6c4a9883112e9237e47088dea0c701bc82f90619aba028471c505f8126026c6db505d8c86019a521ca351485416e29c818b025141661ad8410a0af277413789b890b3235442c505582523e543e75053898e13e2828c7d910922182415c8d11055413e062832e907f238441f504d87ea0b12825c06f209337bc74880971ae5411e70b9045812e3bca821c1471cd941064268400a07f01e408e8d6ca06b0fa481a503d9cf235d409f8e6ca077180c3855039878a1a6281bc7430b2e1e3c1ad84fca06b08bc18182c4a06701bc6ec82891e5940c636f86db0daa3dfa817cabb15961e84549502d8e561a2c3bf502b87ee1adc11782cea0330fdc3614ac3a0321ecc3ce8ac2a0530f5c2004fa3868e3e8c4055021925e1ea449f483187e640823e5c7cb10610cbe18f832ea04f1d0c3ab878a9fe7365c6ca84451b312afe05e807100de3fcc038806f029204f40a58d8c929f03044a74a3f957e1eac3d38a3e957f2afc3da8a4690232314408502580e2408e2ce81a2a04301c480fc3250ec60e7249bc93f0f4e24da80ec0c70aae04747394a9ba03a2a6c3c98a96a03b1ea43ce8acea0370c1c80a4a8fa0362a3c3d48abea0371e9c3d98a96a0332a3c3cd8a9aa02f023427450158d6e0b224fec9fd0f52282a51ad015152e1eac51a50158f521edc523501393721ea44e4501181ea069e1f581a08347068c1ad81a6a01f025c73e4ff39fe6053c806c1451b05402e37f877e918f0fe44634ff380e201bc6cd8e7f02863aca463c07102023fca454c8c511511f363e688c70de14026426882991b220a2803c7630f1d20ce3e68833068d4016200824d109e203e468880e914b23844525003829a39a2800c61d06c93ffe3998fee9ffb212c2004ffb8e860fdc3c787910e063fe616083649fef3fdc3d7879514953fde52387a3159d3fd608183648fdf051c09f8e7e8f931f243f74ff38b3e06aa7f8c3250e861d8c38549a9935207fc0fe8a00935326f410089a89fdf0c8c1a04fed8046004410e83c104353fae79f876d1e753f960378fe51fd30a241458dbc9fcf2b1c565879914853f960378fe39e2a0a346d14fe18f622b1a7efc3b304393f7645288e110153f6e247828d1fb3196c34042cb8eae1e32164c2c906b20b2a7ebc16f03c93f567e880c89fa707ac11f4fd190ba1fa645e87e8933b150c099498f8e8e03e426384f69313263c4ce8513131131fe26984d71bed31f66128c730f6a31da613cc2718fa1e6463f4fcf87da1e3a7e6c16b1f9701bc0218080973301bc1548495008a020a5cbc8b110b7233c42d487d8926010c0bc80809047216446a887c89d30afc1a3882311a220da21ec4190879138627086f709d12e5637a870109bd2e4614d80829713036c27244ff97122e5c5cc84ff17212e265c48b950a062e2a5c4c5090a262e227e4c8d310293f1e20a87cf10ae108c268807d027616027e2c5631f871f547e0c8bd11153efe20a85f70849206e20a84870bee00ec21247c58f8a206a7dec11101bd3eee01d8415084a08247dcc85f100f225c403481791aa205a7c8cf91102d3ede2a484789f6b197415a82789f671c8c3a54fb1803a00547d7c26b00cd3eb646c88c890c7234c4314fab803a00540334fa98da219fa7d3c65b0cfd3e961a388271f4723844194fa187d20b3a7cfc25f00cd3e7640a88d30f9d3e6e13380669f330fe43ab8f8c8fb7234c3ed4f97821e0d927cac8d30fe13e4e3f98f9191aa1f727c7c8b5112e1f5a402c8cf10093e363a1859d0f1d3e2e3a186bd1f1308ec3104f878bca17ea7c2c369063e080c1964f8381f213da12cc26904b20d92634c73d0e7e31a25f9c3d507ae2fca7c0c5e50c25) (ReplayFast.packedGroup 6 0x3e4c048509f80aa00b284ec48b0eda1b6c340509b8cb607a484cc7c710e9425e41c88aca0a7414c13c508fa116018a82ac67f172e290a829c81d10e917b60f685ec9f8f055c46c4f818886019a5c8c26b06312e2615e82789527134c211412b8a6604aa547c14f006201f2469c15711a5290e26c842892af043c12c494b9f2a14cc094800b107121ae44b886a91c3010412f806291b302cc09948d5880e423a30bc11120a5181629c88c88bdb181430b85ec91a702cc07048d18c3a08fa467c65b056609ea30dc61b08792336130831a919712247e348c980624152462c03f12ad22f62588a4291731cf44a547ef82861fba450c7351711226e0378b9090df1cf47c046158e7a1852309c73d0c25108e20a8422884f10542134429882a10a2210c4150841109620a84248f0b1cec3c24433882e10ca21bc417086d0cce18f8332865b0c7c1964331863e0cc221ac417086921565498499151d211e42a884690272154409484991a221ba41ac8d110691f1e42487c6903b212440e4809909220223fbc8490fed1fae42487ea90db2354436400d91aa00323fdc89b0ff5227e46288a0903f231440f47e3918a1f8a448c8d91191220e46c889e9083236442047f991b21fe2410c8e110411ff647087fc910322f444047c1919e1f0243fc8cf10fd219e46788669073234c41c47bd91a61ef2439c8d3117121c646988908de32334378486f91961bc229dc8830a75116e438845a90db21bc22d483b90e6116a41cc86d08b50d1e41d8346906f20e41a34835906e0d1a3dfc835068d00363df800c8f8f1f1c00647c38f8600323e0c7c100191ef63de800ca0fb01c40d1506d8e8241b23a5c4cd0e950b2e3a182ca9f9f1d0c7e7499d80e2267209ac071026904c60388130826f01c409b413980e204e2220c41908811e2e3a1878a873b0c941ce478d8e861e32099c0710265133e20d84ce810b01bc042408780de021a03fc06f00fd1e463a1879081770ca405d4f898e8a3e22310c7450c413e1638f8f84887f106421f443b883210ea2f6c41d0bd907c619381f0810701bc041408180de02027c1c7471f0513d63a384f489fb1d1c27e44f78e8e13da27dc74709f525d61ec897498d31ce46344895917a225282ac143015e415403e45418a8241f284ac4ed08b610d443788d510c922fe22e84690af5225e44b88bea127196c146878ea1231e0c357508982224222847c40f21170144845508d880e0b0c18c508b80a60d92844d08301c1421e32c86aea10b12c429e85d70b45420e00d80629fbb3f741235081972e19fa0b9c06f092605cc01e808080db09ac035c06b001e01b27d6c3470de23eb441a422184ca0d9210cc221002a086283fc37d070e037a83ec53f0e152a4e54984a109463df283dc26d06c920f61a3885510791fce46a87f2a0f3195432985e70c4141d6020826704411f4646a87d0a0af28dc526879d1489222e44588bd10b92b1e3b08340902b2b1c40a5053807e018a27cc74709f1412e2eb81e0a0430abc13c48c991921bc2803c0f507ea06827f3c01d0435200644d880090fb01bc43e4fe1813e376a7c7cd63013e386a7b9c5c70abd2b3e2af888710f122be45788d510f12b2e11782c68fcf233c3f347f18fe22b1e4698856926f14f449b4abb8e8e414a54dc6670cca1c2a549ca8f1ee2129c7b64a8f893a126c7b94a4b9b9a02547274a47805211e2521c7890b4d28fe20e870a946b16cc2b14a299f9222b2512c11100c91f6642487d8900722f44014a1b902a234c412488791aa221a508c53d0b4d282e03880b3133927f63a387430b5516863a387430b4127be0ba81e493d70cac10e47f5917a1fd24eec2990621274e2d4888c935b0ca4193802c92e33e3c34048b5912e22d4340496d8b72173c2e28f7492af09b4089806892a7019c032838b022d252e1138f808f1f123c018807d1f1e19fa2d4c897116916962d484690b491d2e07e84f686c71d0c1f9900686831d0c3c7410b8022008409d834102160cde19b811301bd042e085907911fa1d2c4a5811d06c620c45088a290f5628921b1cfe706c6291c3c98a4a8e970d0409d801100421d043a5833f0e4e039a1b1c79f0f562b3a085c34111fa04ec037906320f20d8c4a3895702160cfc48785d912a5258631e8064821701c400880210796037c1f8810b0355255e037906320f20d8c4a38341027623f4038819b12ae1be437a833f073a0f2a4abc90f00de418c83c8363128e06640cd88fd002200644ab8c9919360d944a981d104b6018a4abd079028e253a4a9ca43146a3f84549494f93ba38ea4a3cd93028e3baa1b1c13b20c611d4232806f0afe0d8c2eb8d9311d341d470a436388ca11d409d8581068213742bf88fd08ee01c40378011003200840d181d101be0cec1b181ab07e20f34156806300ca191c320869486c723f423b846500de004400c83630e96018c03286470c821a5451f8fe5055a27121a0d079027623f4831847508ca01c403780110032251c6c98c99193635746b981451b7215fc2c085d71b76062c474894b03a2018c4a7834107e20e7438086f509c90d061e683cb041a1cd41a0494f80e20d3c1a581aa91d301c4393874b069e0d2c1c181ab071e23a24a5c95712e21eac4b64947a0f2050c82549378bae15fa43ac87508b5246642c8878921f1d043a548fda0ee)) (q (ReplayFast.packedGroup 6 0x3f9e0078fe691831ab440ec81d1181487e02a843ca43b08047905217a42e3d8a90dc7c521bd485e7259217012e372290bd217233e3bda90cc1050b5a078a90bcf630136392a4f7c40d13dd48563e2827ca32b05c48ca5137892644da909c0b7032604ca908c17100fd483e19d8216a41b094c0f58216a2d311848b4520b893a11f4869891922dd482611392078bca1852523c0710a9a0e6c5235205843608640f6833d0e153efe01d8fbf10be1f142d485f7090e07a4145865b1f76465c341832b07261d9c1e75203892a0aac04241298a6605040945201891247fe01a8422a37713ac8dd4687892211cc3438580889f115c22782950cfd47f6211888b0ab947ee1f482c6a3f3182434b44cf8172133a87ac40904ba0c6a878c13b21e9015e02b90f0a3ef45ac1984fad8bca3eb28fac0f909f1291e5238136a1ff003c87f51f3804e08728d3c4a5234d47c62b6872d0efd47be2ce83f90f2147b62cb85dea3d7124c0be8086a3d313e48a584f6a3cf1ce41bd80ed10694766243847d1bb146fe8df8db48d0b05d41e644e981b6476207bc22909d103ce07b80f3005919f633e84530d0947868f08c89013a32a28f0c0950146334a8efd1df23c1479604e8d5aa3c735fc04b8dfaa3c3349c66080971931477e8ef8095014633428efcca5013a321a8eecdc3013a357a8edc6030a81476639a8feea3af355404e8d78a3ab474c6de8d69013a37628e9d1d31e9a025c71f51d38146474604a8e5ca39f1f2c37851cd809e129404851cb812a39128e4c49b0b6e12fa8e3c0392331471624f8e36a3871d143a186bea383011c06f51bf89da36ea8dec659093a20e28ddc17f0b4546e601e8064a36f14cc2b151b58a5a126c4364583809e10da2bec57d08c2160a07fc0ff01ea01928d9cfc10acd46c601e9126a35f05f414f8084a35b21c442b4971891e25c403e41998336066412c51ab82ba26728d4c4ed234f013c21a51a58a92065c2d151a39f82428a858c5332161428e26a90a2a343222c2b2519f82e200f48ca488f8fee223a8cec7cf00f9466e211888b0abd3f2e24a8fcaa33311f421151978cb609f28cac29f00fd464e2698b28a24f12548935191844e092a8c7c63704351a7e3c8878b06961bd448746978d2e118c34f518d8eae462e2cb8fcea313152409a51878b2e3f3c3808f828eb700b44d6823506c91d663ac875b08f112be2268055095d46163ab877e8ea71d4c83351838e320dcc82751819dea1db477b517f87ee1adc165517d8dea1bdc2cb84f706b60d028bdc6b30f2145e637986fd09c945de32f869aa2eb1d5c1a04a358a5a28d28b9c53d096211e28b8c5b1097d45be2e486d3097d45b626790ea9137011444d516b902220b21f8c3f111b1459e12391670bf545a62398698a2cf220c406516588e615ea8b1c04302f2021a8b0c54902be23628afc45b22bb3f042ae515b82ae065c46c51598e8219328abc261053a0c6a8aac28903d201f43e087d2a2a705748a95123a14614b48915153832e07824f5c9eb019900360f4800ca2a320e443b509b815e14cc84d4809901222da103c1e9040d219e433887aa29f14cc436514d8c3e0d928a5c4ad087945262a481a89f7f121c7df5147855e1b0a8a2d0db0b213ee67dc8206a28700ec2fb8428a283196c41c513f8086057c040513d8cb621b289dc65b04f144e6133821ca26f00f40b38080a26b121426c90d31116430a899c1e90f8d44c640a84249f6f02bc01c8fb7222a1f942288f95025144be2438422a25b15fc2bd872d0eb21c2a882c0af220944ae3b1912987e61e321f8c3f1026d434e01c90d2a24f0a8c0415125857a3e42891cfc108b53dce2698f72a24317dc7d4511f8fb201f288ec10109f53ea632c8fa8a23714c483348238846208c293507b84b641ea88cc539222f129c41c511589ae3edc7e88422a1db43b403e51138fd6223a888c4db21d5443e26684f8a18716d4861510d82c6442e0598136a213082c0165107a0ce211c3785105830a14e409451038cba09e27eec2271fba22e2880c113211543fe00e821ca1fb20cc405824c95372a6c30d4fb789ae3eda87dc10d06c943e605780c89f6f041c064477789221ddc26e85808c3701c47db44af895e186a87bc03d01011f0e3e287c2a1eb12541548045010d43ce24a82a3010943c630f843ea1b31ca486c50b7808242da877c0df0e6a0382876d051084943ae33186610e1543a60cb8132a1cf02bc0a1905aa1cb009c056821706560332871c867111143862768434a1bf0a245c4c65d03d22e2286ec5410e16198c23c50db90da224a86cc383121d03a6013821a81c703a400980e2a1af229c44185faa193197c14e90c8a1a7121486950d589ae108a869c4d90845434613b8123012140ee303903aa19f11742358698a19b131c27b50cb8cbe432637286988feb1fd422d50c78bde1a62862c65f0dc61a62861c52d0abd3e5e08a8f96a14714b485150c1884642fe4318856a17b1ba43048698912b1644434c89510d142ae85590b0a177011414d807ea173015485bc26700c542d62fb81e90d0628a413c5055807241523e3c7c710c142ce34185a90f8542c6057814502513e460488f9104f142be39884e6a15b122c3b686db0d0942ae3f88a42a153006c03250a783d209e2852c8570a6620e2851c5af0abd3ede2588fb6a143) (q (ReplayFast.packedGroup 6 0x1d61468ee0809701bc03b8a390412023c1048299041201dc51c8075151212dc025806f00ee28e403a8a8908ea1194038893303ca045408883171af2362c0a28dd50afe3ecc3db8aa680970824168828100ee28e403a8a89035a239400880190096120c25e809715460c2c180899300c627841b8811107ae0894200884f1096203c41f8821048a0afc32e81e9096e24cc054867f115a3f248de91970eaa048483340a980e237ec0a18e0e8097082403b8a3900ea2a240f1804b096e01c4769893303ca050c0888ea280970b441408a39151206b4472848f096a044425b89330ff21d9c1d783c1143e28041ea83690802213c428882b0fc602a4025832f0e2a41b4553404b8642123c0198071028602fc67d865b03d2012c85947f992662a2423a846500e22aac2bf85591d9e050c74f44b7878a1ec455544b580660a04008801903ca018c09d824100fa1f5c403820683c70a0454480711d763cb424784b503ca078c4f7816d02fe3ca47438533119112d60388ebb020a04447438143015e00c4499923b078a05d43e98aab1e521f9c2aa80c8841326f41048271096a12dc1469032896f26f425a8079126601d4544820904e212f404b826b1326299c08a8111096e26a46f690931c6112de54484e902ea170c5358c7f1c8d12d603a820904e226f414b83178b9e2a2214bc06f1b520a2c6ec427180460044115c25f043508264de90b50046004492240778046004403b89bd216a10347f288fd076e087a03bc07500de004400c807712ca073c104407782fe1034037802300220ab48ef83b3077610141dc821d11fa077c12991e11f2d01d60378011003201dc03a81db0413018c0328309055a192484d8aa680eb06b403b8a3900ea042c4f08209132608941b882e107ae4012104c06f0616099c156410b947201bc180808f855a099c4c982f3021501d651c8077035a01bc55182f900ea08240e881d712ca25d4499808f13c20bf4156820d2481023e038808d011e287c08e8e0900c212ec52a4209954601dc51c87a3155e08243d78aaa84130f147cc81dc811f20c41d78aaf0f2a2aaa03aca3915460be403b80110032264c085831900c60abc51c807703a2075c4b2897512660a6451c837105f206b4200884f1096203c3fe822b00ea023c08e8a1f10620ebc7fb408f831a0d14126407580ea0a0447280710112025c0478ed31d7604440f48e712276206440287c1017e0822115c37105f2100442687f9011e05440aa80bd0a9e13542708a6a811f047450f8831075e491c5574077804600444de90b510a601dc10d8a671fca076c18d4077937a42d4927840d137a42d4429924f062e214c9298a39154608bc03b807b8f462aba03bca3907ee0b3c35e8a9f00ee0da41ba8a0121b22a9a03bc9bd147220c450f897512ca214c55190b50b5a06b4472807100de1004425884d107e1fe403b890103ae24cc03c811d02a205546c78d8b20ce135432d848b0ce612d4298915e80ef06b451c8831143e25d485a8401109e1cf4190896511ca041407681dd106a08ac03b8673155615d48c287230e5a4924553407790a2207c42587fd052e01dc03d81ad00e205d40b684b71cba3ddc7518ed3011e14cc0578270896f01dc03d806f012e12d48f1818d032202bc29c8270852f01c40378d691b1e0a5c6ec816d011e048c09284b71afe00dc13852539546074c0e68a390f462abc4188f990799493e1338fe490a726f485a80230022214c922cfe504ce086a429c9bd216a06b49228a3910a6264c533831106e207440eb896512ea24cc200884b107e493c928caaf0f322aac836879f154d493e418917f143e2aac08e924d8ea2419a925c3f70f21491e3cc8aaa90a749144de806f060a278442981d103ae2594499808d00f235a4145825f1ab5214e51c890110a62594923924b15561e64557883104de287a925c6450bb22a9c2b692498a3629aa923c59914fa19142888aa690a728e4480837307ae42d40d6817f01da02340ee81750bb216140c8880110a61002922c30f137a42d40118011043610347f25241a48607cc50083692482402620090090659490e0378fe5055a26f2920c70d0e2a2a9c1c6890ea47f0b244f0509b83e6008c00883b907660eec1d08933140208745558a1f0e360dbc81a8751065a278441383dd107e419c08e896503a61ea45444fed85ca0be417b909a821701bc1568023002208747f683bf021624ca85ac2d705da0ba484dc9e1147240d44c9502f806e426a096cfc91f2a09ec13b8459001204b20ccc19900c52a5e1d983b7152d404e1af82ce95872b0c817404d86fe1ccc1088fee8097012c0268834952f404c4e24a6780220064031493f927e2a5c2ad8a6684e70a2c32e82bd216909c61388273213148f63be869aa4770a3453ac48f00f924fe49f85570ab229d249fc9290aaa24fa82dc419083647d207fc06701fe41ea7c9c18b20b63e4c8e65239807a484291bcf63242f485c79f8e4b813a392a91ac17d245548ce032864700c53ed60f48fb4a4631dec385522f8afe15ec23c877b0eea136c51f4265866a099410b522b808a48aa916c4710d9148ae1528086a45319740f482890d5a207413c522780aa019a8d7c493235d46d623f91b4a44b11fc2e184bea4470b047cb522188e200b28a8d151097d3f1e0598fc70a96267487784df01c1) (ReplayFast.packedGroup 6 0xa843be8696a37b434c8288a8ea3531d14220516f85423f7a881c1e92205437624890dc9fcb11747f251638a7220e288bc52d0cba445a8adc6e923f143ee12e90fa9da314cc2968ed09f5f00fc7d7515986460c941e7515786520c9409b40fb81f603d48e051559dbe051c754514b84c6018a8a1c0b302c2011c19d80e6a26b1184890c4730d39445600b802b042d441627c85aaa1f70cd410c446b88ba11ac34e50f98bbe15fa870c74702020d92097c3c9025e0f42864c74522b142f687d908ea16b12443be8175126d42462539090a167102418d50ab89ae471a84dc0f5022d424e19d821886ff00ec1bf4fc782ae3f1a83ec03322a941de01c90aaa0e700e488a505589164152139c48704e541ae24091bca0cb12748b74fb7827a3eda557c29d155d24062438900927f04ec49f5033894a46a219bc03f066d40963749156a0370a7485e4a67890e299a467c287119d290e01c8a42937b12544de40d586de035280cc0412419160e2528582a02312248ec5007890e450a3a9c3e10ea52a3e2468a8e9fef121c84084249fdb124c8b14abb892648d2274c38109d1199607c8aba8bdb19942f6474b8e8e1d2a7f2c46b0d3509f632e827c9fbf124491e4fb9881a0c6a557c49104d61ba402086090432432410d81eb03da1a5c7cf801d155d3e7e226862121b21932557caaf00d13e6e01f80669ee703d40d44cfb8a8605742bf4abf83a246aa557d06d0ca92aae3be8a54954f14b42c84aa38512414a54fc4d3088e4802469c03f0222234a544d0190d7d08ae020822a94fb065420381e094d7011c9074a0b82c6282a533c291224129562a181690b0128fe48c84be9473052c89a4a2582b60e5c0ca813092af2894032895700cd289602980511f2e09640354a1f815e217c42b885d0f8a20e43f4827f02420322500c1970a9227860ad8132937b0aac04149a98b7613b42508590932700fc512497582fe0abc048496582222382499c0411f3d240626b914291cb01047cd48c9871e243a463c03f2111214e14091ea909714cc418c4851ee5208626a855e903f111440d48058c1e452a3fcc049052d1fb6069802c8d8f14b42b146c1883628fa333c13d2209142e09e90f8896f105c29684a1107112d6361831707f2199c7c643a98a92456a1bfcfb908490c5e363846b0d810bb624a8086857f02cc0984297894243820ddc0f9022d042e38f832e80f708a4352886e8097089412340218e360cba008c07b009611dc232810b03762a9c0088aa30d2a0eec3da8a3880231a4455580110f5628e2008c69115560e841dc83b3143e41cc500893300e2004401087930f522abc544901b20d2074c4f081db12ca240406f808d023a03046f441bb809611dc23281bb0d2a1914008801920b906ee00880191f6641b41c680628217012c23b84650022006434c869d02162a9c322906d00c5042e4de807b009611dc232869d0d32042c51c83a5143e09bc862923e82171e7c5578831202a287c13789e081ab1c54196408f87123eca03dc04b0542119423b804b0dd21a6203bc5750bc1012e025807701aa28e414b810b057e012c03b808f01aa28e4176830b062e2a8c4b281bb00f50bb603780230022087c1768d90862f0bf44f0808d0532384a176c023002226f410f80748217012c03b80d5147241dc17089e11fda2a8c047810b004600444de821f216a3f9215fc04b00ee035451c806f03e60afc156924305da26f215fc26b00ed06ee03881ba852f06e40e181c7037e25944808a89126641f483280f50b32045c0308a7d01ae29542808a6a841335a46cf809b1bb103560478023002203544de821f216a09ac7f240d5811e40d44f08385140201bc18483bb07420ee41568aab11fa287c49981f30ea23fb41ee8aa320d22abc06a8827107e237c83382b5023a1e144b2858520f90356555871b065a0dbc3228aa6811f023c51c839f143e40d44f083b304de26f2047c06f011e26f410683c1055a2aac18587af1545023e06a893306fe023c03790b500f2364c104825f1b2103561bf808f077e0ea41e189bd143e2aac85a829701aa03744808a6b0a361464553864914a90a5e09d806f04de27843d78aa3060a364c77690931ced023e0dc81c3037e2594480893301ea035408b40778096264c03b808f14720bcc1b882bf12ca25d40dc829707822aac1d383bf0802287c499884b0ea2047441f9066852f012c03b808f14720afc4b281b912ea264c1b882f31402299c200884f10560c5c19787150e360a5a18bca011472004400c8067062e2aac3d787ab1546190c5534317878a41b44998aa7018e2afc3db8a6b0ada2a2215fc04b00ee023c51c807114ce03d40d083f924a10a5e553906d155506ee81288c707f22a2453e81a10a1603d4480408f9326008c0088fdf00e201bc15682ff07660e8420183b913c2280450f8933044a0f740478965015302340d8811d1bfd023e1b5831f00e241ac0d08a7d01d603d439f883312021fb40dd80c1021101de4c980710046004410d8a67011e01dc808896480ef26f4038806f015201dc6c88d5b03063612054c9bd13520a2410481b1076a24ca047c9bd216a0044011821b1fca299c51c8311011e02a44b281b90512082603781e38516367a054c071200d023e4de80110046086c03780771b22356c04d829680ef01d4049828d1c61)))) (q (q (ReplayFast.packedGroup 6 0x9840209227006a113c98a80970dce19ac206829902ea0c44157822b0bde18e493f806b02223df2115c299081a0c440ba8041045609c410c924903da07ac19e82cf06ba0fd41f7854103c20f342eb8571096619a27becf71200644bc42b87db10c64734819817f20963df296ac16f21114a96088806c9c6717dc952881a889f0a342274dfd8bee4b52227cdfd262e00d4244931910be216c2d4887b26361b2c373844f1c564c3c72f444f891248f42e78e33089e12fa98dd3171bfa122498c885b10f6217c3e2826b006a4c6c257840d06320abc98e923d24fe17dc715531da50a38ca98dd3171bfa122498c885b10f6217c3e2826b081a0c64157931b250a38aa98dc0350912173c36c84bf08ae12647fb85f71c514c6640d90b11bd937f698b826b0082489c20682991f720c4437382af05323ee43658035091237f442f886110b6225c3ec887b00fa4c6c32d8e5f1bea3fdc84881430bde396c98c8e08a637173c91e84bf0932395a98cc0e9140137f614c80350912109485885ef1bea37f41158659247a079c43c881704f14c5e146803f04d6044403180490036489c01a8489262e05bc07084d1225e215c42d886310f606ac36586e713de16b42eb8855097e393c14b8e5a835700fc088826b00c6006c0b780df01c201442068fb913de0e9c18c81dd0bae15a494683f503554c5e98b826b007e0444031801b007e044401a8489263221843ec807d0276038406f90ef09be0c8c37e840d03ca07742ec819b1f3f0cdc84546b982da166e01f826b0222018c029801f0032006c03680e101be43bc26f90d90e0a1324206860d063207940ee864d1f3e17642cd86b908f14c66897881b09a638b298bc26b022201b498a863926194c5613592f2a627173c988c6d9097d4ac636692b0a61f17dc93fc6cd24fd4c3614c9092a5e71034979530b8886010412f806700aa4bf2984d2851e553fe68468ff8a60f3de48de8ea4a60b3f2486f530390be215c43085a910721f64341855300f9486e90d885ea603218c81952ff8cb21b3c34052fd8896111c72752fb88ba168a913c44d244d3f5e0888fd6a5f33e5c84752f78d9e12fa948d2910632090410352f58caa194c2f3860ca5e70a6418d52f18a8605a42bf525986764962872c01321c94bbe367927ea5db13d4263816d016144660a1911923394bae2578f24a5d34a0440d49eb9e0a17dc76e46c78012079c4f545b58b6a1b1a508c5d71421113e2fb844ea4af057492b52e782de15f2972c14f0eda25c2971c41d03da00b2970c32301c94b7e9428e86a5bb1cac30652db86fa0d9296cc4471e8548462238ecca0ef14cc83b50d589a2401a022c045242142c601c90d4917b175c29e88bc8d7b1adc35e864c911f4b4c44790b093a7274c33e52a18d9e4a8296bd0d311164b4a96ac65b1fed4b4e29984d9028a157a968c919233109b67cb836504da018a908c2a524214b3e3a387430b494b3615a865d03d2414a965c4d123314b2683d8f9700d521b643688baa58f196c94e52af89a6170c23e8415239221e495791b4a2e3126c8b852c5947e434a8a5c041022a452a961c487084a2e5c34152c18876189c22052bf804e470295ec659094620e295dc4d70a15451e3659146a5730fb43c852b78a6644f295ac15f00fd4ace2698f12a55713b495551b3a1a613640a591b310b91d6632d82870d0119a601581ed08f21d643345299808a4a62958c6590d014abe22c8859110e4ab6210866d0ab9442e24981790b01435e2f784209123057c88546138bca435c30943399122229c45c411382260ce2955c10725294aa6057813d20e54a9e1df821c825300047ca8128a0d714cc8355263a4c612fa952c85f0b5219f2951ca3f10354a862fb927ea53f3f2489d529d807617dc1488ff6a5370c8c193821c9e8b126424d8f44a5330a9493d529790c60a5a94ac03909ae208a949c49302fa43da058c03f021a02c40705291855e4a12947c4dd0e154a360b08136a51703d41b2433986724702944c10d0162040a943c81b10be1f14942c65b0516429a941c91910354a06937885ea4ff19647fb5279a4f2472293ec533028220c293dc17700fd45362688420918b1134462914d087949e643c885921554996020826324c949de0138216a4df0a442d4865b24de49d61438fa6a4e7111c7b75271888e3732937c7c5100e081c16f90a6a4d314cc934526d888e350a935c65b040e202434152698282157a933c0f5016e26727e9c2910cb63f4a931d06b10ed088612a82209fa7498c92a461d8c3a3f4a932c339042d299e15a828714cd498e51490a68b23061429c8590a4c314e43fa8666a4bf21043df50c38296430a92ec0b302be038292dc17701cd496605981612381430e26c90c2a4af150c09a51458a5a16d48a24a67a20628a453352558bee0a4433f512da25a11e2929c873115944362a1910ca4a3135c743500389ae3a923f7c7ef200605240a78eb2a0071fbc8018e72a2130854884524f84320edc18d40e9802603a2924c323064e087a923c25d06720862875d157026e02e48755245891200d40a392431f8601f2921c533028e158a920c46108e61a6a343c4910d2e1a1c34e523f898e137a91ec49d0da648d62e784bea41f197440b886d024209f2906c4d723c701f482884228fe3434c3f890b084d3103c134831aa3b3) (ReplayFast.packedGroup 6 0xa64334459b891200d498a842310ae218442d88630fb221ec03e813b011609ac01f92271caa12240398e5d263602847108111081a018c0f280490b5a0a5c25f8e650d96175c24b859aa62b1344135803f011639740508e212112134c98a531b893a126473384af1ca94c6615790a6a62f42fc819531582de398a987c0971e0919a6135803f1c42336466d8e3102224a94334863925b544c68e19130a61702cc93fc15701bd353693f80931a994b861448f328877113421d4d4da4fe09ac140808b012e353437492e11f720a2476e5309821a423a6a6c03f1e0a352c6a6816d02221034188806303ba4c1e00d805300a20fd419b8364a60b0a24770527fa4fe09ac04580a11cba4b841448e2aa5c3182498652db80c6235418d527f81160a0496d826b24fe1ba47dc92df8512384a93fc28124fe4b6e135930d14d6182400e89651c414b563be84910d394ac61448f28a5231bf426f527f851238c2343c77d0d0d440601f8067220201aa6a2c60f1a8949466fa91bd1cb1483686c890f0e4a0872898c36520060c6487dc3ed0d89403e1359226a0070b048984f2586524b82045c08b01263c94045828d091200d40508df5029248322b5c14900f9022e045829904be010489d828d000a122401a8f2524a2403c8de856b0bde109443080970fb23434780807d24fe04ec0a18f071d621b9c87a831b062a100c160836524ce423a2b5c28d201e46f4002829904be01042448035082a43ec7f3821b03ce025c91380631e023bec08b804f01ea42c480188570ad63ac2807c005201d49460028f251bd6022c70d825f008212249138e19223f1b6424c90ab0b9e28fa792c08b0532097c146930d14d63ec431c8f2491b3058446c49eb8806422a15dc6f9121d02fe3a287410ca5022e1468489006a0aec88f82bb051a00143358489006a10549288e1b1dba27ac73e881b250e07a442b886101163eec3ec87bd017e01f215dc28d091200d416880bd05763cbc2fb92870cb607a4961837f1f76089494842bb817a0a34002866b091200d416892511c363b744f592870cb607a415d92c306fe3eec948c71b06d60cbc8b5824ca4a30a340028035012e384c2fb865b0db23fda88fcf2f0126028440d8df510c2052488f513b86460c9c10b513185860d92797c093014238aa792c2991e4a0abc01a84891e5d42067d9890f0e4e1602820c32325b5400e14c816901d226727b6c29914d53cbe535930d03ce17bc898913a9e4b0a6418a4d458e92193262ec15b03b9277614c90fa931f17dc96148b78896111c7b648738d964bca402c40d13b915460608fba8a7748f448c90b0898b12245479051148509ee414904080af1db4958401985320c4a002d2d5000a006422186e7095e01b47d8826b211a043c08a84471a8635141b2908b1ff22342002c019000a015c13d8f7d088e3dc213dc6cd0032001498584ab0cb20a3401a8489082a20142f7867f115a22c445b8fc910e620e442d87d9085201f42628551057a09ec84890870eaa048429d88470ea52016002801904c2110c14c8fe71265015e8018005891200d414692d5000a3cbc2fb80190cb6110c952840d1d4a240442f85a9100e1f1433f86cb2521001620a8489006a0a3496a8057000a1964146801908861224402898f0d9a19fa4c7d3051159201632c92510d9a4202002c6591c5612ac36682bd0cfe22b445b87db1f9221cc41c87d9227609ec848807d000a0e4c0908f2b0276024475d817f2311015e00c828d25aa19642218035091217dc20f8e2b00da4a9413584ab0d9a0af474384471e4a0154913801300ae1f5c44b90910d5a201479540579a3a347c03e8a8f0276050c7948ebb0a86289450081331f2e1e4479581d100ae1e0c2dc898f18b94b562258018a53f21743f480d0a4a324049528df4a493116c852cfc10ac91fd629c87f521cd400e00c809726153df61308041244d287e02a843e8d730abc8e64685a14a434a33dc10501a119a612f8fe712c915c632c86cd0cf515ae05787bc8ad31d0c18b44b39c12050c6fa43ef86760fba227c3ab026d0056013801501cd08ae01f92d480330a3400c41ab88b2157200cc669006a113c04b822b04d610342b88111007e05b40ee81e500c6422400d805300a2134419b80df21de44bc191885f10ae16a43ed80190bb2137c0cd86fd06c90066088826b007e018c024801f003205b420681dd02fe422491381e5091206ac2eb856b0ad21b2c259885508f2024432b867f0bee0af47974571891200d404b857110be16a434293070d9a196493f86810bee1db47944685806a122443087d900fa025c35c86cb1bfa3a1c0a18f2f057a1a1235cc035091221843ec807d10be1f14206809717220abc96f8143250a1a1642b87db10be1f147978ebb0cb609ec89d84ab07260014048817f24ad19a6373844f045619ac03986690356125c35c46698dce09ac01a8097081a0c64157857110be215c3e287db10c64b7c33491cd02fe1a148de92851e511a160ba81e10bae40cc9844669a50a4baa2b8d12f103649421f7d2bf14d509c61c98684845701042448035089e4c5436580970dce098420a822b081a0a6418882af04e24c1c32c84ab24fe17bc7f380e9043642dc0f381eb020a0b3c51283ef0d021db474f8ecf2162135c50f43efa53e22b2138c261261a044431c806c8457)) (q (ReplayFast.packedGroup 6 0x81e103809b1a0e081c04d8d03012e32448d88d1509024d84684936319fe00f424f881f088a21747e091af053e49ec687807f19be13643b6813b100e11642b24807882a46bc0b28d0f0d0a33ba103cd030e0e1c0c37c87091972028464391b126c64d8466c8cbd199e331c222881f10be201c14585f70076196c94382071fee0abc992536180de4d829b3c44501614d9622580b0a6c70a6c4495361807a427a8acc17b22b145261a98357064a0ca4098914922ad34d622584491a694d7e14e889384be224a8acc77d22b14d7622592a8a6af44f4432509f864e0ca420c909e82cf059c9ab535b8df21c2426f535982d24d5a176c2ab05d94d5e2a191569a07330404d8d02a6ab12342448f5ea1bb181c86e528d81660e6c9465353a19a16029a8c7330e154d3e0a58dc4a69b45ac1964899890e22628a6c5ef2299476e30391daa69711140455349827e3b229a2c0470532098419d9344a68f11a42c0534581ce009c53552ab808649ea8dac489255545c623f91b510f245c29a1d29f08454c7698e87d2a6831f3444e85fea67f1d9c2b35231892248c20fcc1f90f79419623f9064a67b120483288af00ad4cee057907c8fe7061433385390fe54ce60bf8594a66f02cc94640578916015a99ac76d0ae140be245902ea6670de412345b5a22e22142da456b806215aa8d1c26b007a489a2c8c5910ccd3d9e0a78a8f23461f522cac4a30f0616e427685949547120423f8f669133123c2408dc28fef19740f48aa28b2316443fb8898a663252c44248c18cba2304881532f85160a346d2532d935608044df532b81f213ea13ec1e904f94ca62ef8c72a1670a84859527b853e49ea993c28b040d4c9612086cb263f0a7c18a52a180764a82449c04122751fce3f988930b2532862228ca0a63b216c21453199b5211146d352f189a635ea955c47d090a37522ddc5bb255545560a691548a4f041429352df85420c52918c77d25e113de2cc84f68eeb1dd49185273827204cc1d183ad0635499e0b49266a4a30e9409b524f8b9a3dd291ac387022d4866225927282570234095425184a203a28b4d149026d23861df80e48cf71fa412f8fe704322384195867a84bb02b4500425184ba09441b2515b832a0e5c92b47f1a1a621747e087e909b21fc405792d302fe4864064508380fa3e745c44fb9a0320b3a797c2971ccf42fc85846b982ea1034150877d07a247640268fb881631ae40588e671e5e420c04b80932096336c76e8f01217b0a248de50839e5e399c13586b90dd22abc04b80931dba0a242488035054245bc3be83150cae11cc46582af1f92429a825c097012639f266dc29d19b53cbe98a86b89ccf1ae4058904b262a399c7979251237a028470e4f2fa62a0a8466d8f2ea0971ae4058803509123fe42f7842510c21f6442f87c5155e09ac37482a1262a45bc32b8e671e5e01f40a483152632384a797d2df05123cba7fcc6e923b1399e6fa80a11bd535363ad823906c9336e37482610c12493c8ad4ae5869a4c7a227c21901d245a42274975895e3dba35cc0b10d7225d40458ae501263c12572c0b1012e1ae24bac0b10d72022c244897515ca46f404b8f772162217c42b87c50fb6218c206817519b63dfc37384af17223dbc1578d4c99b7336c14c8b891e59336e0ba840d04d60c441578d4d1712336a572c6b904d60a0404b8fb900f2122404590b110ba3f043f4885710c61f6c42f889709ae0a0413580350d961b9c7bf84ab081a2b941888f7709c20abc2e292d70abe159c769845902b61abc3cc8b1c95cb0a04135840d02ea0c441578d4d1ede11347be806d15ca3cb408281fd01a135368e6903302fe412c7bd4cdb9e5a3df47b749758116025c75146b9811637ec0458e5d01161ae40508e208d73022c72e8489011642c442d887b10c21f6442f87c519b63364135803526361ae44ba807d237a04ec0a18e631c1e10347dc82990a862e447189213055e07a488182771cce0e4c7fc8137022a004c84149758912022c98d86b904d60a047dc46b98d9648d22cdc17f0d7102c6135803f0b361ba485e8d4d091200d498e80b10bde109442b88610fb6218c3ec807d012e024c09d9227262a3bec78084a5009e40cc0a382a11e063ac418a8549016625d409940b184d61ba4150831b062a100c20480b0a64709ac01f9226a63b09ac98e859a8cc31ba434b869921960c6c18a8661011e3e243265321a0da023c0f2531f86960b3a85ecd4d0b364c5498f826b0dd200fc244803505420c5418d8403081202c42f7842510c2216c3ec887b00fa4c8405090bd197632e498453219c36053472c50bd814232ec65c8e1d2006419471140b1807e432434b8779076e023c1de864d047602c426f8709217902c601f80b101ce0ca41b2531f84d64c7624886e9054247640bd877d22de490418a831b0c06181c8ac858122ee198c20184db0e160d84167531584d61ba41508fb8a61f05b420681e4999f3334667870a9ccb1a54334c4730b01166e6a6859b0cd209ac01f808b091200d4732842310ae218404b809310c61f649138f051eee01f47b7814720663b4c1d48f7a9ccb022c26980971eed19a6135803f0116122401a80930cd2108c42b809710c6489c7828f6f022205bc819840d03ca175c7bd466984d61344115808b261d166e6a6808b1cba022c2cd81f30142) (q (ReplayFast.packedGroup 6 0x161a630cb0116061e4c57f4b39969e2ce42818b3098ab11749a34b6b96d6155c2ac8c6096d731542ad8c6c96cf06c40e08b670ab62daa9e3ceeb1e02027470e53c5a7523752632cc5b18ea140c63253b79716156c5cd4b4d88ba11842d3423987d208e48204b23839e4eda494c929127524be59187a70f262d32494c9290a2624ba9e1c49311354f066b5809b1b414efe0f5821aa77b117c237857aa77716ac2ef53b9a7722bc2334c4630cd14ee65798b538a2e2bfa592c25922012c8e5a58b4f0f362d4a590cb21164a1554591516d8d3649048b653b787d64eba9dac5810bc14ece3a183ed20814ec60e7909a84770fa43a2823b20814ebe09881a0a75b0e0408b5169a08a385c0508e44a08b024c8224b3b812e385a56fcd951b862b7604d8d5e95b7376404d8d68826345a4098423d846e08f22c5c55b0ab229a211ec23d0461162603c8b5a8b0f161c2c48b350b1a2d122c4c58b0b122cea2c3cadd15b6161c56f53aba3ae35ca9d4cdb9013a35929c3d3871bed47769d491cba3ba028c8e553a99b663ce49d3c0971c694e96245848f1b8910e621c84f88fdb2bdc580855515e508c606c87ec845b08c411652638902498a946c111251928d63b68a34a747183c50f53a189121092116c22d00591d7e3af878aa73f05ec34352158cb64852292c4ed0b7214925e8c5f717a14e7620a8485222d4e6e2578e40a7331cd410f47f1828a1fc28b2c46322c94d7e1c49080a17f40cc85f881aa24b1974892535d8bd207c288ec5992239263e01d898ea05f1bd4817535581ea4c9e2ce81a4a05f1bfc30645eb846e17ac0f84fcb82ee3f2a404d327101249d27f4c03f0222015422680649fc70a2c5c44c81a17e109a615c0af0072050c7ea920097b3111c8194bd1852a4c724f3c1070a152706027902e8993132c26481369333089416e824c92fb0fac0e981a892f32d7c5f4858d17a90bae7f48fe285b325e4175897d05b22662175c2eb05a6279a4bcc9c112f20b7c4d24b5b97b22f445ad858d17b92f665ec8b590b0e2d8a5ecc5890b162f62613cc29184e3204615488f890a223a8ffc47d23fd30a63c08c28a63b122498e533588fa4d7297fc48b26693d9e2468f66a4f3112c93c52d3890a4b4a96bc48125fd187624292d684ab095430e50f5853243d283bc48520ed3ed61418fb49a1f05c468743f181660fc2944c72126bd41d60209074954711f4551522f89064d5245ec19b1179443e0289288a157112c8554a43890a290a866c101219903f607e910e9a17081c6854d4b995e352a902c17b245d20c694d92048253060c2e384d3090a14cc418919b025222129cbc0b307e24a42553c4a1154d3ede0c18fb6904311fc2e18820a72b062c29c85b71129231602a88c4a57b105c95e539384ce489a9c8c05511c94e3e0f487bca1bb060c56e46038c0643728ffc44523fd43362cc90cc8fe300e43f850a9802642a29c6c11102da07727e2c14f1f8a2a3a9c5c0951be14a9e86c80dea377118422e91cd2376469a62cc18b1129314e42b8863234d30e6953821a98671adc1fb878c8a0f31642838c330a3a314a283c5070a1230e2805c72b201618329c4c0130036019a9c3c0951d254e1626985c5178d4e0e58e82f315cd4e0672380951b894dfe14782931e654df67308f51012a377262ccc51186a143462c44c58bee1312978c4d725e14dee1828aca990732046138c2d9902320a614cc2d184e32046144c2d8f361e8c3ca8c2c99071ebc6414c818f6a1e7c6404c298f361e4c6144c818f5632029bccdc1009e357a98ec035263a01f20acc49502b14a3601f8fc6a187121486151ad83ae0192553c4ed0b5e2a7c8d68aa68a9b153494649a9852e21a44d4486790ce40ca9bbd2410afd4dd615591eaa357065c8d552ed807a26f2921c48d24854b3614192cc912b12a42768895234d13ee97684faa6e70e24392890ea6e3076c1c381baa6d30cb48b5824aa6bf0db4062833086731cf42f28338a6b73f94362529189c202cc08980711a0e4d6c5ca804121164a4406d810d06ca08840f5821d005a1cc43605291a4b21382683c6f325212e965d28d0718421e8c63b527988fa49e2683c7a10f7230ba5d2c7b50f661e6c6124b7d808e0cec10f4b73974a2dcc16b8b7c974b0b741748ba4899b133407e80ba99b31c9c4874cd5840e34e265bccaf040e00149b64caf840e4dc49b98caf012e33648ef935f197a341c66a9369196d341e225937099ab0a248de8d0719a932be9b98caf040e4c548ef527f807e49fa792c111007e137c7925373840e4dcc04e927b233e34c29b9c20724f633629b5c04310fa05ac9b5536982da4da293fc3230652044493f412b9f2a04ac0965371840e34f49b88d21014649ec64e5371a3624dbe64e936d812e331a69ac4af1a694dae37c870906460ca426f80e69f7b00fc7de5369864a0c8c20682a1078d341e1508d069a13152419283291a114c9614e82610c120862193c3270646011c10e527b82e2480a8b9c65f092245ca8a4c11109c941d619383230c1244e2687c32506460a7c687415982b243da68ac2cf0621343e20683c69a13065c09c4d07864a0c8c3be8175079d340e1428cae99ff017402c802c99df14f42c04cdf854e182483a4207840e029404e8cb8999f00f41938323054a099c10b4c918d261832403c1652291) (ReplayFast.packedGroup 6 0x1d611d81e70a0e0ecc1da83b70702155403a806100be2b9c03f8af51b72377c2068677022e366c19d85d31b5607fc5cd4af583ce141c1c08ae9081a045c19d8aeb95d62bbe14a92e095d70a347994ae9851a3d4a573c23b0aaa01d40f3850707660ed402f807f15ce3d4c1468db895cf0ed41d981e70476155403a805f081a01fc79a8381076a079c11d855500ea1034201811701a60e7c098844301622b9c7af85cf16792b9e05891208aab079c175c1db0bc101d6221850707660ed41cf83b70702155408b80d901a60cec030807f08d20bac59187ed03fe01d46c88daf0eda17345b38b4280eb02c403a8ae38126389a462cd01192e024c65f47ed96d62caa2aac3b324721034283806100be0bac202840d07664efc8208d33051a326a220c7ed08822bbc5ed44418ab615645e3423b95ea10140ed82d107660edc030805f04764efc16293b315f62e8211dc3b315ea48e40888061080a073c0ed81e70a0e0ed41cf83b707023fbc37986f715c608ec2208af905d211a62348ae90ab21554573446997262e6c2ab8aea8883044402d805f00c20b445bc88c50fda02ec09a918908d23e0c563844118a22dfc5774b7985a24f145b9c09501463962571cae316e6344c3d48b789a272ddc16e8ba895c72be416b82e916e62b8c2ac8b8097432dcc5bf8b7996f20b745d54b7f8f521e5c5f44af585a2079c1d983b5076e0e0408b841101b201841f683e900fe2bec57a4af9a6fe2be257dc2d705d22e0c5c0879316fd2bd634385e10fda2bd45b94687a7921a1c6cd4af99bbe0a446d54ae9a76e2ba2462c7ed127e231457ac55915df155c5e648c596e626ec3ad468781463c022c3c09f014234a216cc2d911f9130623b922084f311d4237802c83cf1a1c0ed8d1303cd08f62238db4845b076c9d641e78d0e076c1cf838103ce4cdc08b41e7876e1a1c0ed88b7076a160422f8c1118aa0e0408b80d901a60cec0d381e700b201841168cff27664eec2c385eb0e0a47a20f3d3cd076e0ed434381db116e31549e58381034e27f408b833f0676034c06c90d90b02117c23d83b31fce30443348507073e0c8c5d08f1f0806335c84588c50eb64104016823d03ce194432684430dce1b2c2d684c123da2bb489a827915ea2bcc2818afe95db02c48b44ae18142385a260c7650e16130490780b115c24114702813f1c2d2b865768b0315c22c045778aff15f62be43a7870f06421aa419c520fa26a4f0413c8aed16061aa457d51359b52370c7df8dd884f34f0424e865d097e21e440b8279057a355c6b08417241d3c7e06c90d9076e0ed42c0845f07663f9c6088c5503b60e04208835907da489c9dd91f50e0a161c02d93b918c235746db809b1b2531866328ebf027e3ba25d0c33b01b243641db83b50b02117c23d83b31fce304462a81db07020b44208835907da0fa491393bb18c247d4382858700b6195436591dd23aa2e846328f1e974344d47e9931917414f361c0868703b6069c08b833b07663f9c28393cd05a24df29e6c3810d0e076c9e58117067643641db88b7076a160422f83b31fce304462a850713fa4f34328844305d64f3c0f18adb05164f4e6d493d18136356a9e7c0b1051a48da9e6c33b047a410420182ea83c7078c6c853cb8d0e4e7e0ed85dea6fb47548c9c28705d544d616e82b316aa06c46ac4fe7807a47aa689c53d0bbd335e20e83232082422c0f7802c9823119423a85808d0f0ed41db857d09d20ecc020868704a7094c9df4687876a0edc2be80db06461a1c20291791f2d1a1e1da83b7116e15f22c3c33b03e208c2283c323076e0ed41d985072766335c2c388b70d0e178245bc38101b6045a3fac33b022d169e0c5888e895312a43fa4587876a480c19183b7073e0ecc28393b319ae344c1f583e908063f9c06c80db273e436423585a70d2e25b48ee8c11226a01643178061087a4cac5a38587116e2c8289ad227265631448c94fe78702141c19183b7076a0ecc9d98cd7022d35261338d2f9fce2392689c3b524064ecc1db83b3226a11ac34b839f208216840d48747026a1ba49a48cfd0b0e34bc68980a51a9133f63a3807916b633f409f8d12a693324c64d80a51951335e0ed840d039e10147cb927b0b4e4d246568d2f012a335a9a4c7470b0e2d6c03c91e11935141e1d983b70d2e1ba42835121a6923bd279acd9b1baa026c6b24ed7a70e35ea6eecf091bba04fc76b4f3188be11c434e4f1f813e3a2e04a8e1a98cb028405180971c2930469e393c91b7202847a44507876a480c1c083b707661a5c1ac8c0f18220d8419186e30822073c28393bf09d21a1c8458067089a044422186431fde1bdc37a91f50f1a169c632937d18da2d6c03c93c498cb25b462887ed1656161c57481ff1d1531469db8c650ab62f1c62882e900f246fa2d3c46b169a44842d34e8b9e6a3cc478f8e8b24163caa283c041076e0ecc1c083590d2e10440e780d90dc60ed49018c0f182213a47f786870dee1bd4394878d00be194411d861f23ea16944b68b7323ba412426b8506a793027c04c8d649827028c7af4c1186b20d84191907a981f076c2084b47968e15642ab8c11179a09bc5fe4b47968e303c5e3826f17ed2d1e2ad8c1317b609bc6004b2b968e2cac2aa8b3c872b0f7c1ca5347926a00440164925924a249c016522d88ce48b2636c5852656))))) (q (q (q (ReplayFast.packedGroup 6 0xbaa4bec1db0702045c0ed88b700be1ccc1d983b5076e0cec4be805b13921784608860d083a17a411849c9a4824ed424885e092fb0ecc1db83b500be1ccc57d81db116e0cec2f086691fbe4bd24bccae712772c840f181411b0a0a2c6c7492f8dd21832346c5e10bbe1a3467745e388be1a6c30642358cd23f7a05dc1db15f6017c1da839f076e0e0419185e307d20afc208892f169e24f449d8b490f2a2d443a193b312fa3fec11c9003046a46243c682310e023ffc05d9108925f0edc1da8afb03b622dc1c085e3057e25e44979187167125e61db83b515f6076c45b8381057e24bc8c387a7165a140c59b45e383b62bec1da83b70702178c5868b0b15e22c144e4841107da25e2578c1db116e0ed45838afb0a2e2c2a4bcc793161d178e0548afb076a0e7c2f1826f162d178e05483b7073e0ed44bc85e29393017c1d98639062925e60ed832307020ecc3a183ed08220c544bc89c5964a045a4bcc63900bd178e2f1826f1631178e3c9826f163502a657d83b3076a02a457f83b71602178c3d38afc8bc70ed41d980a903b622dc5798afb00be2d4c31c8af0857f0fa4183841081530e7c1c080a916de0edc1d9839f176a2d8408e81b1076e0ecc5b089cb1392076c1da839f0702045c06c80d3057e33c45778dff011a2eaa054c5e303b62bec1d983b5073e0e045aa8be3138a271c4bc8bd50e8e4dc406c80d315de2ea45d98b3d034e02a45af497995f60ecc1c0839f17661d445ab8b6f09d62fa41f0897916be04741ca80f1108a20040d8818e96af076c8c3897d20d22f545af830701e204741ef839516c62ea25aacb5707660e7c5aa8793176e461c5bb4b5596ae178c1d983810ea22d645ba8b550f262dea5aac1db230e25f48348b7116aa0c1c078811d07be0e545b68b63908a06c4046880103192d663a883210e72017c1d9837916b20f7c1ca88430f26145c5b193b3230e088c41a80f117a618e45dd4b6380be0ecc5f2863917852d661d9839f07022d645b18b6f83b6069c2f0910d022d2d8e3c98b6296b30ecc8c3897d0a062d625abc1db116e2bec1d9839f16de2f2c5d783790ea22d5c3c98bce96af076c45b839f07662ebc1908afb17961ce49d9918712fa088c5e28b5707be0e54078925e8bc7076c45b8afb07662e4c5bc838107662bec0ed88b717262dfc5cd83ed230e1044168897d0f4e178a5bbc5031761178e5cd93b304461c6457d805f07660e7c1c08b7717662f5419087510e7e130c5af83951086211c407884911ba178c3b8866b17423ffc0f9824897431ccc19d860c92fb16744be4b9b95f60ecc3d3879517d12e4e57d83b3076e2f9c5c9879b17d52e4e1db81db116e0ecc5e68afb17ce461c2818bd696ff156c5bcc7a71795253e82d894e96d72dac6d582831b712dae14282891e2508f611e8db296cf2c847f981411b12112c6c54b439d520a2c75a4b2185124552581d1211b892bae2c28fcf16b52b9e5758ae71b552bbe1f482390eb5253e20e845f22da18323f7c0391486136494f47ed8cbe4d6a37ecaef1b2a4d3c6ba451d8fde14746c68d7b027a366a271cd891b8a05146ba41e78eda36f202fc3b300be13a412980db0e6a079c37e84e32081161e2c38d050146343237ec05f01b60e04202811689c71bf427142538082094a2aac14121b9141e5818b2085d7118422e83eb07da16aa02fc05f05d6036419d894f0a0e0ecc1da832300fe2d0c2aa87ed16ce2b6c2fb93d296cf370c0528db308062c925a1cb6705d603641d983b500fe0cec4a78507168615525b3c11105d52d0e6cf8d950bee36423f6ccb1192e17dc64f4555876e0ed45a185550fd92d0e17580d9129e079c1d983b500fe044479a4b3d96460afa57acddf1b8a17dc6d542eb87020bac08b451d8a3a40346b7451d829605046b642eb85d6017c28383b3076a0edc0ed840d0a3a48e42208d492325147620682eb129e079c28e8b3d008a2bd259ec2871b7114760ed894f00be079c1d992391b8a4364978851d17710bae4a781e70a0e0ecc1da83b7275a076c17584412472377a175c405081a0ecc1da83b724720baa581cb030ab6155c6214b039876156461a42eb9962377c6e48d7f1b7a410426c82e905ae11a411782eb160d2be601e807e95eb0a1c1458f1295df2bbc74b81491de92bbe0a6814f1cf12ba60a78bd0898b0a54262494f8aaa0ecc4a78afb00be2ba45df8bc90a2e2f82574c3b3129e2bec02f8ae9177a2ee42898bc095d30ed41d983b7129e110457d81e70a3a107c574840d15e92ba60f38ae88a3b2f1c28e8bca95d3304c79d494f95f6017c28383b5076e253c3f6807916422ba420f807916421fb491b8677168614745a74ae996521474597494f80be079c283894f03e62bba4a7c07303ce141c1d9832316062be4574809f129e0a4c7858d2f080a088257ccaf91e252c0e0f383b3081a2c0c76f80931c592c0e12f8d2e95ef2bdc580879716052bee3948381121d017e1c0805f0e52243a573c28b1bbd253e6a9829319550bae1758c010aae2ff2175c55b0ab22fda03acd3b0146327a02fc07503ce0ecc1da83b700be0bac220423b9b4638940498ed880bf017c11d844303ce2b9c57d894e9657025c71d4afb888608ec02f8ae703ce10340588af5a08a391a573c3b3076a01fc0f38507070236e46ef840d022e0cec6d58fbf1b89) (ReplayFast.packedGroup 6 0x4418e936f000a3284950431d84ae004418e8325996e327218eccaf040e00440028c9505d70a644494257840e343c008424383ce353c1038011196e07de6878cb283eb089c9b4401183ce1be41aa83530e1200442348d4f1a4e0b3466891df05720264685803d02e6351c31d82671a3a34e49b58ce909ce13645fc85f7137a352a0b3c6910f262922008c1e708da00440b3846503ee32bc121825700724bbc2f781f484af32bc12192a1013a32f2121c09d198d07de04e844b198d07d6020929a82cf33440f3846d1a9e00441aa8353059a07d46a382b9017a0d4c1a4835723be05cc0b38d0b022e33e40d0810703062b520fac35506a6079c1668d4f08da0ae41758011017a1b2c37c87090646153c0fa90751a72139c68e84d917462fb4347820117f107d66a581f5007a01046528d39098a34720facd4b0cb234e482a85ef0bee4a6c68e401188da0bac0f3835506a611a467484751a8e0b346688d3903ce353c25582b9090a1054674803f064613041938d1d002207dc10089cf13a226b4024865d20a64494295853302fe236467c4011848633a426081e71a9e12ac15c8485082a00fc642870706aa0c741928323174e004412b8bef17e21a4484f81f5180a350c310871b0ea2300c32e90530042184429791ce8983079c6a782b90e060d4c2f7863704ae1a3c345878d17522eb43c98baa84af12ac24284151a9619647d488ad107214cc67c927f04ad11d643e91de88d3079c234432986460ca47de446d83ce349c234ccaf0cd61baa232c09d19b9110650d82fa85d7079c381835506a61e34375866b195e353c69382c7056a0bac5b682a71a390bae0f386cb06aa0d4c15a8fb5058e2db45c18fc90d2220945c0879905f50b666578d2684f3024c68580051a71095e1038d0b0132334210acd0f19a9082e20b84a51381079e37381e7199e477a0f3c6e30dce1b2c10584af042a352c0f38ccd197a334432d8cc7047b111494e41e79a96027404c8d0b02e6351c24581e6842b352c6608d251a4e127c103848102e634ac3b6865b042908ee22484be842b105c34088ad096e20e469685331a1233ca105c6e723bd079e6a58d271a3a34e47e982b319a1049e2cf83f902020d0438084fc81530f8c076883280bf049c8cb404d8b92173477940238152017c1da83b707020c8c011840502223ffc026857d03ce45e484541e78afa1ccc272841b0a7e132c2bf846522110136011811109c20c8c1c0839f076a008c0e784050222017c7ff820b042a2bec054840d076648e411d8257076e013411e81e71b723a4c16c82790b9e3d2216cc1431d82462409a8ac70b123d420f3c4410b8a09e403c8d7309aa316c30481e684f32ca459a8503168101361918381073e0ed401181cf080a044402f8fff0416085457d80a9081a08ec12b804d09fd095e3a3905b211600b43a59189099908f601183b32472103405483b5076e0ba422093c5076a0ecc05483b705d211045b9423b809a0edc47e84e113120ba454b42378b0e4d220d3ce991b92052477b40d9850e0a346d940d38136357202ec63b0c723eaa011c3810fea008a02dc41b08be15fc273405980b235bc8258dea80b301646aa809b1af1016682580a11be9008e011805f00b218e47d5832307020e7c1da805f1ffe034c01180d9076e0ecc57d80a900b213a431c805b08222cf41f590690afa01742d29071169a416c043802d00aa069c9dc8b6b0a0e11a4174823b051208f20d3c3b5076e15f41d9823708821a1c6308f3480bb0c8c1c0839f076a017c7ff80d3004603641db83b315f602a402c84e90c72016c208835d167a0fac83486230afa1ccc02e81a700aa01fc995823708822d6c6ee42378c720ed41db857d16d62d9c28341a784f213043b286c1005a11b4037893f087a2dac6ee932b15d50176274805c82631d94360405d8afa01fc9138c6d15ee2dac23482e904760a246dd405b857e15f4201807f244e271459181310e864b3c462805b277231b41448cac80b74b3c3a18cfd168e32aa011c38100be3ffc06980d909d2016457d873307660edc191805d0806008c32980bf2082253c8458237005a1304232869b25e9008e1cf832307020edc1da83b300be1ccc57d80a900b23ffc27480d901a6017420181311646110c02d807f062a008c26081a70c1a178c34d84650059008e2be802300562bbc967896d15da32ac6478c930aaa32220d3c39f08060ed409883b70afa0ecc19186fb0dfe335c801878d08ca24a4838869b12f225b44dc405d88220d741f683e9129e0b641ac835d00ba016c12b405d8ca6179c30687ed244e41e202cc05f07020844026805d00b2069c31d80d304d610441db80a909d24ecc1d98afb00be1ccc1918ac305d502ee13584108153017c39983b3076a0edc1c0832303b622dc0548211009a018406c80d30c7602ec02c81a7276a1194175845f005a3ec420842eb86ba253c12bd35d0059069e1ac8257082102ee05d805f0152013406982110e6611d4237860d0bd233fa05dc3b7076a0ecc0ed88b700be02a431d89c88153076c45b805f076a0edc4be868d03b60e0408b81a703b602ec05483b3076a0e7c06c833b00fe176c4bc822d8a924cda0d3c1db12fa22dc02f8733076a0e7c1db8323045a036419d910d18aa076c0d3939f0a7a16044fe86390c1a4404382922709f2)) (q (ReplayFast.packedGroup 6 0x50c76780971c15286e22390b08a83150489649fd8dca45da4e9d3651c092726063832e80ef075c03b48e191c203824bcc7730d3516262c48e1a929f196c145867e8b1327244bc8e17129e384c01d858908fa109442f85a913a6388432d828b131e1ebc33f49d393a6385400b89fd224e35624fec94f1c2607a44e98e15139225e470b803b08fa109443087d9197632e4144807d1f7604ec19582a10ee60f424e9c0a31ab2005c4e989bd1c41274e4e489791c2e253c709803b08fa4ba24e7c77305563cc24e4ce17129e384c65d8cb90bde17dc71089c90dd2385470d87731e620aac0518d589393253c7098e170bee38842f7847108be32ec65c87730d29271600b801f00cd253e4a78d59054a26e622f8017010526b63b982a71e6126261538b7c929f253c70b89790161253e6328e1a8b1311c422f841d0836119c65d8cb9129e26246ac89b91bd627244d689c5067a1c2c2c489b1077e248c52381430bd126b64e489b91bd6385c26b89ac939326e46f5894f1c42385c20e8e130bee28ec306873109ae28c24dcc9891ab2253c71089b902f638744e48e13052a26c41e2876d149127264dc817b1c3a385c19d89c509a626b24e2c02b002e44e24dcc02b002e00a44dc833b01ce134489c89ad9c2e26246ac8035129e388424385ef0852217c2d485890cb626c433f8299041e26b470a49b9929e388470b841d002e00a470985f714761834398873301cd26264a78e211c2e107400b80291312384c2fb8a3b0c1a1cc439989b924b637aa4dcc94f1c42385c4c48e130bee28ec20e860d0e6627d43988a31018e1364491817d1c39262670b845f0056005c20d8abb24560a9470e81771bd6136451884e70c164e624a7c9891362253c70a82851ab2385c00b841b197632e43b98fcb26ea3cc46f58e1d09b242bc518494f931211c422f8cbb19721dcc4a7498993120a8470a498985a226e44c449c18e5a137a4dcc6e314821b7c70d49ad85ee26124c4ce151c460b2415a89d692fb11c42378765149a1b043c98729148925e670b84191c32111470d494f8dd21a6a3b9c7730ef21b0237dc2830df524fe11282df266524a611486a910dd23f61ef9067031e200442248c5844a0b6c12348b78a5a129c8af489389b210542af8885111220e442d8657218e290a43ac1070a51201e2a481328feb122c3b689d314691fb6135831a8eef015422680688e131d441ca459fa0c238520f1c59f03c51c1e710809d1e091c0e04e8e20816b02d4023817b0676136c073470188e61ddc88846ff88fe2b3c25f46fb856a2302346c04127251a1e296848b215a1db42d98653a2ba22ca2f4c5e91d563ac404e8dfe8bd33ac46ff85e90ca646c45a1826b007a489c7578ead1d6211143298ea923623ad49508eb70dce4a1c157931e8ca737fc75886530bd103ce07981168ca73ab444d84931d664a6473484d921763ac48d88eb5090204ec2e190ab10ba3f043b685668bd3025c6c145e7806a051c299919a8b3f0a349824589851a3882128c0b704a1161e18f83d91f4a15522bec38919b115761fa928a8aab1c6c19645078e4e232227fc72907063fba266c89f105911d638f820123ee092a236c4c723d111a63af90270d351196155817d0efa4dda1abc17d24050d5622c84530b5e134c2ae4325864a014c02892c8864b0194033825b1f2d0c7624f849d1ad50bae6578d3884f315b426f4215888602c20fbc659095621d20d0c25705d60c740fb825704d6068433582790429068612b826b06a606843508355059e004496f8d4a863b068435082570e0e1be41aa936323624d84306862100221be41a4826b121e193213cc005063908560d08d4b194a1b3c0fb80110e0e1be4191860d192a17dc2328c0b03fa2e7a0fbc25708da09e20d0c1a103ee11b464e41f78342085412b41a1834232bc6a58d4f04ae46c423a8ca4834319ac12b87070df20d4c1ab81f7064a081c6858cd108d232949b1860d1a3a17dc1458807034233e40c1829f16b911a618e832584ae1be4384800508d20c94643849f1a6a1314645832902de3c92262c487098342ac42d887b262507de12b8d4f040e00140fb4475816212bc936446da6da34e2234cd0f04ad0c9612b8d39000a329218ec2071a16024c668425784ae345c6938207008a477a12bd1df1a42349c01d93611a4a095c1408207195e11140b9865b0bee34ac3b692c285b330a46418c3084af0b646938d3103e61c1c37c860d1a42477c00885f705162f7c10384bb02e23efa008c011063a0a14192825705b319ac16c4325863a095c0088325051a34c2192c31d00e600441498d02863b0c746a5825700220a041438c992472081c693431d864a19ac657831d19490c9612b801108d219ac65782831a4d095e0088257064a19ac6578d1d051246c4652432584ae00446a5846d064a343c103446d84ae352c0088469051a3252234c0110516352a192c28b1a3909e610a8c9c84af0044140889284870a3464e41e78c1e2302008c257002209e4652829f0022095c13c8ca52362352c9b18d1d19a2090c0f387070df20d541a9892f1a7217dc16782bd174d09e612b8cd1064a09e46a543258dd2004213cc27900210c765cc8d1c84af095c657820700220c742348325000a3df464a446984ae090c9b78465995e0c9e22592a0863b095c1218caf040e) (q (ReplayFast.packedGroup 6 0x26845e186e311b6267c3c987a9134626441f6878d0f2247bc3a687630b0a165c4a28983131a03c448a83870a2223b248ad069035a076457b891491b72f0c4d0866b08e2117c3158637132e1a744ca85e50e2e17e444f88db07120ee41d0891513061d443b8855b19b2262a5e1c9a108e2117c4cd86950f4e4dcc4cf4bb997862ee44d04bc393360e145204bc18a0628c25dfc7ab0f622a525dec9070f5623da5ddc3f715952ee63d3899e976f26843cc89a2976b165c27a4bb383b6018a5d8c743175f1d5c360455586d21552364c47108ce1be41c282bf0d912eae0628e849753297c530879314c52e9e15a8afc974317f44eb4b9f96fe26825cdc63f042d2e4e13789ec970f2ad43cd8ab8970727a44f687a713e12e06238845f0d360bfc5b94b7b96f62ada499c44312652dfe4c287ab133d2dee55a87ab14792de65178a5f0f5629825bbc2d108e2117c80d86e916ee06844bc4b7788e2117c150869b0e821d0c68d8b6116ee2d645628abd0f3e29025bbc2a108be005c1de80870512327a5bac75716b101360268f5f0baa3bd25b9cb5715822af43d58a4096e32dac54a8a990f4e2a425b7c94112722db63d3893c96d72dac56087b315912dae3d687a915792d9e5298a610f5a29725b2c75716c72d64562879f15792d864e689c30f36271a5afc5cd146d2d665ac87a30f6a2b325aec79b13e52d6e5ad87a30f5e2b425adcac50f322b025acca4d0f3629125abcb5514921e9c5224b558f6a1ebc5644b538f6a2a525a8cb510f4e1ebc49e81d914892d464a08ac903b21ed45244101870a0402590c46f16412d3e237846720b616aa119c2330c412d36397821c969315bc06b84e0968f1d141ae83610e860b143644b4388be005c04183b901012d064778917018226aa4d6c609135925e6238845f054225e259ec73509c92ce602784471e5d15967e18564966f29a4539852188361064290850911f647d45324b35851649aa594c03f25691bbe3778d6e964f404444c9236962b0d3c82c443b80aa10ea433c86723912c4e36c86d31ead2c465898b110f4e2c52592c533028a2082591c5d71fad2c860148133075a04e258dc15b032e462251aca3520863a5a58bc48523f92c3e24291b2960312148d08a4295ff135c74f4afd9e820acc726443981f210e256bcda7089236a20d5d06f110e12042e4876d03564272394c0c515dd1be61c2830f20d109ee4e481b304f51bde77585c31dd11bbe6ca8d990a7636822fec9f10f5627b22c9d265004e044a266c263008201ac7d58381042d0dde07c80f50b550d161b6871f04020cc423a882f068a0cce3e48108862f03b41ec883284970ddc125916b251104061f48303082101ee1c4807b121d012e38d81fd065a45ac02540bb865a13347c3407b8e521c946038c4700f62e1c05d862b1892089c1b58ad48177164c60a81010e46313c62580bb03b61eb462240bb989601ec5c3870d0e52301c3928c4702020e3c2c98c150e460bdc100836b0e4e02ec57f83308177311c6278c4b0cde30f405e80c7022e2c9c02883b911ca1a5c26b8f2080f71c8c2c98c15020201ec0ed8c45189e19143d68c4a80f71c9c61e8729180e02ec59380c70202164c60a838f0e4a311c386807b0666080c5e183090c8a10443198c4b07d20fac624831717ea2d9435281b105ca3bba05dc1010b2630540ea85fd17861bbc1c780ba80f7209c41687cb114a227c46e807a8ddf0fa41f38b008bfb164c1dc8c1480f7164c60a8101071e1c9462386450c6617f46258c49061201ec20883e917e9164e3928c470e52301c3918c4f06d2164c2aa82010dde2e1a2c9c723189e2b5c41388a50b262d940808723189e1ca460383690e4a311c37b82010f5e312c3158c490e7a4824113842b0b0e47d40788c408ddf1c8c58b459382021c8c6278729180e0da41fe838f0e4a311c37c87410b26426c05e86ef15af2c3c5c346ef95fa11d22c9c1d1163513de86d859282031bbc60a8ad702022d940da8b2082031c9c61e86f70a0a310408085151889040608084f696431ca46038727187a1c8c6279183105e1f241b680c501da0422377c729180e2b5c1b68727187a03143928c470e46313c3868aef105a1f2c44f881111ba17f41dc83a1164e30342ad87510ee219bc62586450c562e1c6248201232117f63928c470e52301c3938c3d0e46313c3868bc30cee080c2fd85fd0dde134c3b84b1b988a30543d887b7189e41b46264b0196022fd258cc49d24c52c5e6278b0f8c8a1ebc6254b0d871a3eca585c71f06592c165ca91f0960309bc6064aff905a20441274afd844608942ae8bf485a718fc34b404b85a6012a30ac3710bca089c100871f065a209c41688a5113e204445c86150bfe17ec12388c50cb2128c24382e7210e494c3404153a49a054c3fd884495f739cc4e98d8c82ab054c4e9815495ef047447e4af1840207d2577c36d00412bae2ad8e7295cf031c06188f2926b245448e820112691bb681e89d30dda365256ac71f0e0308049b446ed827a3622300c3d7044a0dc487e45fd8bfa1bb430042358efa08d2334c7010cd108d67ef870104692b3e0bf81dc952f31bc63887ab183d274e0a189d3152e3afc563c0951c112a5e4e98149028617a47638005262a3b4a4e9c143152e025c4e94ac38d9649e254bc143012e028c7014a35829e) (ReplayFast.packedGroup 6 0x2b42347cac9159a1e5c54a4607870e01a22fcc3e9058911065038a090f36283a0b3ca7314e21e6c53c4075849e110403a824116da181c0b387430bf229045b982df0daa1dcc34989d70d7a34fa2fcc0750882181c52283790e722db40b38b770cd61a4434786e3149228ec4ea87a90e1e256451b8701068630cc9258a3d0ec6165c11385e5142628cc2fc83210d691c0641289d68c0f2db422080750cd610643a0860700221a4434786430c56292451d8a2f147a089c2f287010e2e17e44fa889d074e0efc4be88a5107e284c49192090e1210bc4ac812714651c061b5871b0e01181e3a0866b178e01d4120847108be005c00f86950c0e2f4e31e88c900d12db6127844100ea273e17489b08d6b0f7c44f80f1106d0d0e20e84190d6a3e22127cb7716da273a124c24f068609225d7d32d03fa07fc5014b6d96ee348c6908773175e2db25d9ca49083610645b98a410c4a1eb43ca8a3d146e29342178bb514652ebe5bb8bd296db2ddc3048f0f0c0e110403a864b175e2db434789b303fa27dc1be8fef05123f2c6d94b6d88822ddc3258baf1a42348c20d903b08e2117c34d8a5d16ce4dcc5b64baf96ee3484691841b2076181c238846f08be107400b80290c7a18e434d8b7116da2af45608793158a3fc41d98a2305560ee46d98939026e274c75e8e8f027e047406f8ee5039e25aa5b6c07504822ddc238845f08ce2ebc1dc8ee50556291c6d98ebd027e2db44a04baf802e007c5d9464b945e2f2431e8b7288832ddc1fe84410c962ebc5e98bc9179a2dcc3d7863d14c12f4e79c8419179f112479b4bcd97922dcc31e8a5c979318e431b8b78975f192c5bb89cf9e72348c69089cf174f4e9c6d94b6396c62b443d28a9896c71ec43cc8a9c96af0fcc80f49158f621edc5644711977e2b243db8a988c970bcc03a444180ea2ddc3358bc705e6348a175c50314f50b8e4c887b90f4a266c8bf89a280eb110403a87411f660d243b94075922a1104171866b08e2117c20e841b08320bac03a917f1f160fdc34c864d0c9645d41e087110f6e1ed454885971502140c586c27914e11c4620d8aa9157a2ad450487b90bca0da438f8a950bf2228c3e5810b017a1c44539872d0ada139a388c0c500c2241a03ac66b122a0bac03a8b59161a1104348841d05c610643718f890e22267c3238a5f156a00443b984190e8e34dc2178a828e23106c3cf89a31562273455c86470e22179453185f911461f2c7c28523141e243428b88a114f12c36238845f0d322e9c55e42eb922a110403a868b16c61104335841b0e861d5c175903a922b1104171807516ee11c422f841b130a2c3448a89b116ae1d0c8bf87570d32182481d8d19050634825abca45083610645ac8a410c8e28bc29188f723ea2eba586c075130a11043488a4116ae2c345ac4b5780ea11044c2869114820b8c1fb917516ae2c345224b5788361ecc51b85971466140c51882798e5a09e2220c2e300ea11045e488db16e61b8c3238b7916ae29140b38a4924961ea451b8597175f14345194b5780ea110446d8b5717922ebc5d38bc5959a1e645644baf96ee0b8c220807511b62dcc3718bba88830b8c03a898513422e7c5db87af0f62266c4c886e30c8630cc92589870dea165c464898d0a1e23b2171c07516ee11044c2897f05c626843d78bc485c72ddc03a8441130a2f343a0897f0e462f3c4cd87a305c6268c6908bae979f2ddc03a8441179a1d040088772979b25fc4c2899f0f6a2f164cd86e31049059e5228b59149a059c5204ba78f561e7c56886911589110603a844113ae2e9c46d8ba0974f2e9c4f9874308e2119c3b9835300220b2c4f486c30f6a18cc4f64ba78f461e7c4f4864513d9110603a8b7708e2119c2208bc5174e1d0432287730d8a348415a8d3e974f2d645d38a41149a0044371862f0ee628f43548d40978b19ac3a18bc6974f2d645e2879f157a00443488773174e271a5e2cac500221a443b989cd174f0b54691444196ee11044124afd977e1eac3cc91ef159927565248a450f261ea452691ef146d236e238845f0c8a18fc34a482595fa0af415a8e3485f73cec1598e468243023471a407591b62f145e4828107fa2ddc23784130052106415382ab07720e8409b80751e1e3c6475c8da5174e110479186d5056a197425182fb13aa246c41281211e36120c41c40758052236c5e28bc9074211bc1dc813705022ddc20c80751e6e3af40f48ba708823d0471a84a30cba013c15e8f9113aa047448d4ba787d22f2a220c47108be119c37186c30c521a5203ac07511b62f145e483a105560a041c283fd16ee11c4237845f08362e9c208835307da1d9481d86950d961b8c2204ba788e2117c2338405174e1b8c34a86290d862f2e11782c4974f10145e482ab05020ff4238845f15962e9c22086cb0d2a18fc5c144418882372c04a8e4c88833ed415a844080eb236c5e28bc905562ddc03a4bc988e2117c34d863b1e612f1646d8b77002e0ef41dd82ed178a00443b9807580ea348a5e2c9150cd611c422f86990c122f145e3c2eb0ee52f163a18d231a360a0c5b0491588e2117c322863f0d31236e015801711b6245400886910d1625ec4ca821b076e26041018d1b0ee5245648a89a311b62f0e4cd879b1307023c4cf491591b62ddc00b87430ee60eec690913b1a320a0c4bd48db96ee)))) (q (q (ReplayFast.packedGroup 6 0x2b0417786711e7d24d601580170c7e436410b48e38e4a18323a9c4ff02ee1ad233cc3c7139601d445a43c7869e01d4015801708361c8c3bf875d07860f141e387bb043e19e43d18753154a280c4df864520da1ad44ca890302ee07f42738e85018a29b23a9c3c3078a00ac00b87230f76087c22f8753111a26aa3a9c7a307860f1401580170e461eec10f83690e3e48dc45a89c3135e19144bd8baf1e3a0cb4245865b104e1a0441f88b30ea63f048db48b588be005c446c0830d6919e61a7807507860f1401580170e461eec10f877f0eae27345078679156219c449f47bb883a183431f91148cf31c8c03a877f0eae0d3c1e18a0f078a27340158749083a005c3dd8ac511c648dc3228887231e268c997860d03fa05945588eb91e3a19e48db43c78e4601d43bf802b078a1d5c22f80170f721e944e68ac5246e19148c78083265d0d3e026807512460d3c5f4893d078e1ec43d2894112861c8c8c243c797d224f41e390d912390f1e5f4893d069e0134491807508e2117c00b841b08ce00a4195893511ce037c5f589410e46139c3bf91851256291c3ae8943018a0f1c3d18e991d2e39b4140848b0a66158c446865b11692fae1958be9127a0d3c026892300ea107420d87670f32250c1e592371fe21db43938e97018a24aa49acbe9127a0d3c026892300ea00ac00b906d1192250439287af127248dc322876d043a24d478e4be9869e0134491807508de00ac00b801f00520dd43d587b70f3e1ed44a08931128624e48c2917f1f321d5c91b902d0e5a1cbc48d813312224d1c073891d17d216260dc808d0b112fa61eb845f002e06b404093a505c202342008d5f1c0a391c6f8884f0a6620ac7c28fc4869f0134491841d08362f841a7893d0f3e1ed44a189390e862f8a1a7c04d12462f8420e841b0e820d3c49887b912722f8e0088774869f01344918be120da239c2b6892b08de117c20d841921020d3c27c850512592f86237845f002e106c01489410b021eac49e850721b21c9c5efc0df09c92d3655e8ac50f262b02581c79d157928d6237872700b525f63d68930927733943ba404d809a10344be4265802e00a406f80e703b6141c5b8404d946a01d4132804d12760c2414f8ade9277270c49d8261160524ee4e1893b17c12c0e5a186b49277270c237802b00520e7c1da813715da24e435a8a6b0dd90cbe0158017071248320d3c02b002e1cac5a6404d834e099451a807508e2119c66a8bdf2386013439186c1077a1d5c5768be90d8901360d38a3500ea2f7c1db846708e2470c66a826508de107420d802907760e941de877509c62bb409b804d0bc20cbc498893b16050cbe4dd87b3138d069e51a807508de117c00b8029065e0ecc1cf83b5010e04dc5f18bd716de069c19d932f03c63b2c09f8dc897c70cbc51a807517be0ed422f80170766021c1328be317d30c0c56f4be388e2119c18a86330d852f865a184e30d6b4cbc35a44e384c24452197c32f077228d4271832f04ca117c00b8bd707462f8c1378b8306062f825f3c47108ce0fa487d4be3944e1e9c51544e389c601d45ef8a3504ca2f8c00b801f00c92f8e238845f002e119c32486310d860bfc5f0c08315bd2f7e5ef86d90d9a3d925efcf630da63da2271c32f09c60ee41d18265009a178450e89bb04de277c1818b4315bd138e197826500ea00ac00b88c90e4a09ac1dc821702fa138c36c932f1e362ebc4bd4bdb969e177a49fc2031e411c0633789be865f005c0148bdb065e24fc380850701cd24fe238845f08ce0cbc2378a47005204dc1d0915704ca28d403a841d0056005c5b881a701ce09ac2f0821709ba183486486c0865f2f6c1328a3500ea107400b841b00522f7c05e80e70a0e2f8426e832f0f4e1e545048acd1fe20f3c1848299133e1834554866f24390cbe20e841b141a2b241b7879b0e2a2b447f883cf06120bfc14c832f13422e0c306882d155a2044100893e97c328d45ed801700522f7c07385070bc22dc25efcaed08de117c0d386ed0a0e25042c087ad0bc224c25edcaed00ea11bc22f80170052037c0d387010dda250448e88e70afa160449580c51d2e1db474c47018e822bb403a847108de117c0158017003e119c0149157026e291c1d086c10e4a4d7c37e8941122e1c049a341a795da28d403a846f08be107420d802916de1bb437e81a7026e16041d08bd70ce219cc5568ac90e621e6c7f88ad095db117c00b808084cb28d42378017005209941dc83b307420eec09b8aed08220e241c38b6f01be2d0c3764aed88e2119c1f483ed0d8a20944f489f30f2a27c2132ca3500ea11c420e846708320994208835907d20fb436288250c4227a44f989e50d463d0436d8f6884cb28d403a802b002e0d441a48389070e0df41328aed16862f6a576c45f002e0ef4043937d15d92f6e9be8bd793962f564e387a7138528d65a18a34978f26ec4c889df13fe012c54c4b778d6e1baa576c41d002e106c01483bd0eea245c06f86fc946b28d48ee830f15bf005c00f806708862bb456f4a35946a26e420691dc96db036491b4a35861a25f65a191dc913b250449e87a912611c3e2ce83628e0300ac00b821f0cee1ad66e482891e411a4655286771581138e88a8dc91e422ebc144897a849f28d4271407580ea093c5a191ca8d1f1a3c3488a9d0f262a62348c79d0f52) (ReplayFast.packedGroup 6 0x1d0c3ba4413809a28ec16a8a4900ea07ec91b801101aa04841a7841d08360f142188775175e346a16ac07503f648dc06a8121069e013433b89b108260b544c2441381aa04841a78075061605f415642d5a46e05d40be899704873b6c5718da483f70354090834f009a01d420c8a4103f629245b9866f1eba3c84216804d082507ee20e841b0aea28dc3d08a4d0e861dd40be83c51a7a090c4d840d5869e00ac00b81fb01aa0b541e183c5043d03561a781fb009a28ec03a9237086227d438f80d511662912218c3c3077e292433b89b081ab28ec0f9802b002e27d410e80d50c5e20b451e889f075b17942ff42d5809a07ec51d8a4900ea10645208b730f5a1e543378a37149a3d742b18a3321b20b520fdc1f30242153c1a7804d03f60f141df83ad0532083c52489f51426261438d875106d60cb43e588dd0ee2138c52484310c95138e026841914821b6c3258bb31e6d07ee1a78121009a01d420c89b103f62924325843114822ecc3398f5c886322cc52287a9146e15bc177c517146107ee0be83c309c62db2090c34f009a01d40158017024207ec52483c3078a0bbc10b821f0e5618ec31f877f16ea2902177c04d03f6292403a83c5116a26c20fdc07505de23143a9804d03f619e451d8413085b261410081ff1229104e32286330c92290451e8a2f0f5a1e542178a37149a08162b18a3283f701d417788c50ea61d9c0268413083229145b98793246e29343b686510c5e191c31d8a3d145e28ec217842d086219dc3368675146626c409383bf075a2c844ac89f514263b2410281fb0246049484c4651809a29143d48a370f26293403a876716e648dc5bf89971476192c31186511479265e33b8201122b26c41df89f48ca3110c026807508361064307842f0ca228cc817903685df01d43a98767009a00ac00b841b05de29145b987930f52293451b82671872192c3118a3d085e28cc2cb8f830a4623da177c2ef116700ac00b86370c8a30e2177c0750ea61d9c0268a410f5a1e5451b8a4d0ac628cc86c804d05ab00ac00b82d50c9628bc324821c85ab00ac00b8bb3085e08743198a3c82430d3c03a812105aa0efc45982ef054a0a648e58fea91670b5403a87ab0ece01345df8b73246e1db44598feb06020a7c72385fd1b8a0234049896f039a4602459c075246e1db41ff918102e24e02177c075118a1d4c3d887af0ece19e41778b5b15222a94503856315020804459899a918b3c843b68f1c916719243198a5d085e2aca3a9c4191eba1db47ad4563883610645da42ef80ea19e43cc87b10ece106c20c92370eda3d6c78e864505de18ac321856304022edc4c88997130e10bc5da898c8ac7106c20c89ff141e28144fb842f176a27ea177c4191eb6106c5458ab10c56190c5508a57085e2ed453f42d58f5e01d416a82ef0ac6191433c89c3154a19dc91b456380ea19e491b876d1e3a158c3a98677175e26522b1cf1d00ea19e44bd90d9175d0bbe3d58075138e48dc3b6828b1e390b563d78767009a00ac00b801f05aa30e47c08bcc85ab01d43d782d50c7e191413089c3154a3fac5b6867707fe05c477b42d58f561d9c026807516e6271c5e2902b0bfa0b5412f8fea82430d3c02680750056005c177812107860f142b188b3043e1cac31d8b650efd22ce03a83c5009a22cc35a89c70f6e1e7c3da89bb139a270c7cc918522fe252439689a7136a146c47781d70b1122ce1e289b88ac704841a78075078a00ac1e182ef002e085c80585630056005c10b88b48ac7271c4d5897b06ea1e7c3da8715175e27344e1832d22fe20b44d3881111890486177834f009a01d45aa8915159248dc0908be917de0a644d0828103e600ac00b83bf075a0a9461c8a0d14564e942f780d507aa19f441388b3107e3f041798f3b1b66158c921911a97df07cc564837516e60834107862f141a2ab45bd871517db17942ff88a317d71f2c1964be995921e7c5688075009a2dcc4e58bd3205617f412f8b6d04de28ac0b28b5697a7272c0f98ac90f3e2b443a183750e7201345b98011122a2a6420e802b002e106c4d0821b042e0b9c39986c11fe2188c3a68a2b16f60c841ea8227048e202c407883f1066213c833826f08022e840c086b723de25ca090c07508be005c090888d911a272a5d5c41d03fa07fc5068aad0e6618322edc28b1e1d0486564879f15a201345b98519061604841fb86b7159504860268b730a320c2c564879f15a2245454c85fd0bb607344b982e10241176e026858912e616742ed451995921e7c5688915153201345b980750a32242c0eb88e10bfa16244b98b7787f203d42ce81a891c30c045bb4519820a0f1e00b801f00c50bbe1a783c705de0efc05d8a0d06d223841c6890f0e4e29dc4d7890b0c92146453049af8e4e29dc20d841923ea1924542850114c1238650680750cf22ab438f841b083226841008f211e3a23842838a7723ea2a1428084d514c20cc43218631104e2b0455b893f914a24d636688b891c3106c47088e38e4e137a470c90b002e00a453b88e1175519e620e88e28177005c00f80bb0c7e1c945e940bb8056005c55690d9141a08741c68cd90c9229dc53080bb0a32242a05dc64914c21c7c1b481f30836106432282610c6647d45608ab7150a02ec21786db1e6d0bbe1e380750056005c4e58679126a2ab410d864504c2)) (q (ReplayFast.packedGroup 6 0x107420d833f1fe10cf62378029026e1c3c099424f978a1eac3cf8ad0841b04ec237845f0836093c090cb3d0b01036605d813b08de00a406c812106461cbc1d5813717620cf4271879f118a1464127820d0ada243428d8a788a3304ec57644e3817604ec22f801709c60f0404344e3809a0c8c3978bb1149a1e7451b8029017604ec23783ab026e106c20c824f0dda08342b685d711ee28c427a850514650cf603a80bb0276013422f801707820cec19e80870d6a1e7c4d843c98cb6425c3ac433d86461cbc5d8845f002e0f0419d80870d6a2732090c0bb0276013400b80290832048407380df0e5a199419e856d07921edc3da88c51522104e3a1875700221b021e4ca330a1228da19ec0bb0276005c01480e704231cb420d84de8243013410889f502421384518851b0a0623dc82d8a32824301d402680bb07920cf4526879d146e15b451880c702410f260088d3d14820eb636d81a0867b1d0c325421188361e7c3da82110e5a1392108c0bb0276117c00b8211067a06041c080810df90e0605d813b08de00a416a8137069f28041b1433d817604ec22f801702fa01d474c80bb027611bc22f8017005204dc1cb83af010e1bf46ba8a01051a45d44e642d58276117c00b817c8423084405d421392a2031c4ae421188de117c09d857b083a106c014877b024206043a18f991fe21dd4099801119ea25ac08e8a22830329e40638a0e8243107420d821081b302ec09d804d083a005c20d8029148a048406c856d14e6060450480e7018e0846673893a830302ec0268a45024215b4539813b00ea11bc20e841b00520c8c1d581370302083448380c319ce1dd2106c72f064604ec22f841d08360e047f78775245633dc6738143193d060609d845f002e060206cc41b138203620c0c3c10676021c16a40d980ea02ec0268a45024204ec237845f002e00a406c8abd16b246147cc872f0266039c0c0824f075e021a06cc075017604ec238845f002e119c91b820d0eba291c0c083c1010e271c12780d9268a1ad20c0c13b002e00a40738180841b29cc03a80bb027600ac00b80290efe40b43978aa91412039c0638181075e087c4e382031d09060609d846f08be005c014813702fb02041274121827611bc22f80170052231454a87430eae265c00886c10e5a1cbc2bd80e714e628242ab80d5818e3a5a05dc04d083a106c1a7812101aa05f405d8181041a15d4462874304222a545f18996842301341a7812101aa05f405d8181041a15d44628743083a106c3db87b517c62a42106c1f30056005c5b987110ade08345cf821d06e22f243118b7b044e08445048a7315921c649b4420d96e618ec323862f16f22dec10688a30f9608445048555159108463d5851714ed083610687ab14ee2ab42f287130bfd08365548ac90e2e0eb20c0c20d02fa0cf40c0420d80ea02ec1a780d5078648dc0be8211041a2fa43d58aa90cee271a0c0c075017601341a780d507862dcc91b817d03e6107420d8b9f06e20f24109862317a62dec3d587690e7a089c5e289c71fe20b9c513824706420f54405880f107e20cc427826f20ce10045d081810d6e2bf44b743c98056005c61c41f58cea1ee43d18a9c8177035433680bb079219145ad40bb81aa0d3c336817d21b202ec3d781f30056005c61c87250c4a23244598905140e266c55983730e3607d21e4c17d069e22cc06a834f0cda05f405d87b10f5e04842718a90848700ac00b8b9b043d05f6090834f048605f40bd84fe82fb090c06a834f00ea117c00b817d0f560f0c1df888c82fb090c090834f00ea05f41df82d58d6a271a121c121069e013403a82d5082626345b9923707922b245048677138e05d40be8a0516fe080412143c988260b542f7898d069e048406a87110ade1cdc0268b7300ea107420d87ab0f3e2b447f8817d07921464502c30b0559263620980d502420d3c2ba898d1357265c5a98a90932f1ee43db8abc931b0354209834f024215d446289158e86107420d8be2918b231454e879f152923163db87a5159922d64c887b7133d104e33684128ea726443d289a28ceb2b143d28a908cdb1d04090841d08361dd41a48fb28c97107420d877488270b5406a804d082628341b4871f0c9619b44d082010cea18ac5f68ab68ceb10644d082010bde10745ad8ac10c9e0bd47c583191e1d19b63258a6101aa04841a7866d0ade29dc3228b5b0ac61404542466d95321ee43228ac08c97192c32489a08c9703541b4807504023c84321863115822adc17a86cd1fb9104e16a80d502420d3c209864b0482005c00f905c8ca309044e2464b8f5e281c100855502ea20b476d881107fe0922209c0d50f621ebc090834f08262d6c548899b09c7158c2b78649150229c42808a5c882703543d88121069e19144c88bb70ade190c2b1898b130e14044c642d581aa04841a7804d00ea104c16a84310cf22ab44ca87af0c8a2a92218cb73173e18ec55687ab1551104e20e857508264b74216ca8b0f6e2aa2209c41d08361d0433c8a8b0f722f8c55242d581aa0b5455687af0f562a94554864314ae0904177c017003e3e0216ac241009a01d400b801f0cf22dcc0fdc63900cd03560268075083a03540fd860d0cf21cac398864b05de29120fdc121069e013420e841b147607ec00882d5149215d451b8413130a1914522879d149a) (q (ReplayFast.packedGroup 6 0x4663d580db12de06d41b983d9049e0ff45b9884f08020b4480a83fd05c22e8206dc24f0e220ff45b987ab08320fe40e68afd0e1e1674093917b0d6e289c5418b7b18d22e845f983210452036c483837301de20d4421924d0232068a06dc71116ee093a06ac7ab07fa005c014813b01aa02f416a8b730e22093c06d80df120e43bc070833f037a289c1ea81b312de0fe42ce917b024106ce20d811d02a6153c26f40db82760b54388824f067a0ff45b980bd0f5610640a8896f03660d1c1ec80db0cca282410e8a83063e0da40108a270e7e03c441388290ec60d8c41987fd109a30cc2c2819108020adc5d04347836602f409d80170052039c539833f0ab6289c1ea811d02a50b5609d801700520b5428390d901cd0b5609d801700524a9a090cb7b02421cf409d8711049e0cf41fe8b73017a1eac20e841b0a9e13747f88a2706420f5410e80db120e0dcc0de8153023a25bc57e90cd0d6e2a0c5d080ef04520ccc1a3421d817a04ec00b80291412037c1b48021104e20fc384896f02a30fe40e8935482431cf4127871107fa2dcc3d5841b09be2e5439a917d186628245418ba1063e0da401083d70452209c41980f112de03661fc8f8c81ab035410e82d50f56138406c81211411036609d8711049e0cf41fe8b730f56106c20c831f06d200844138431177a199454184e50e7e1bd43988c3315522e841eb80d9173e18bc1c58b7b02a208a4419443186d2008441787c90f561c44127841b037a13948be8a8301de042216ac13b0e22093c19e874307fa2dcc00887ab009a11bc22f858114e6156c5768d7b0a3a0b5474489ad1d4e00149c342d59af60ff45b987ab05aa3a9c3748ed685ab07cc12783fd16e6013433580050bee3a4c554843105b640bc6198ba0843b035409d87af0056005c27184e121b20b542ba863d0c861924552821d14e2281c4cd82010ab63a222bac13b09c6138422f8575149e156c87b8d7a8aeb1ebc00b801f071e019a28cc04d068229a431b83cb883e2a2a1c7c04d0c7e191417dcaa5083e29c216ac0d521b204ec27184e10f5e106416a858b0ab6051c5388a790c56190c19e856314de293c737842f14c90b5609d84e307fa0f4416a82fb037e39fa17dc04d08323a74238845f002e007c17d88db088e2f3482e869485f701cc753800505590b5614c938681ab035486c87ab009a048416a84d714e50b5620d817d8e6a139a090c13b08de117c20d812081ab04ec3d583fd009a11bc22f841b083203542a7857f0b02138c5b9824f14120cf418f83690e3603045de86651506139439f86f50e6230cc5548ba107ae03645cf862f07162dec1148151106620f441388d7115615542fb877110de1d443509129144d054607580f1022e07444b740d987ae1cfc1b4831f0402089416d8555104e20a4419884d01d603c4200896f035a0fe499340d58f5e035427080d900e9042e4ff80c714d1036605d804d11921c3439286450c56135c53689f9131629bc1b48af081ab1eac50480c709c229ca05dcae713f2030447d407594e2031c503404d80ea02ec09d80d901aa0bec1e5817d09c648dc0268ad10eda3a5c2708180809b036406a817d009a2d6c31b80bb02760f2c27182fb0f320f6c5068aad06d20e3c48581bd0182042c41788290ff6213416a840102324e2c0a8438f81b203540be804d16b618dc55682fb141a0f2c05d802b002e0e3c28388c914ee26bc90680c7176e0804742404d817604ec06c817d0796138c17d804d00ea29244fa92370eda3a5c06080c711ee141c51844e996c629345248797146d0f360fa8a4d0f4229020bec17d01b21d0405d813b08de117c20e841b21020d243ba417d81b21c8c1e580bb027601d4238845f002e119c3bf8a4702f90f2e17d80d9017604ec00b80290701035617d80d9017604ec00b802901aa0e06073850701bd035602683cd070227d452480d9017604ec20e841b09c60f2c7f887271462156c06a43cd81b202ec09d807508de117c391875717621dfc1a490808703036405d813b00ea11bc22f801700520bec1e685070b02039c1c080bb0276005c17d802901b20f3428380e708be11bc2c08a0d14ee031c74b855715320cf416a43cd879a02ec09d80d905f6005c01480df09c601d41c0c381246d138e237845f0836160439384e487031db405d82fb0276013403a838107a21bf477a829f07fe3faa1e6c0bb02760bec00b802901be013422f890b141a06f40608e7907960d8c500893705a90d061a08ac10f722a621a0c7af0f622a4217dd0d901b10836462905681b302ec09d804d01b208345228a490f261ea45268a37067a2d5c05d813b009a083406c8a49148a1ea451b8793149a0cf403a8b73246e1db43b4846f08be13a44ac89d50dce1adc4eb82fb0b020f3405d813b009a03641e5820d149229143c98a4d00ea2dcc91b87690eda1ea451b833d09d225644ea83f90b3a0d0437a80bb027601d422f80170836139419d808109c513a6509813b08de117c20d811d072a3b2442283cb0b021fec0aa81af114223da106c0bb0276117c00b8081017604ec06c8711049e0cf45ab820d01b202ec09d804d0795083605d813b01b21c44127833d009a2dcc03a820d067e0f3419d84e323de23845b9820d09c604ec00b85fd104a281428c84e921122b7a28cc1dd15bd138e37382ac867f) (ReplayFast.packedGroup 6 0x7ec53b82471592283438a836f01aa29243c0824b169a093c5568201062e18b455b85e52322202c40688a5110624a445c85fb13e21a8433583070dd50c5e56482e785ce2ea217ac8111331093e0fd8a77048e2b243c0824b169a1a3c00b841b0052106431c87311752139426f856f05ea037a0fdc2470f02092c5a6804d002e007c127862f03f62ab420f862d14c1093e123878104962d34026824f062e2ab420f864714c10c5e1238ac90f02092c5a686390a2e2ea2127c2470f02092c5a6804d049e18e45d482470a2e2b22127cab71342089c5648a0d06de2ab426b847484971e6c3ca8ac8848f0134123824f062e0b5419890d9067228343909373155a107c1258a608673093c18b82d506621c643ca8247009a4dcc17d8a5d04971924318824a866329dc3ca8a70849701341258aad158228344d08ab706d6080435188b9114e135c414833084971cec3ca874f140e2a944cd8ab3063e0dac10085e5044e092c82d8a8109861f34413832c8497281c1258904862f0c5c3ca879715210c5e56087a11531093e3218637049e2ab41238389009a298420f8cd914ed093e31b8797049e2a2c16a864314da295c18b905b0a0229fa18bc64300d1093e3218797048e0e241278317067233645344339848e0e243c0802b002e106416a90d913f201a40ed82bf0c8a416c906862b245a276c4c58a6514de1aa4100842f1e4d01a600b801f0c8a01a218bca5305aa293a127c797048e1cec026841b0832107c529862b0c8a29644c3822721b227dc18f836b0402093c52884f920b6447407588f912b64a241f28fa4849f08041b5804d083e1c5c3a784c317d6179439d86f1063e0c844fb839f1429091e3c080d5009a2924274879505aa290451881b58c6e190c51d841f145d035602683fd01aa1e043cc84e9049e2d6c32182d50c6e298453b841f1559035606a8ad1036a1c441fe8ac906ea091c556831716f2158c5428b7308361444281890b14ee18b432388a116f62e7c08c8a0c862f2b24026841f14ee0b9e20c852305ea242a123c3fd036a03541238ac916f21064173851714ee0bd6332850d15090b9e5648b790a46242a123c1b507fa18e45b941b581aa2b4420e841b036a18fc39286250c6e26847f88ab706822b041b882f5044e28ac39e856311920c841ea8a85121603bc87e41b581aa013455681b506822b0416a8a770e3a107c53086490c62268486c8ab706e20bd41138a0d0bca08041239167127e202a16ac017083600a4283872719b20b541c18bde836b03543158ab7155a013432286431342298420f8a770a0e242c1b98119024343645064119844e2b5206dc7270369035620e84190f62035406d8119024224c45b183411f1630cc31b8a8d0dea2a2c322899106e2089c3218a530a322b544ff81b5870603744598fee8243046406a80db009a06d409082e70c860d0c180856318661bd43a687631192191418b833911f6143c5324339883e240c2828a7e862f261c5278a5711f2294450a8a5906e2089c38c80ef0e7e130c19083d51f590b9e09087af009a107420c8b5b14e22a9417d85631f161c6452e8a811566192439f84c30bca266c86c8a07063e08042aa8827105a1f3444f87690bf504863d78725119218dc5ad8a71120a158c2828a808233035406d87af009a046417381b5062e04845ad86430c6e0c02090c7af009a11c423385630e1e47bc06c86f50e9a232419c81210c4a18dc361433988ce190c31884b482431a840908a5d130e293c52b8a51142a1acc38c84c306420ce452c412185f61acc19f841f13c62654550890314fe0484510433f93b6262c53788fb14ca285c090c2db0e7a03bc09043178c9219141c78a5c8603298c558841f14f10b9e3d8841916c60d044ef812714f619141a0899106e2089416d862b0c6e190c5468a8b14a610bc90388ab1026093208cc0d501b61ec408c834113be258c322899105b60d045b1841d083618ac3218a8d14a61cf428c85070e4e23fc7f880ed143a048619086008233035408c8120836b106c39382d517c2137a090c0db0f5e107420d893916b627a44b582d50ac60f5c5388a810e7e03c40908aa50c7e1c944cd88c91fe20dc411282db120a288c0da8321062e3ff2090c7af009a107c52e8649133643641b88225140e08042c3411981aa036c026802b002e106c00f80290c8604645f089270c6e4d1c20f88e31255046606a80db0c86046409042d5883615bc4714121803e005c090806707fa013431f838d19b208742c482b793c6107c4ed421d92ce107c4ae412187fa27642c4895a8233035406d8643003e005c8d640db8f560ff449e8b73049e036c4b78119144e1d8c61983fd1742093c1f98763073a056c2c4411981b6093c1fe8b730f5604645de812106e20da45cf8a09077e271c81581cd84de2e82090c21d06420ff44b78b73039a04844e383010591048612787112496165c54180f107fa106420e8f8b16f604841ec8b7320562e7c11382e7106a213c0dc8400839b1c440eb896f07fa073210ec71103ae25bc12783fd16e61adc0e6c5891741046619083fd0f561c44127812101b625bc1ec8b7306e603b408c8835037b06cc35986b716f608a45d041b384462dcc20e84190c422dec114822717422e7c1fb937a82432dcc20e84190e7a1cfc5bd8a830d6618842cb83590f21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc86c83ce81ff26e4014839f04864df44e6834f021103be20680a901fe26e4085847108be1a6c077937c821726ec3d689c281ff1034054846f08be0e841dc83b30afe099451a80ff021600a423781371522281c5118139127103fe3a08017003e073c48480fe827329c480e896a82171eb4498810b0b163a7c36f8e9281ef2b143d68a9c81df436412140a98152103405480d516e603bc37389d481df035407787a9146e04e447b815314260c841bd8087149a02a4168873912b203b41ef80f703660f7c076832106f62dcc1688739106e20440c6898506160c140e689b0831b0dec12640f796e61a8435b86b317422dec04680f682a7021c06a8a4d06c6165c0a9413981de1ea406a8a37010e29340d681d103ae0cf45ab8020815303bc3d4808701aa02a45268a3702720fcc3b183630b2e28cc28888f703ae0cf41ce413981de1ea406a80a9146e021c52684190272049c0e88a3302ab144447b413981aa02a407787a9146e06b401081d711ee1ea406a8a37010e04e452641538a2228ca09cc51104090086014846f027203544ac8a130ea2248c1ca811d1086211441587fb02aa153c2ad8a3102a623dc12789f509c20dbc05e802082a70f7c190808701aa29345b981bd23cd02a607787a90152054c0c6868f16e224c480a8a1d13be09bc1dc89ba831b07640d28b6e82a7021c237802902a6074c0ec81330212250a0a9c3a3126102a607787a9010e11bc014813b02a602a4347824702660422054c3a103b60e7c0e9824b0f4e06b40c680a912ed06360ed813b002e00a41cf80df08be02040c68bd5140e241403c80c1275502a6486837b01da24340548a0e849704ec014846f02660f9c22f801701020e841ce8763139a25dc4f9808d0495054e07787a90f4e054c50e81a51445092e03c82d71ab906960ed82e6831b0fb40ed8017003e1adc166822f00c5054e014813b08de04dc0a9832101de1ce40d68087034a1a3c0e981db12ee24341ef811d0e120dec076884510821efc4008223031a02342fc89f2834b03bc3d483b3034a2dc412381fb202a277a123c419039e049c47f851114f507ee22f8017027602044b181df022209120d2c45f002e04ec040841b005210640e981db01be07ec0d2824511d614445da895e848b04740468d5713a637a20fdc017003e07ea0d2c13b002e00a406f894d11e2274408e80c11ada37a404a8e6a82a70c8407787a90e7206b40438153137627340e981db07da252447783df023a1c241bd80ed1086211441a880104460634162808d134d054e014813b08de04dc07787a7010e09141f681a502a60f3a122c01704de007c34789f303b607ee81a8062834b117c00b813b010201e413780ef0f5207ec1748245034a04746ab809d1b1509164ef902b132107ee22f80170276020407787a908de361c08e81a50afe277c6dc8c33172a162a0d2c1d3202a25320a9c37d0646005c1378b71169a27a40ed8743206a423a077c08701aa11c422f8a45159a03bc0a983b3138e26e41cf83b5144e24f403c81a5157a1a6c33982f11b790696137901513d9054e06a840d148903be06a8a45081a03545228a09034a1c6c0778153120e0db4577904f065a02f40608a7303e624f4238845f08362d0c1dc8175138e139c9be87310d39054e54a80d5148a021c56681ad08de117c00b8029039e07544b78133127a15fc04085590212289c1ef811d15f602f40a9410987da407a077c0d5148a021c56683ed08de00a4413883f01de241c0e781d512de04cc49e8709203e289a077c087159a106408480ed01de25bc0938a82821320bc3e48a0906da06b408480bd018a0304539893d02ea1382043c0d50f02091c347824b169a07ec3c98a45062e282404381a5835a074c0ed81d912de241c49e80ed06da02a60608021066620ba043c793141206943a780870151069638d82d1061a0c1c18789c713da267c112836b03fa0cb441688110489021e1f38a090e36117c0158017005210441d083a3070a0e1c4e38087127a267c10b890701be0cfc0fe80c10f963a0c73a8d7111ba0534149877081531e4c504874f0e7611bc0148a2707c20cc416383b9127a04dc054899f070a18bc36482bf08222ad44f683eb0d5225bc08e8ec505663842054cb150e360c7c20c836b068627b411280a908220fac4b78395023a210c2f4882b106a06bc4e480f1120e29cc3328a8281530c7c1a58387120e0304010882701520694419434386d60c7c1f48343057e2ad41c38227120e03040108827107e20cc1ca81a581de25bc541859903490b1e3c98a2706622c5450483e10e360c7c3a7873b083610644e3835913da0fa41a182bf156a0d341b38385070e0cfc163899f120e209c350822711be1e14419858501de13f454143598f260d1e4e3834184de289a19fc367070a0cb40fe899e86630c341838b93138d0c5e12380d503f61e4c522878104962d34347837d062e0afc1cf8793144e27b41d9826f138d0c5e3c981ad03a6076c0ec896f120e24f40768317073e289a18bc74f0836106457b85850b1a13d454141fb848e1e0434780d514922b240fd831714ee0cc428d890a867309bc4e5433188de119c0ed802306ee177a18bc781048e07ec127824b169a0b9e00b801f2465093e20d88a083f7091c564878104962d340fd8a77049e191c173424f9342) (ReplayFast.packedGroup 6 0x2a4043846f0836119c20c89c5070a0c3c37c8b1508222b345d483eb220a13f42868a86804b00840548087009a005c00f802505aa01a431b864301fe0c02034c02500420e240548087009a11c4237845f08ce00a403484430c9218c431e90d9121e0cbc34a870d0dea01ec1f6906901b21e3436182ff01622d0c939839d079e02f4076cbaf132a2604101897a817b36bc6c88d85090e1db49548dab02f635c203dcac513462ae455880ef141d01a601282d50042021c026806926e60c02034c0a900420e24834826b1389016e4f18995137e02f4501402580420e24054808700d203dc834826b0042040c393850700f602a41c4808700d203dc834874105a206844bc841d0832016c0768025146a0ee408587bb0c9e3e2c09887ad120a266c4f4836d0095009603480a90042021c07b838920d21d0416881a112f201ec08185070e4e016c076841d08ce117c238846f002e00940148419240a037c0bb83b90216090c3dd81e30c9e04647c5813191fe0db45e3405b883610743938ff108be11bc20c83b5076615fc02d8aed02160cec0f186790c9e3e2c08c8a1d024f09bc4ef41198f5a17342ea8aa525622bd2081c06900f62d9c05480210712021c07b90690e820b440d0897908de117c0158579020619e414c863f14d6090c392846f083a106c0148ff1076a04dc576851d12fa24e2081c04d05f61eb41e58a6880f702a40108389010e01a407b906905a206841f6874108e211bc20d8467083201ec8fa890f0c621bd47e7878d0b461b0c07a900280f700841c48cd900d200ac00b802900f603b41da83b30c9218f4070821b09fd03b64ff87ad140d01ee19580a900420e24043806901ee41a43a082d1034225e4237845f002e00a42bc80e500f629a447f8a91018a03b42c5876d12620ee408582430cf23a341018a8a81db3a9c337863d151501ee3d68a710a2a2412034c0210152021c03480ed0c8601ea076c017003e1be482e4069804202a400b801f088601a407680ff8df2019a076c63700221d040108087009a11c42378301141e1c9c1cf813080d3110c010838901520afc31b8087009a01a4268841f0602278c83486f9061a265405e89be80d3110c010838901520afc31b8087009a01a4283830113b641a437c830d131626d405ec36b009501a622180688043035401089f5017a03b451b87ad148218dc3158139147628f447b836d0c8a04644c240ed817a035401089f50e36037452080ed145e192431e8631130a28ec51e80ef86d60804113866f0bca459c36a861281db03540438a4d0ac628cc16a85011461037616a8a31036a013205ec0d5015229143d48a370bbe035452287a9146e00844fa836f063e021c52685970b3a28cc4ac80dd142602f40aa40dd81e20354522873916e6021c526841d08361d8c7f8912b18661a843598ba116f60f8c1148837115221bc2818a3b0e6228c205ec0d5010e293452287a9146e165c519859d017a2d245e040bd872603544ac8a4501de248a010c08701aa293420e841b21b229143d48a37017a248c06e8ff101da28cc07f859d12b200840d788f7049e2f0207fc0d5010e293405490d9148a1ea451b80bd067a03fc0d1895881ff106c20e808701aa293406e8ff121b229143d48a37017a248c0bf80ef83620082076c41b083a021c06a8a4d01ba3fc486c8a450f5228dc05e89230832165c0938f8312b200840d788f681bb035405490d9148a1ea451b80bd08de117c39a93b4817b03540438a4d017a28c452280db8ac6140c51940bd883603742b7817c81530354237845f035a02a407680ef146e1eb4520813901b615fc86c80bc81b7035407680a901de28dc3d68a410c6e28ec02680ff01b6040a07fc0d5015203b40778a370f5a290409c81ad13ea03fc05e41398c6e28ec0268507020728c420f8643145d02f64fa87ad148223dc05e8515146102f631b8a3b08361c9c2738645017a0d144c240ff81aa03b405480ef146e1eb4520863714761c5c3158a3d08de117c2bc850711ee19141b68af1130903be04380d501da29340548563146603fc16a8a3103ae03ba07fc0ed01aa02a416a8a31010e29342b18a33009a11bc22f80170052248c2c0855b01fe436446489f501ce1c9404080c7147637dc6bd841f012a02c474940ff946203be28288f681db02a4237845f002e00a41c480ef05aa07640ed858101c2103407f82bb01d903fe22f801701020b542378581010e436453c8943141e156c0638ed681db103420281d900520b540ed846f03a604cc1c48741003e158c08183650446407c07f90d901d903fe16a88f5142e141450c40ed8052005c070846f026603b44a888f3123a27e408e80c315d503b61908029002e038422f8081027202ec76b855b11f62574532836d01da2bbc1ef80fe82730c84495891111ce24b41ef836d01da1ca407fc73f1f4903be20280a907120aec0548109002e00a407780ff07720ecc1c08b43077202a451a8029074211bc09b863702121034026802b002e007c09c8153268e24ac20f86431249054e20c855915f6190c76b89d3017637546e781cf088a084c08e8a14827328d431b804d151629a420f864314a50426237845f02ea15fa07fc0a9081a26e431b8f3101fe07541da816d04864df44dd88ef021214544da410988361c9c27340ff810e02a420686371e62)) (q (ReplayFast.packedGroup 6 0xa406a8101070a076c0e98ff48467021c56081d5004a107420c8f89156e08cc3518bbb15a108ce0438ac1004a08cc121864114c212ec7a74243810e2b040ea822f004a090a119c0871582075411780250466090e17c91fb149108ce0438aad08e2117c34a80251e823d5c2fb82671e2d07560ea81b0844b026c77742239c823bbc0498dbe83ab07541f680d483ab00840ea4213813202546cc42099b6e024c7744205857a0ad471c41d9883a106411941d7888e3ce20eac0d5070a27c40438ac105ca119c012847108be10440ea8ac90c6618fc3618ab70d2a06bc3528f4e83ab27c456082e50f021d245b881d903a62d4419e897304960234515811d1c05074659b81d10a36145454a41d191fe06cc48341c5845e47ea0e1c1d10386071451b41d191ee071c47f40878c8e03541c28011004a005c010808715a21d0c83483ed0649073679c85f71e99035606a8021149106c6010808715a100961358024832306444e587011385064634886730ce22ab2012c021004904865668a870a0629e2075c6a51571016e29681871129009602d8aad004a2b244d080eb04020482075c05b155a009456489a1138a048416882491016203445288830e3e190c3188ac1156e24d47c3405b804a016c5644025832226843a482d1083a106c20c80d5010e06845248ad10e86009418382ff1f162dc45c089cb156e089c0759333101620fc0d891150e660ed43858ff112820cf43a68a2b072a25cc0e99022836311c420e902f0bc6462c3988a850a0629da075c1f31755009606a8a49010e2b441f68743032226841bc873905a21074015801f13e20094112912b0f1a28ac37a832107ba06c4497830d0c4607cc88a823f208203ac7d19332836327c40438ad1004a44ac51583dd0642035452483ed0f22268411283790e721d245b891ef0b2e25cc54280f105ea20da0c8c9a106f21ce43a482d1155a07344f8822501aa00940438a4915a20fb43c8912b0b0a28ac19083dd06720c345b891ef0b2e25cc542808d01e2144441a88370a06242c3ff881114ee06449998b49049e06c41008b10839b1d2420e841901aa021c5248ad1060e3e2c32641bd888e16ea0dac5ad079906ce2898520835f1b7c58941a58e4227220d1c387181d03fe3d180fe81df112c0774061820e01820c6c035274105f61c393b082ab010c92e415387da0b2a010c767004105462459302827b1214342413180624462094c53f21f1049e01a88ca823300e49a1410b890a466a081c03125c903fe3658c2c81ef050409440ef88fa14ea060c48724a902a62438fd280d3112c957406180724aea025c47321d5009601089a101aa29243738ac10d4211c422f8467004a19ac34d869505fe27c4361862515920de402584bb0c4e2982025c2d10dc2230c4078998804b0094010804b13e20354524808715a20134030806905de02c46b1808d12e6074c2ce85de80d3008406a8b4314910186010804b13e2009406a8a49009a1b9c56086d9097602c45a18d6915b602346cf81d312e5012e010802501aa29240438ad1009a0b440d086e715821d0c22f8017055e0bfc041804b0db212ec0588adb1b3e076c96d404b88be005c0418021010e2b4406a8a49009a00ac4e28443016237649438da9222a103453583b51b3235e44a0833d027a362a012c02101aa29243738ac108e2117c54c8b6b004a0c0c17f869b097a012c02dc63d1389012e4e589a10056005c556821b0ce207fc79640258dce008454c8b6b08e2119c3618633002e007c3188066804302a4010802500961a3c5b88061070e41a43738021004a012c34780a916e201841c382bf00b644ac03487a9017b287409389ba80d30094025802116e202a43478061070e41a41988a2680c30084054802500962dc434786f9078d016e010802500961a3c5b880a908de117c00b8029061a0ee41d99069113a15fc5a183870742037c09b851c80970084054804b01820e1c2ef805b061a41a460783eb169d016e0258021015203041c382bf00d21064030801f005618b411f8b430bc2177c31c841b23ea00442218087009a11bc22f801704363cc407b874307da41a42ce83650dce02c4933910f0f1a1bd42728fef0b02016c05e85f701dd03de55889cd0cee03bc8ea40c185ce012a03dc2011561012e02587a7010e009403d80c1120a158c54080a90042140c5388b49067a05444b58b6f036217a408e80ff144503060258087004a01ec2b187a70a222a02025c02501822e0c02582d103420094043807b0e8625e40108b4300d2110c02680c108ce02c40128abd015211c407786cd0cde1b645548ddb0c4e1b0a060c025157a01a422180210152013422f801701820bfc5c08bd5010619cc077c0b1041103060128021010e01ec1f680a908220df4504871b083210747c58ab501aa0e145dc8227070e241c1b38abd26d207f45eb83b9127a0304577882d10220bdc1264069804a00840548087002e007c034807b07da03dc20883850c0d012e0128021010e01ec1f680a908220df45048387120e03541c28bb906ce2af416f8225009609345eb880d077220a4077893c81ef009407b865104d6267a07fc3ed0ec60e741d1833c81ef01a400b801f00ce1e9c52e826b0f4e0084043802500f60fb40548411070e148c48240ef81822bba03dcacd0f4e2b12034c0250042) (q (ReplayFast.packedGroup 6 0x68c2b680df09cd02f61dd83b706a20e143b9911526f9023e1688021034203943968bb103b20c3418383a5011e27344f9826f1459023e05e80210f3a023c01081d9061a0c1c1d28236817b00840ec830d060e0e9406b80bc83b3035c0ec81fb048e1e843cd8a94848f2c0c54841d981ae0b440d0802101ca1cb45d88a9d158a1ecc0478acc81cb035c16881a100ea008453480e514e21e843d98a7914e6059e3918bb081af0b440d0845f002e071404080750042107420d802902ce035c1118a7912561d0c19e83b701ce10340ec42238042076e20d827882cf008420d827901cb00841868307074a01d450b89b504de276a06bc78105a2068422f8017038a020403a802108de107420d802901ae0edc1d283bb081a04dc0ed877502ce15f4836892b01ca14720b3c41b02cd076e3cd878108be005c040847108ce1d143a091c3170e24f45b086a300f232d20b3c9c102cd06ce108802081af01d4010841b1619035606b80c58e5a106c2bb84e680eb00841db807480f70434011407583661344010846f08be005c01481c501024ef4073807500f6035406292510a39031648e80c511ce0e1c15f891b074a0eec12540d580f6005c2688029038a039c22f808100b101ee03d81b300ea005c06a82410836007c20c806700c6043c32184f905d62a5203dc01709a207140d993bd01aa0904237841b003e119c20c8063039e043c27c85a312d901d600b84d10052071407381b3277a117c040807b127201d454885571af63a7c04b8df6838b0ef401041b380420ef401083b7002e134401480e708be0204010807b01aa0904237841d0056106c1d283bb026e085c08481b303b6071428e81cb00ea274c0088c970ee9072e20e841b19c2338c3ba41c581aa01ec0d983871272247c48b82bf04de246a0d9c241078d0426120802b002e085c20e80ed0e5618343458a0703fa270a03dc021011e01ea075c1cb251101ee06a802101d60bdc0d0807b021206cc0e28a0883b31dd428e41c586d60bdc0e281cb905a204412441c58e420cb20d9c3b70041042601080eb0f36035417b86cb048211c422f841d0832042439581a70c9a06cc1408699038a3e2c08041c5802e117c1408083062a4df20d9c101231a140c1dd89b682131e6c0d0810880f71b2c20e81f3076e054c03d872b0c1a2ec4349844103fa2d820a9c1f3083a282410081fd1552271c3958c9080f70edc365879b00f646340a982010a0629fa0a9c50313f501ee03d844082132ec4080c51b121a140c82d8a8681d70354075802105ee06840fd81010f361ecc54e41018d960904268841b1762013439587b31516107c529864d03a2140c21c8a7a81d707ec06a82f70d9606841208021152a12f4075815317621cac39781a7155228241008f110d7a0eec18a40eb83f62a543d08acc81ab04040d980eb04d640d45f383850822119c23891c30d8618d406a40eb8042054c0ec8109049e071412380eb0212093c5a187490042054c0e583bb16c1072e16b8e411b7e088c1d2808d00f209bc4aa81cb123d093e3a4802102a60c241818b61074a091c1378a230f3628b2123cb5d13d1042601084d108be005c12383090606020c08483a5049e1d041a089ec849f0c2418182d10342093a075c26501d62b12132c6a70d522aca084c04d138e192431f8108849f11bc20e8017083600a41db840d077a1dd407381370a3a246c125c91f04de245a123c1c500420eec1d281fb046f0d1c4f641fb811e00820d9c101009a19140d9863b1552107c3238a5e83670084080862f002208dc5d881b3206a48b20d9c0110042040411b8bb1061e0e1402684d108de005c00f80290c7606cc1de83a506ba04dc2088acb0c8e48cc18081cf03b61e744ef893103f628720d9c10100420edc0d9423780421bcc395872f03670c3c008804d004200ac00b8b4307761dcc10f937d0c8e04264df841f13650406010841d083604244d187430eae06cc4c8823700221c2c3918100846f2644010899b0f66260a0d9c0210212268c1f68743083a005c20d801f00c6076c0d185e105a206c60d08774821300845e181b1132204244cf87810366076c28d88ec8367008400b801f0052018c03b83a517b60fac07a93ae8213042402641b1809a1e743d0899f1336042631b89950c86107c4c341018a26267a06ac017064a2d0c8ef4087a3c2330c64d80971a51009617981c71dd500860438017003e018c0338101004a008406a81b107da0e1c0d1864320d22a645648111021213840d94101820203520eacabd0a062a020c8ca31037e24aa080c47103aa0ecc1cf846f16860094123824b0eca117c238869b23aa08dc0808190848f021c123424b87da07541be80250821091e00b801f00c6043c01141d583aa091c0108ac8848f00940ea8b7316e200840d883ed0ac62a140d185111215090e01a90ec846705fc55341d783ae266c1798a4083af0bdc17c898483ab021c00b801f00ce18f4010808713422b045068aad05ee0dac38f8201269a0922043c021010d040620e841b06464d42043c1d5010e2b0408082f914920fa40128bca820308cc0438ac1004a11c422f801f08ce040435f86350c52298434a8aad097607344728f10820300940438ac10832040453084bb03ae3d0a080c1d5004a095c043846708e208cc8e1864907ee2dc42b1822f003e) (ReplayFast.packedGroup 6 0x5c1fb82fd0f1a020c4e390cb0ce236ba06bc021004a3e6402681a117621c8c4b78e251db202344f683f722ea175c95940d5811e1ed4010802500c603140638f9905f206845d8872312de2aa45048075083a10640d3899f040219347c589ed0632023471240c785f21e8c026802500ea00845ac8ab1141e0b548368a790602243432480bd1345031604780750042005c00f872b018a06845d88b5920da2582062c0210e5601d420e81d705f20bc44d8820f1921023e03a8a41004a023c55e879f158a030c538856303a9030e1118024811f018c503804d004a01d401082d520da29c4482808f154a0bec52e864903ae266c05ec20101d5023e010802520da241416a8a710e461d040318a0700ea107420d863f03ae266c0d080eb0e1607cc0848693205d018e03a802106461cbc5d8806314822b143cf90d91579018e010872f06462ec403a90d916b1009603a80250042107420d808f17c602f403180751482030c1d68d4a817b00943be802080c701d404780250042107420d806307fe06c2031c06300ea023c0128021083a106c3ba802502ea342a031c0750042031403180111a164c8405e406380420094237845f0af61cb403a8017003e2ec4061820d0c8a141c03140c5837e071c49840258042117c00b802501020f140414025804a008406280d5018e035c386872d0e461cbc12082d100ea0084106917f06220ebc07281c706e21edc5f98a0902a64022072c0e51489035e0638241018a004403a8021002e007c5d8905d0419031e062801100ea00840638bb101ae1d4c4c240d7802200845d880750c8a0832063c0d500ea008439687230346008439787230e5a035406389f90a262822063c0d500421cbc391872b0e5a0314012802b002e00a406b80e7116a0c2c10f87b7085a271c539893d040601e40638d7081af00841d880210e46035406b87b7144d035e06a80210e461cb406b899f0a26262a06bc36907aa03540e3802505a21004427882b00421c8c39580c506161edc2168f85138d035603a8021146e035c0e181bf12620354010906d0239035e06280250042035c4ff80ed0e5a1c8c08ec0e5152903b603a8a3706d20044168802117622a741ed8401109e20ac10686450c6e264454582011615035e062801100421cbc5d880750056005c20c820d07860f0431b8645126226ec54589910436190c03c81ff15ae294a062c02505a20684061c075004204740b380bc81771074345860c804b02ec03a80210056005c012820d0eae0f0c05e8011078a40b45d8821f018a030c4d840c5804201d410680bd00222ec406287b70186271a062c0211376030e3bc937c817b26ac51b8a450f662902012c0bb00ea0084238845f0e460094322863f023a1d5c81c877e804b008405d802503020f1405e402580421c8c03a82571762047431b8024817b01d44e78984804b00843918075011e009405d8017003e030c51b80bd00c5030e02681f51166095c0b683c507861dcc06280ed26fa3c4c74184d91369009605d80750042030c06b801117620834012906d0385009601080d700ea00445d8820d1166191409c87530c6e06942e28024834b008454581811db208041e189fe83030b8417982e312fd04e63228075002e007c09c806281af01d401080d7176204760da81f5146d035e12b82071a16351c1ff8b5e8187008439180d7018601d452281c71529030e06b80210e5a1c8c03a80c30385035e01087230e5a035c072c1d101872cdc82d80c281af01d41068021148a2a544cb917f13da0b8437b40c38a260baa05dc0750176070c0f28d0b004211bc20e841b0052023c0618a371262039406b8bb10e1607d43ae8645026e26442f482f3128d0396010872d0e461cbc07240c380ea02ec0f281c30042005c01480c3036603840c087230e5e047410641818f4a01d40478d0b00422ec40e2894314f206040d241c588e2117c20e841b08ce0c8c5d8870b148e14744a140c380ea02ec0f281c30042084447b8923002e00a40708a310aae030c73f41a58aae39fa05dc075004202ec39687230e5e0834072811d034728c42898a44823b005c01480e7132e1edc8bf8a73127a28244f68557018e0b8474940e580ea08340108a37126229a454a89ff037e0dd43da81a5152220a48bf884d13be0b8481440bb804202ec83680d780ea28dc010820d152a2ec43da8011152102ee05d80bd80ea008405e820d148a2ec43d98011148102f683680208177008483680750042265c209820c811f1d043a1820c80eb02ec1f583e706a60d74047845f002e071404080750042107420d83b707761dd408e40bb811e117c00b81c501020084237841d083600a41d283bb026e02ec20883510692039405e87750a3a245a05dc02107760e941db808f08be005c0e2808100ea106c06b80bb039e068c08ec9c1005211bc09b8017125625740738a17136a091408e807913b6361c81a82e91315068e05d8021038a11bc22f841b0ef645242bd40bb809a00841dd83b7011e117c00b81c5010201d420e841b0052037c05d872d09ce1df40d1937d0c1a2d044df81cb0bee33b467587748347007c85b40bb8052005c06f892b136a02ec03c8c8d1ae6322c14387731afd035e014846f026e005c0d181d301ae037c495895d142e26d405d903e81cb005c014907e81af1cb400b841b0052)))) (q (q (ReplayFast.packedGroup 6 0xc36341a98d1219a20d3d07b2711069614f816515f1068e40b906f052207a432d92750eb24a1489e9197229e17c42fa876b056214bc8834191806e279a040c03501810176040805d1b2e025c70c4017802e15020c0c0171a9903ce00b80f282ef005c67f4167802e08c20a9c01722e504e600b86028267005c3ad4121802e2a6a03dc0170c3501de00b8478805b005c016405d80f601dc02e40f5a116234203bc08f2696411a02ec07b010236547f9807701ea0174373825f0532010464984810932081c87a83150586400c847810d098235ba02ec05d00ee03d412f829909020c5418d86ef08060cec7dc405d80ee03d412f829909021bbc535805d261903d66ca866b1b22207c42f85a90bee078c24086d91f4d036e240931280f7036c823807a81b7036c9b3807a81b7023c03d40c5854e47e203dc0811fe636546cf847d01ea0a8406d84910efa27f4062807b0ddd03160408d9501ea036c15084910efa27f46d080c51b21036e07a80811b2a3fcc06d8cdb1b21036e0408d9b02423684372803b1ab20a84649820704d60c542f082af09a6466442b87db10c647348d3903302fe13ac6ce85a5096246ec3c385a301b6432a090c03b09321b4c06040f5810201d203dc08104be0a74649820701ca1b9418d83150586097c14e80410c124c94923807b211d039612f829d0dd21824812831504a63e82062c03b0922111423e826b0cc217bc212885b10f648f2060c4d325a2489203acc6500e9020e6328d928103020c04091b11dfe1204060849f1de2105414f91af25562be477e8e7b02ca17a4299865b027a116c25c8fc125a5020e0608081053e2be40b285e9007a020c09d91b1235e03149558417093e048407280f51dea39e4299865b1072221441040f5888a03d429984170cb6127c36c85c922a103d6230845d1cfe02bc0998d1104be081c37390f5062a400c15782c31f26423c78480f501f303e42f085a2826703bc78640e59dee3c2c74085c301c90486027812102663bd476d820b1cf104ce0278417093e111409981390cb604f209cc1011ce904ce73f8edf051600dc02f4121882e3bdc7858e811dc211148698039015e44ca08ecb8914524b5a080c03b0516017a060c0811c3246bc70b84451c3a0a7c9558af91bd604ec0b28039020217a2040c0810181030e29686fe81833b9c04e8e188103030c08e9293018602747728445009e126420b803d278e030473b90d310ae218c2c1860f21a6217c3e280390cb604f42f4816500fe020414082a508ba118c76c85f717124a147fb91471ddd0306222847d0932105c94c81771db201fc01d881f0502217c42b87c50cb6017c0f48839096e17a48cb80c1072608b208ec09d007a26f477640c3a526385c9768e211c2a4f1c36e84450932105c32d929d1c260a9494c80c315f10426110908e820314cc06b40f1a61a45349a240ed856602a2075c53918b10396222861c81bb13642af40db8a8a40ea06bc4d30b86042a06ac879102e3ed2061c165018637aa068c7450ad1032e14f91ea818f0a1c38340c588fe120478540c3827a17a202fc4870cb607a440d885f10ae1f1441c805f0f79030629585331d8602f60598043112204cc1f881a901ea0e9c06f40bb81763cec26b8e928177134c26a8e8e814f112c25f400181a20004065408f811e029c0518e8a814f23a4047c0930142027c71c40779b3201d66c9809d1ab1019620f808a80c700c44e9807c809b105c29690948057062c2dc88948053025c71b40258b9e1714794402182ca0bb200fd007172e030200bc02b004a00843218017003e41b403240258186018c026802900ea0094180879f011e29ca012c021004a24540154075818600a40158021003e01d2012c0c3005200ac0268021003e0094539808f00eb1cac47280ba804b030c031879f004a040453c4025818600a40158011004a00843ab8f9922fe2ec48be902d00ea030c0268419043a01dc04692fc80ef030c15b804c80eb293c2818a50805300940158021002e007c919807720b618b43238063005204843cf8acd133e2ad449e83db06e20bcc11381bf200900a603a80250056008400b801f246601dc31686470c72018c00886cb0ece00a43c08bb10e5e039c05e80c5014e2aa44cf8ab50c2a2822062c021005600445d8872f004a3e643c0862d0c8e18e403186cb0ece25a44b389450c2a254205ec021005600445d8872f22fe1e0431686470c72018c365876713a227944f1861512fd029e03183d903720dd4221804d05c2023420088510fc6029c26b80b11bdd01d6012802b0042005c00f923300ee18b4323806300ea29cc4c58a6f03220dd43cf82f3044e29e41268f99101e257442783d90801023e52f841f1551018e03a802b004a03745228021002e007c919905b1466140c0ed8a308057018c026802500ea0084062802b13ea28ec04782d520da28c447b841f145e19240eb80bd1309023e03a802b011e00945ac8a450186036c518402b818a023c031804d004a00843da82f90342031c7cc8bb101861c343918a7314122aa44b7841f063e0da40dc83d914be158c541873f01e2035431a8ab501d627b41fb802b01ae080c4e3827b078a24f2015c22f0056005c10f82fd0589035e010804d03422ec43918aa9083e035c05880e481d708a4352901681cb2aa4010875708be) (ReplayFast.packedGroup 6 0x99c30481b1010e00ac21586091732477497e80cf1ac635746aa90ab093211f442d887b0dbe173c05340cf84ce00d4244811b0146380c6f784d7216202bc0a18c2b10ba04143f490b7019e0cac87f411b891238e46fa828521624144031408780561b8c215808705a209ac8d881a1023604ac02e80a1191206f415090b306360c542018193200506f608d802b010e46c4215812b00ba02846af844508fa126402c81d1037a3cd42e590d3161e217442d888110f612fc3d381d6837b01c48d88d5f02a606f46b341d1a36201640508d5f266a355a095d315010d046e04391b1005608da043c11b010e008601e8020810f046c015842b23ba092c043812b03a235747128e3b048637bc01f811107523f1c1198e3c8487111485e41d1a3ba04ac2228499010e00ac05193c51ab600ec10e412ba3ba021c215802b0496046c6b18e2b1c72396414792fd237a37d401f811107523f1c1198e5a810f10ac015824b23ba477c043811b00e21b8c32f86a1092205742a1815325fa04ac23e824d1aba38940e8803509da16dc12790490efa3f7c94a8695050207a42f78242849f484c46983f109a241ec8cc861710ae012494b424d88fa028c36f8d5b1ace472401d927910f2355442c92cb11a504ae08d842b0056092c038815323ba4bf424886e30cbe358c7158e391cb600d4244828f09da16e43be820102561a542688df503d217bc41182438aa2090a08dd2ed0235027e04f8dc28237046c015842b0497167c7c781ff814a017208dd27b23ba046c22281ff24f600ac1258e031aba38ec2998035028e035a125c02b023649ec0ff80a3278a356c01d84450932087636f80c083ff49ec3358caf093200ac371865f092242d43be81750d2a021c8ee85ef23b611f4222857f0b0216b4268842110ae217442d8871110221ec25f86df1c0638f4292853909da1e6c2c7411b80561b8c32f92ed023638e46b18e2b1c8a38241478035091204ac72c814700fa1f4c42d8a9e825739142448cd319a210ac24890b50efa396c34a92fd094217bc8ed812709da07a4431843506fe01241208616823700ac722842b00564bb408d8e391ac638ac6fa8e59051e098208dc6e30cbe358c722848909221df434a85ef1fbe0a0425992fd048500ae0158cdb005618243718267025610ac08d809b00ba0a9c0ad844f0189055e020811111a6055c7e38195252104ae0158cdb0056099c3048b990dc610ac32f91dd0236026c04e8097088a11f402e8d87018a07c40d88cdf076e4ea43f89048823700ac5cc91dd04ce1824371865f088e0a9c10e81b104a6433c23d8245043e183c73385828057046c015842b01364c5402e411b805610ac04d805d24f600ac215809b00ba025c04e8da323ba111401d811b1b0e07a409588572332134410088d327521364824412b809e105c21588630f7a469c0568a01237d046e8ee803b088a027404b804f094a1b8c20b865f02564ea429981ff1b7612c426980d72332215c3ed8863086e183c36182af0122046c9c741ff888a4e52095d1dd088a10ac04d805d012e027485a93951b7500ae015812b236200ac09582a105a2068432f86e322de09ac18d83152166100c12380f5195236a46ea8d99200617342f0819309c24bc402c93851716052c08381fd03fe1fba0c9c03f261104ae976820880574c5493d802b1e22048e04a8da8805749ec8ef8087049609140b6803f022200ac0598a25066e3f1c847819320f500ae93d91dd0076013c2528417005646d41268f491b6e3afc2998289028e41f403e87cf0fb620e4095812304ea0242126d1dd236a00ec02784a5082e02546c581e905660a0c6ea844709a6108c42f88570f8a1f6c86887bc805749ec8ee90b5088e00aa125d27b23ba092c12680950512093c7a48261888e46f2127c09524f6477424890b50efa150c7a584472602049a126c24b24f6477401d804f0dc6105c32f81e9049a37541278a01088e02b43e390d2849f49ec8ee8dd7088e4c5c869424da4f6477424890b50efa08046eb8695088e13442f78c812065092e93d91dd009e105c1258db71d7e12244e9933a849749ec8ee803b009e105c04a8d8b015e07a415982830f7a1f0442b8819214e114c50d4247a08a370a07ac447016102fe1358fb100da423405f810f022a3e5c80180f48413084c104402b80560254123402b9e9600ac75f42479bae362c015c539005509166bc80951d2108fe26c8df4846f10ac11b42399f2e01b211bcd631c8a4bf4058411f823e09da118c65f0c1207c2114c609054e083c0138b7c844f3d2c111c3a91d7d05660ac8d62844305c4879402d80e202cc016421f8d862a24162421d854e431210dc7750e160d941cc83ce8423097c402420f867605b48e0401585320052106c16d13120cec08892be8407044492c420189222aaa0fdc17b01e107d605a91430a9a4a3a00aca6b02f60cec00a41f1854e4b52071c33b02da4704071802709a2435c4c441e388fa11fc6e241db802647ca0d9c663036507660778d7c83af135443a41d582da0cda0e9c40d1645074671e81531c81072e2698e3a82ef07c40bb41c7a0de1d620dac68108b206d20e2c23f04d9070e2e5805c801b00dc00641bf88c211743c4819b0b5506d624085c309a64ab20d9c54700ed06c61539092803b00740288239042d03c613080f08007)) (q (ReplayFast.packedGroup 6 0xadc09481090b82129c20a865d018a37546b1852d030e13da062c415006a03140498e591c564e740a68289233903160498e59029a03143b385b4821300ac08441298f0604266ed80931cbd021615080d50bba01e42e0812700563d947af8783094e08cc24a8fcb08d23a540a587f3168a05947634079824e03540158f071de61e0c2538079010a3ba436a849100563c1c1738d99056a0a140918159054e3b72042c0d5024e3bcc03c84151a1a342c0158f070efa0a848b782e7018a08d47f284770cae366476e8e7d0252122414481310bd101e620a802b1e0e3c04242852d00f2099477440799e0214b4130802b1e0e129c03c82a3092a449c0428043027609ec73e407980563c1c3c182a10bba09843f682a11b3200ac95c8bdd00f203941358b4502122e741da81fd1811049e09380a504490b5e3af878b0ec201da112c2ed0f06035416b81270dbe16f4015822506ae1772112c49504490bb606a82d7024e1b7c0158ef905ce126c0158f0d17323b8c174c03b01810b6604e8e2285af049c06a82d100e9049e06a82d7024e0ba416c835705d90b9e2ef82e685db00ac6df8d930f060bb216cd1b105d2049c16b80d505b10bb62ef85bd03710b662de802b27821e0c16c42eb9abe026c6ca42e789221192093c2d701aa00ac2ee82e9024d089663982ab08d106e663982e50f220fe40dc8b68824f16f41128783024d0896173822485d3035416b802b0da60ba4112c2251c810ba636982e7a3624f02163c14b058d04a6248877d23b205a4094813885af035416b807326ca01d216cc49100560a84234932885af03540508b3a83b307646f242cd8daa129c3c1802b056a0a14132812302b214e41538eba85970ad409142658daa129c32e82b510da42420acc46917c9049e1728c7307fa409c34f824c81bb053c5478fc301b903fe01d80c11bc1035606a80ff024e49ec6eb412781aa03fc98a8f4b012a396a07fd27b01aa4c540ac8783094e049c36a80ff040a048e32e82651f6903fe09180ff1c55048e07f8122824f056406a93151e720b3424880ff1e2236dc24484151c72129c3c1877d02ea081414482cb0cba437c29585391f92205c75f81271176484c22186b125b24d4c9d142cda62a035407f8f111b6e3ce4244841502b2129c7a4852d059708143fb415981aa4c5401582b11e9d035693d931501aa0b2c0ac931501aa028c165c2d71c79035698a802b059a0b6416580a3013a03546af42e598e64ae460f40d588fa112c06a923c859700ac98a82cd059636cc6ae82e388fa1b4c077828320923fa401442cb80564c5416582cd012e38d424184910efa05d4225923d10f221640c6920109a217bc73242db812e36fa165d31505960b6c71e80a31acd0b6e04e82d7812e36ea165c2cb262a126c16b86d305b200ec16d82e3014603046b242e38da6126c6ae82df810238ea16dc09d05b20b2c01d931505ae1b4c24d8097018236e216cd31501fe0b6471280a31ab50b6698a80ff013a025c6d142d780560b361668e4105ab028c6b542cd812e02746df42cba62a477210ccf2b1e363ca42d98218858f14b413d42c581de3552161c65d057a437c132c81d0d5d08667958e2b1e523aec2d38e8681ff03143be80c50c12099c132802b204e03fc1db82a70431099630482671f66436413242bf82b604d215dc52d036103fe4b685d901fd0ade91791b503c6370a158cddb012a397a14ec16d02220fba011c023211d037624280dc83af171c0eb41f5a6b207d2141c44910cd02062258080847b1b7411e40a788fa029a08ec28b0239030622580c0846b456411a424b8f5e092a123c489048d084e04e821282571264095427b890a224a13cc05311a109de16d8600846b05ec11a42758d9e2c6209ec415027909be24685e684db12ac8924265a1fe452a131c05d1df5019e0208067099a422a0edc1db238109861308265249e3c0a08ac263066a102c08a83908047043c01190191f2d09962e085b31e0109862ea85c90b7a3c220c9cea11eea064c7b0424f802649da126ca97049a31d43da8c22849b1ebc3d687a71841092e3ca87ad1849091e01a91e284131d1c8d440d3841201d603a8c65014a034a121c3f907ea1b120f1c48303c503fe5d28c7d18de1e7c60f40e798520b6461380ff0f4e30ba023c0b3008e4e5c073423787262c6a104c2091f1e167a119c2471c8906c624281b0846317ac01f802c805712bc01541438306223a015c231028600ac1198e4f1e86026477d42338056050c02e823103e2029471b421d81360872118d1b1028600ac1188e4f1b9a024c77d4231a36201740f8821d814235820f8c09b00b9050e93d814281af112c06b41d1812a38aa0dec0951be906c6521888b01b9064e26c8b00828712bc0a14159813a359a0a1c02b262a00a60148a4b1e8500a60148d61013a36d2014c0a3005104ae24d849f1ca5046e02781871351016e2e3805a821338ac0498edc819f05bc08880410a8602cc90983f102260422043c4d90072042a015c08719b6021c5cc802b0856092c04386090cbe033c0f88157010e2e6430491dd0cbe033c0f8802b08564bf408d81591aba35549d484990072087208dcb990dc618248ee865f03e246d408d80a31bde072c71d90ab0b86053c8de885d05023f0499f91f8823708c471c8df51cb20a148de40cf810e) (q (ReplayFast.packedGroup 6 0x429202fc0251e7236dc01a8e39082a3d3401f811102161b347a784af1e864b64252804f023e3d240738ebf051a027c02f8f10813f044404f411f806a134c2e2826504de089a085c025022200fc79c8f4d02160a3408f8767013e009479c8e391e9a34a478881cd032a175c7a581fd1fd23d0a08fc16d022200fc184809f1e21042e0b68f391e9a3d243b684d30b8a0ce475f814716962cfc5828b2c804b04a40b980251ec63ddc20a84851cba042c7518039008a05c479681e9056613842e2811f206212bc7b7804f088e099450d861d1ef6215c769825d0f79047e7bb85c51d46136401c8e5d090a105462b8b2d17f6176414882c9095e28047b780ad009e1f1c50d410b9cba05cc7bb8485007a3f34088816b08c201fc140822f206212bc7b7804503be3cb4769803b03d20acc26985c5088e14cc08f810a845f00f40b5807f05023f3423081111cba05cc7bb8485008a3cb401d81e90566134c2e281df1da614cc117811f1ede015422691b8823f1054223804f0846217c42b87c5023e1ef2117c4d302162c2422389750591077e98583a7112100960948173004a3d7c245876d0db6011478d8759115a3f2472282b32509009636d812902e600942708313008a05c491c90f7165a11840ef8c630eda0a8c79441df875e0eec8058c1b05f20b8417985f717f62e3c0ef8f29045e41340a282bf1d750c4e1898afe804b1b6c0948173007a05ac03f8281008a00943b68e59065303b479440258222121c36d833906123ca475d802509a614cc3298758861317dc719867d088622c4854885b21aa03820efc4871d0e063601d85f7101104a68ea88990612358c0c68e4505261b6c6fa84d703be196c00f8e2b04ce010491382930cb6135c01a86db1c9e4bf450d82471fee217c42b885d13a617bc2d4886311021d643b381291cb6175c18241299c9e04a425085251a8a10ca0efcdf51cb20ccc270814f02b62cb20c6c3091ac6391408882930db60cc40c6809f813e006c85b418d9fd238ac2fb8cd31c9e4bf4719818d0ece215c43181950bae396c27d8129052e319c61f80490c82185a0cac16d0652044401f92e705ce077c26e840b080a243c192908f04b61904870819518cd0cc61498e5906621db42e292451c110c2636d81ad012a370c19f8d79056602a46d4804104ce04949138dcc824b196c1598dc3082a22642528a1b06120cd442f885709de1f143ed8839119e47343aa812511f90cfe04a8dc30db6044415980a91b520cf604f801b056602a485b8da883b70cec0ed433982da0ea4059854d12da1764877877f18e10cd6276830881cf0ea4886930b06c643641d5839f01cd0cce7228e591bea3824259823f0eda14cc2b28a8e86630ea446982031c8a396472d84d1066238aa0c9c76d0a9e1fd40c943318bee1a1a197cc7f186d0cb6712829525410c8e2e184d50a66051437f4321881610141b2420f8076083a148ced3028a3a8a0acc159028a382490882911d75056674d8e711bea3a1c252853302b10be662f82f918310c7e563814702110c5e28f80c8862713542698e94862312ac2518e4e8447053c0a382231d210c3e0ad82c9040a2c1a186c41509a64922185c4e117f50c266e188991436111c6294307832e056c0f043058a7a065c8d58cfb01fa4bea181cac7075206f2173c11105cd0c0626992fd048d0bf66ea81091e910bee01c80c085ef00ec06093a884670ae411942f589c208ca114c111045108fe11f8e5885e3026c71f42ef813638d2176c44b179d0b9e0b681e485cb3ce401a8f4904ca134c7a18055089a4e444c98f1115d23a42169c745087d0b3604b939a858f05a42a182c683eb02cc97181f4858f282c1f88f7324b1083e2fb820e8557196400f42a38cb6007a148c2b3250d09ee052870284cb12142698bd9088e4302130c0a5013a385a126c4af1c99092e2258243a506029a119c2c917f5089601d85f709a6083e940900683fb111c85f41598bee00ec243841502b106e602784a1088e2f6402690e306a90656635850918f506160ca8397057d056632d926f107504a62768e4e824f1b0c12190008213025472c40c585220a4c6d4401789ba136c00b409f8222083a042d3c10142025c711404b8096021404f8dd70126396a04fc04b010a01e4050808581aa012c6ce8f03012e387a03cc09b1acd012e06a804b05ce012c06a80790bbe48c203cc12700f2012c062809f010a04a4253878309220a9c0848db71b521b5416541098cba0422094c085094e1e0c24885c11fbe195c0ac8109894e1e0c20a85c1091204a41668ebe810b00ac042409f818a012c03c812701aa0b9c04f8f38818b012c03c812701aa46bc01585c102121e0c2ef80c482b332a46c582350fe635e2094c539030a13da062c491054211a43be924123b203142bc8c790e621e9c1258c770812243a042cfe11e9d012e06a85dd00f21704093802b010a04a40258783094e056424a8fcb055611a463986d51e920b1c7484159824e01e406a85dd010a00ac094804b0f0617040dc85dd00961b546db80931c71012e2e0802b1ef23d3c1ff8fe10a5a00ac6a884951f960aac752814b218606c444285ef1f2a1a5c34c86670ef23b540b2804b074a2c7a094c5c11e723d9436a83ff0f060b92062c2e518e60ff4813924b049a0b4c1894085a362021403c81270056) (ReplayFast.packedGroup 6 0x375c153820d01d235e4500861d1b1504260718d631baa105401282b70d963764375876d095e373425281b91bae1d641e488ad0a663f246c58237119d03160718d631baa32a420a8025056e00443658da9007603140158ddb09560ae42698fb502464b3440c87830a5614cc42d8dd71b16108c0ad8a012426061422181a6818b36a401286cb1bb21bac3b680c5095e49c471940e381c600ac0de8109056202543468285028d06f608480e300560ac404a8e2b0b8a134c147814700aa113410141479c9e0c0454f8147029e0c7c42b81bd06064a3443893391cb5055e01f81110eed038e17e91d5004a1bac2578293012a4bf48de83311be9035618b92d2804b009406a90b5004a4bb401281c700560adc07185cf047e072c6d98db91b7e0c7420a86d301de029c32e8d7310f2453c0ab8d86847f038c01281c70056072c6d98db91b4636fc18e803b0da603020e5c0e3004a071c01581cb0da6087a0e5d1dd038e0094071802b01032cac040849d043d038e07181c7039608ee3468f108397071c79c8db7006a009406a8f49044638e40158f4f056e0a2484141c7804a00ac06a81c7039605cc16485d70dbe027416a85cf056a2ffa0e5c02525da071c012802b056e072c11d823f2396127436f8415013a35942e4844b01de19746aa915102ae14cc6ab423f8146071a11dc1cb093a1b7c051809d1abe08ce6ad82e91ac9072e04e82d4838f009406a90b5004a4bb40e3868d01c5071e0e380e3004a0154015844d0396391472c8d631c561714269828f0407264c2708df5029e0374299830f1c11072e071802501aa071c256844d243e183c36a84ab012a1bec6d441c7804a4bb401582b081c7009406a90b5038e0094015820303962e6410f86d3005212648ee80e3012e0b7a0f1c0c11c75038e222847d004a00ac5cc821f1b724194119887901c641220e5c02501aa42d40e38025040600ac97682ed23ba00a40f18499043e1b4c91e887910b208ec04b81cb23fd08ee17b8da2843f0b6c72041c7804a03540e390b504063d0c79c802500563d3c06a8e391b6e3d2411192d909a6171408f826f09c20c3c75f4203804a035485a80250056080c051809d043e2e6415b91dd00524ea46b5844b046641948eb887901c7044442c80e2843f0094976821e84671114905421f8406027405186df004a00ac8ee831d05ee356a101c02501aa00ac1018b9923ba0ac436a821f046608fc1648205061508ce72c80251732358c01582b10daa0ea47048147059208140b68b08843f0094015820317320ac436a91dd012a0ae46ea821f048a136417a421f84520092101c02501aa071c15b91dd04061384189821f1ac638ac72c8df5051e053c180421f80560ac436a82328407009401582b106220ea41018d631c563964704828f028e0c02101c02500560ac420a80951b5237546c585332599071e93d8024836b051c0a78ebf04063a420d7c0a32789065624c823a8267127c24d8d6680bf127c6b04025804a017c0ca81b51e7e38fc022849f082a05cc7a98d33007a01bc78a803b0896134c0609199035e215c43184af1e8e013c13291a70b063d54275860f096205c487b8463037e07a4361821f0f7a0d7c1a68053015a04ca0dac05f008a065402f8173036a3fac01286d915463c3c0e3887924720a0432d8681115a3f249428e35104a127c06d84af05d9071e012805f032a06d40b98feb0db22a8c837923905023f620dac05f008a009436c819500be05cc0da8e251c7600ec2e4876d0396112c0608455162d06d60ca802500be05cc551849f24720a0422581ab8b9e1b6425f8879110e41bc42c881b1e261db40da4195804a0654725805f008a065401286df00be05cc04e8e311cc600ec98d80c0832b017c022802500be065404e81ab013a1b7c0b98aa31c4e391c3b68759115a3f247da824c835706540b98aa30dbe05cc7238e430b921db424c8449038d065636f8173154602740ca81ab00aa112c226899309c20cba0d5c6df25fa06ac22b8499253a38a20d5c6df035638a41748e5083571b7c0d58e2d044f173c07341ab8dbe172425f887909a606aa0e3c4bf038e21e20c6c18d1c510656140923880bf475402f8025174e0654012805f044e357424f844b045f036c43c88592156027c6b942278082009404b8267051a173c22580350db212049138e37093212fc43c87d110b229d48ff8a1b027613444638dee832b009402f8ba7004a1b6402f81951aba368c22585cf093e090a0cac0250db2017c04b8e25052a112c2e792a101ce0b3401440e7890212642228a3f103d017e8ea91dd004a017c0738055089a12bc04e8993058a35aa073c44b013a00a424c80db10f2216440f90ab1ab6027c8eb405f814600960128f4d1e72121c02f81731e921db402292391e220a040e6803b0cb62cd44c786830482110c458806b10b604445218e9080bf009479c8e391e9a121c6db805f1d22039c3668f4f095e3d0c96c8a1b10ae218443187d917b2469c7a584eb09620a34094ca8f00c63d242eb91a481cf00946db8f4d051a00947a68f391b6e017c74880e71e92135c71c848702163c440208267244e3d0c96c8a1b048e217c42b89d30b52218c5ec8f4b1fb6175c3b3830482173a4479c8f4d090e0734480810390be16a44a740e789b2121c146814f0eda2a3c08187d508b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c176802903563d4c1748f14805312648e2401f802200f44de800302e63d242698485004a1b2c7a680451e22073408190068023000c008802b003e014485a80291aba36fc1718dba80530044001801f005600a402a844d043e264c07790488053004402890b50006007c012802b0d960bb47a28097043e00a42e78e3d01de029c6f78877007e044443187f9246501460018011003e009401586cb00a236e418e8dbf018203bc01d8d730452368a028c0030022007c012802b0d96020200fc003004a004401586cb1c7236dc7a784ab003e42d47a5878300a21a341618f1080a342d47a5802b1e9e38e47a182050cba038a00fc003002236dc01a8e3900563d3c20a8f490b8a134c00f8055089a1a344c98f111d2213840a7830f1d7e14cc969888f015e03740d88885011207e200fcf4909a6171401a8f4f1c723d0c96c8265023e09bc7a584e11d7e088c187401180060094008801f1b7a014401484af0dd501466ae849f089608bc36582271b45007e008800323aa025c225801f0d1a0cb4166401f8022000c012844b012e47540148499003e389404f84c52091007e36582268023009459380031c7236dc7a6801f00223c443468f4325b2013c04f8e912162215c43088630fb20a5c8d38f4b09d60a346db812909621baa008c003004a3d3469480110d96042c01f81112466015402980511e860c840fe8b231e95007e0018db7006a3d3471c8f4902a2134c90088610fb2007c08a8f10803f000c7a4801f17a105460018f491e9a36dc71c92d909a612bc7a784ab0cb208ec01a8f4d082a073414a8151200d049624f82e8822b06d491d40c5893a390200fc22305ca3d2a001c1590006007c06281150d1a05cc092809d013e35ac07791d6824b05cc015809d1ac235a424c8445013e13148eb41239232036a08ac01f0d1a000c06281731ac60acc01286cb1b9a048c6ed865d022a42d40718dd6822b03140b980031b9a007c01286cb035a0452091c0c502e6000c6e68d63003e009436581ad005604566ec81251af2044419e40e397b221ac84840a980aa487c50f846d117d000e051801f018a000c16480951cbe0a1410280a909221824153877d216a26942358e5b05ae1e0c5d640a98dd60092001c4af005600d4244801f0082031401280110d9602547278cd31cba0a1432d826702ea4bf47fb85ef015237d426b8a1b048e217c42e84b30f8a1fa42a1915b24260c943218115211e0d9408281eb04f2000c81040a98222076a00fc159024603140b98025003e02a48f2802502e602a436584af089a0c740718d6b0cba0ad47da86fb102e183c45d921f212212b46b340e3804a05cc04e80a98d9636a46b180ed1bb200ac6ed84ab0df6183c226921f095a038a00fc0a3018a02a400f81d102e6009436582b1040a197404a8fb5102e22ec84890b51cb502a601286cb0056074405491d2824703140b981232395038e6d48dd701c6376a091c16b018a05cc01286cb024605dc01590b5063a02746ad8d6b01c6359a0bbc2ad02ee111404e91d502ea3efc6ad41779ac2369c0768dd0824705ac0628173004a1b2c6b18da91b9a0acc07684a51bb200ac6ed81230f0642d46eb416b818a05cc01280a30d9607440b5802b216a0ac442a8205012a048c3c18e5a82d74744054c035091202a42fb82dd101105660628173239504d60359389157d007e0b980250d960ac48e980950cb238ac94e801f08864bf426b8055132637d2070c4490645031609a8045004a04d40628055007a01bc22692272466096c317810f243e287c25691e90e961c140bb40df80764a7422b80c0818b04d401e89bd026a011401280c501be027472385c31c86126420b8cc519922a8c91b86cb1c4e068c43c819481bf04d401e89bd018a04d406f809d1cc639440228e2d0cb608f206fc135008a04d406280250d96056406f92fd01c238a49638e5481c3126436582e905f637b206fc03d0d9604440b592330036038406f818d0326115c24c8e29253a39520c9c4d1007a05ac03f8fcd08c2044423e841503be0ecc17385ad097e21e442c9199007638c495b8e00831b044423e8443088a01ac72a82410319056604e80c4826b04d48e5414787260fea09ac0c5035e04d415b80c5004a1b2c051809d23ae00e40a386cb095e358424c84450b924b120a3c31d018104d6088803f018a009436580a3013a027c9198d5b00aa358424c82f6818b031401e89bd018a04d47af8e451ec6011491c8f1b0502196c15990a71f9222b484e4135818a009436581351eee39640228328826b009437584af082a031401e8485008a05c491c90f708ba11842318b47034e04d472e8f6f1e5a3a8c027803b0b8a286c132844703d2215c7bd861d0f7a3b4c05690e8826b138418984af00221db40a383bb080a0e842058b312116056491981cf0269051e3b684e106260a0425780110d96051c3228647064a06140ac8b1d03262cbc3c4879f1665051e0dc814702b24e0a0a3c19714022c6c07e83af0b561adc0a341b992da17645c582f3182d069e0b890f7007a004408892330036014c028833721de03841908365247e07940df85d88327086476885f70325051e5fe82e11839031606291ca82133e7454740e38f060b2a062c2b701c637546b180c504ce042401586091bb612ac32e85c50d1a37340278447009a) (ReplayFast.packedGroup 6 0x5b4001805d095a10ec2758083010a1b7402e809d0d1a112c06f4083800601742578eeb0206020c77780c50896134c01e86cf244a049443d90b910fe149a0b6c00304c2000c1778ee481bf037c709412580063b640928e1481c3026c71d408580064f1a033c00301a5003600c800d010a019c070919f2556047e06e84430d1a070c02e90bb027612040d2809b01e637cc6f484990a66196c3b6830c81e71db458740e3834a17a2070c68d233e0174955868d0896120404d8e51223e37da06ec29b04be00f403784cd00d63eac95580f28113187404d81a51c01019e006803d201e021400c808900ba0374033844b1036026c42e8fc124fa069440d885b10f600f48078e07093205aa033c1a52556019a06ec1a52556026c70593351bed030e26c80c280cf026c0338dec8113467c0064085801a0064042868d00be02248cf805d034a4aac04d8df11c0a390c36c80e08113391c8cf809b1de902160068089007a403c8cf805d0136389c0d292ab1c0a02146f84089801a00f480782d10032391c04d811e810b00dc06e405f8932127c721405982c20222006c019001a038c79a8481031a112c269808504be1a3402e805f043a1b640b581af10f2016442c90d72619021622581a71036216c43d8085095e017402f816a810b1204042831d25ed038e006844b01c612b402a8209089a01b4082843b09d6403c017800d003203bc97884810b9e208a071c1bd001a0064240805f089609ac0b692f101c61b9c97981be81c709ac0b692f10896017c20a82d1034212040e692f30b9e1b2c25f887910ee21648e384211b0232342f7906b01c635b20b6c16d01de341c46341cd8896017c24092f1037f173c0df885b10f64c420dfc81b238e35c20dec00d00323594655849f01de112c2628d7a80bf126402f400d80320bac00684af193e03bc6ba8dc51b824de432d840d1abe127c64f82d1034209ac373908d25e62e446d2932f055e0b040f4820b1f2e3e446c4817f18b9003600c8d5f093e37146e586cf001a12b415e8f7d089a369499781e7243d03be16881a1007e0662006cdc1082e4de43678d5f093e327c16881a1090211242e1922504ea21e4299906f1b120ea45008d75015a00343b685711b4a17bc0714019a52603bc8d7801880cf4cd47004019803212bc03381bf037a1b6402e85d1043a112c24081af032a03c402c41cb90b207ea0dec01900ce12bc175805d27a2017410e8499088a207c42d887b02d712040b54019a526006208bc0a505b10066033801900e903be0338074803346bc033808501de0a64020831d00ce081c0de8055095a082485c844d0876487c27884f30c3e18643ba8019022e0d940bd833b08060f4200cc25f081227743118ae50031071e14c825f069a0d2c2048d14837f019c17541bd80ce06f2078c17b123203c20dec05d15ba1b3c240821d088a175425f887910b207ec0de40ef80ce0214367806705d603bc02c803f201e01749e8821d0ba2039a077c0ef05d506f602c81af8ba2065448c8a1a80cf000c0338055095a082416881a10bae113490f861f0472101c0cd817503c1019e0018067035e06e612f81b78dce4bca0dac6e70046097c02082d10342103c46a82ff04aa4be2011c25f00820b440d088cd04d2008a033c00305a206842eb81af0082097c2068175100a4bcc14c81e103360b3c1b093bf0c72019a0d8c35b202506be00182d1035a153c08f41a98bae454a08fc6d900ba068408f81a9035e06ac6e282271b9d06be02e8003233e36aa0d4c4b1000614f42eb88bd0b4209ac373840d13de488c18c411f80ba000c08f919f035106ae01e9195000506a66e28dcf044e36aa08fc00303a605cc0d481af036205cc14581ab1b820c9c08f41ab8516000c1359389235605cc20b8449035506be0d48173035e06c66ba82271aed06be2218173051606bc6e092a1023d06be14580030886175c0b98417081a0c1c0d5c0371bfa4de46af8dcb025236220d4c1731b6235c40778da481bb135408380dd16490666206938d02da04440cd819900363e7a0d3cd5b01363642074c48101d219fa08fce57012e374a07ed1ab032e047c89580fd0b4904a60578128834726f40694193881227aa0c6c5c30ba2366a0bcc77d1ff21ba47f292c082ef04e47fc41718516206c0f4921510bd05ae2ea9310817b196c930407f82f206a47f640438086057c89f807f08c202f20acce41018a1b3c0604151893e126c71e401788c6005c8b2412983d20a2c5c480370f85047e0cb9256822b1d1c169410b8da6379a081c54f0b961bda062c49f018903ee32c82bd051607a482980071f2103a6457819481c70a642a4818504a2280206ed1130a1502e640391890172093c074839b26a1030e05780390a6605040d88a4320ee06dc7ea40898676011a040c33b0b2623641f8901901f60d92029c4e102be4e5a028c4ad089a487c02a8230804b111c549401f851a3d9a008c5b10185000e008800324f64772001c0250006113400f803d02e2489c87b862f08ba487a001c01100063ce479f84811c6a127c01286cb1e6e0bb420b828323ba3cf40b980451e763c3c2ed85c3244a196c0f4915110f214cc40b8ebd046e465a00fd1dd0023004401e89bd002200f4012817121ee117400f844d244e18bc90f401f802248e41408045003e11f40b98003004a)) (q (ReplayFast.packedGroup 6 0x1bc01e807700fe254a052c49f010612b402a844d087a183c00c800d011e10ec27882090cd632bc0158d911b42112c37d8d930dd2296c0bb408f801a00ac77c8edb1b2a46c437d8ee4803312b402a844d087a187c3078209001a19ac6578003132646c413586e90472101c0cd831906360abc1fb82811422029404788c100310296006802b1b4a23046e5409d9b220ba46cd408f9b560bec6b84083801a017403cd31500050066006802b01fe36c2006c00d00320b44001827a808b0cec05a817b0435006602280a1008a00341788045001a006404d8d69255637ea00cc0790032003404185cb0c3a026c56d81a51c1d020e006809b1ad246bc731407988960062022c08300324d940418019001a01e4020808f019606940229299217617a47858e81027614cc01c80d6811f00346cf8019001a097c14c829d1afe00e497986cb1ad2127c2068cb1195e030493c84d72156377c6f1885d02ea175c18387e903c227bc6c7819b020a02bc7cb80cd0656406203cc0830032003403c84bd0976023c01e80cb034a4aac8cf8f0b0bd21874740408f810601e400c800d1962367c6b48daf0076023c6ef809d007e03bc6f18265201e374204ec019001a36bc01d847d00f212ec04184bd1b3e023c6ef84d30846215c6b48d7f0c3a363c04e8de304ca4e746e884af1bcd02760ad840d001a32c465781970a9228040ee81852426009c7cb825902160b0413c408f803200ec206800d19621b2c657817503d209ac5c8808f1afe4e349838616811f103400680191ad232c465790ab011e215c0d4808510c6378c5ec8dd0811f00648558857001a35a420a8d8f015e1ef40278dd1095e042a03cc0830032003403c8e211b3e3b8424f803d019600ec0608f0a80f300348cf8d69093e0064225847d001a36bc01d80c11bbe173c053887910b2108c85584d100f1020e00680031dd901e60b98d7f04d608aa00cd217001b003400c8069011e00349b2801880d3001400140198032028c006405f80e207d200cc01900d2017c7be8e3480d3017c00c800d1c86028470b800304be0a3403481b71c9901a62248cc51992126420b81f30902196436780691c9216dc27691c901d209d443c88770a6e14d483788631fb610cc38b8611268101a603487d110f2036a034c0031996120420680ef1be24cf403181a91c8d017e00680a1001a006471382950342120402f8e17000609ac2578157199233146658e4d1be2127432c86cf081a01a47248f671c8e05d40428e0513a6018c09886050fae248448981890f8a09dc8814069881a09ac226938900aa12b4500843d00c6183c30f87d7245208e444b87c5055e066c355827d0f02051a02fc00d0032389c02e805f1992331472180691c921b642db81e90cb6105c224829509020654074915110f217d42f885390a6e14d440b86f1214e01e48cb40698cb6173c36c8e43082e112402f8295006612040ca915110f21f44837807d0d02154c0344079908e0f7483340698ece391c00185d703a60c140318df08033025c006c0690d1a0064034868d013a00340418e3d00f21b6432d8e351c6e38ec20a844522e1027604d80690106000c346805c80d3003404186d90006027403c80bd014a385c70e80691c3d02f603c809d001a020c36c81511c4a38d401d81e2813b020c36c8079013602740018ee5024a3baa03cd29300f102a604e8eee8113027476c408380f200f40068481201e04ac04180891136124c05480df082a02fc02e81a52556047c70580bd1bed02fe8cf80788153226c249803d201e39247298e61088a46540e180a91c1a187494c8df88113020c0068079007a403c09580bf01be467c02e85bf01960a7c9558af9027602247148e511be617dc15d4089a55600f406585bf088a038471680891bd9037e01e900f0902390c20b919f00ba196c0d28e0524c24aac6f840bf807a403c0958e491c5e394c40f844510b621ec8cf816b00b902a614d8b29023d020e03c803d201e467c0f8407980ce02a40418079017e026c36c80de81cf064c18d40df8896120493c8069239235540788d64817f020c03c85bf0152003405f8d5b01be35ac2578d6101c31b6407340df8b7e04cc367824a817f026c04140798106003403c408182c20202041c0df00ba1a3406f805d095e368436780a9001a02fc099844b0105037e00680a9017e09ac06f80e1013e4bcc5618d5481c3037c346826b0152120404f92f30d9649e41418d7681bf0034054813301be356c22585b70db2090a06fc00d015204cc36c826b089616dc93c80df0486055c6b840df8896120412182831b4d02fe0998d9d017e09ac04f92f30dce0762062c16f022502fe2258dad0246206a054c00d1b8e0bac2408d5f01520a0c062868d1b8102a60548dc50a5a000c6af849b193a120436586cf1b9612bc05f8dc10886105c9ab9032818b36940548dc51abe12041418dc1095e372c3b6811c8153000c0628dc11efa02a2062cd5f09021b6414140a99b4a000c6af849b193a327c24084af1b9602146c48539031603ea042c44d00da043c135815d026a02a453e861f0471020e24085b725463642014c2d10006098200cc2d1000607fa006c083014a020c006801902da03842e8800300ea026c01484af0d1a056401d8e2480531b6471b80290182039c01c8e25253237ba041c00d0032) (q (ReplayFast.packedGroup 6 0x11442b04109819a042498a81da821308340ac404b8512042486f40338326001402e402f8066012c0698177005e02c407a844304c601547d7404b800600cc01781150dd2074c0254115822a05bc952826b0222110c30b80b10092103410e81dc822b03a410a92a4806700cc00c8003042500ce017803302ae021698a81b3000a05aa019c02f00664c540bb80f504c6015405884430dd209ac03582a1216606ec0bc403384360b440d0802f006606dc0bb84d72436401a019c1e1006601542268115010a274c14490df0f8a1f5c91d807d091248da0f0c1e1037a001401441e181ea07842eb84ab030a48dc36687830585078607a8175081a013c0f0821d82fe07ee35a81fa843700bc10d86e90d72037a10dc0df043306fc00280e8840f081401b803d235e081c04c9375035d081e8d7800d007a072c04c8487082a196425580e110a607a47f1827320a620643b3852b10b62404803815109a2442a100c9011fa201820e5c099035104e643e913702a23edc081403780ea08140d680d3040a026c01b813902d2080455781db1132004422382bd239a072c3ee4139955e076c44c801104d6026c0ac813902d31a3407d413989ae00e4083844714363edc42b885d039e1f6c3f482bd239a05fc14c816921ca267201bc2050136033401b803f0272403c04d82010dd202f407d804f03d209b41408234840305fc0c182068273033401b8011007e076c15e9287088e403c07d4037819a12ac0f380bd02b200dc10c84910dd2004432e82bd03d21df4150916f1ff23f9492084770bde04e4100844701f610ec27584c709e229542bc818d039e16b42c8421982b203340ed820d80222404104c85f0f8a3f8a103ca0b039d08063be801102b2135c213885f10ba1f143f4827f00c20e4c0e7820102d2132459e83ce840b00bc10281ab0255081603a802f805e4a4c0e842038da20aaa0ffc87d02ad05ce55d80de805f05cc017800300224c54001844701f6110c9c880cd254a05640ed9011120217dc42f85a90d9a253a0fdc1e904d90036006820483f3003497541f5801a48420f8c00d1efd079e0068ca483cb003465141e3801a376a0efc00d194d076e0068dd883b3003478341d1801a36620e7c00d1b1507360068d0c8387003466940ab801a02aa0dfc00d1e5906f60068f6e836f003478241b3801a3a8a0d7c00d1e9906a60068f38834f00347a7419b801a3d220cac00d1a51064e0068f76831b00346eb4189801a3c0a0c2c00d1ec105de0068ef282db0034722416b801a3a520aec00d1a75056e0068e9e82b300346bc4157801a39f20a8c00d1d21051e0068f64826b00347bc4133801a3d2a098c00d1dd104ae0068f00825300347634125801a39c2091c00d1c11047e0068ed2823b003476a4117801a3aea087c00d1d9d042e0068ecc8207003475f40ff801a3dc207dc00d1b9903c60068f6a81df00347a140e9801a3c6a070c00d1e21037e0068edc81b7003479440d7801a3a1a066c00d1b51032e0068d1c8183003468f40bf801a36da05ec00d195102d60068df48153003472f40a7801a386a052c00d1c55028e0068e5881430034668409d801a393a04dc00d1ac5025e0068e5c80db003471c402f801a05cc0018ca91ac6329413584ab012e11349138157010a01b40178d791b16370c08280af082a135c03c8dd920221964897885710ba458c3f48dd7019212b42eb813b243e10340f0861f033608e204bc00d000605cc6e6809702de04440e98dc3081a07746eb817f17b221a42ca4097801a05cc6e6800304d635e46e184d70072025c6d48cdb1bb244bc42b87db10c640cc6eb85d7081a05d4402859b03c1025e006817300f2376400681731b86013c20b800303fa375c2eb840d060e04a46c5408f80aa2592044c2d1000501fe00680031b3101d60068dd480bb00347af4029801a3d6200cc00d00063ba2008cdc3001b00a400c8011001a00ac726807326ca019a014c09b00230044050805d00224d94014801080bb004400c807f15c100a605180a480230044014805d001a00f40d681a280bb00440d6807480530224014800d2362127401580e50da6023a008c0890052127400c800d00ba027400180a51ab2387470f86d70896134c04b90f1002101760448029093a0064006809d000602946ac805d19761b5c037803d092a12b404b843b03660aa4304826709e220c2044c0a7011206b4006835700e9022600691b1014e00a4054821d201e00fc04440a98da600a400c800d23622abc6ad803b014e174422586e908fa065443c8859084a17bc8ec40a78032003404e800306ae3562052c0190006385204ec00d003246c498a8d5881370064006802b1ad646c400181171c8100a60148019001a38d48d88d5e812f000c00692ed0139023e00c8232811300641624083881a3f5a00cc019001a2e6401580e500cd006604d8097003201fc006802b010646c405486d30031020e006802b0da6368200cc07f0032020c01e81a30019020e00c807f00e9006600c807f001a46c46ca8d9d00ba49e49918d6e80ff01e40064019893e0034015808300aa12b4226843d003201fc047809d2362022401d80a501823c32052c00d23620224307849f014a1bec09240a58df63baa047c60f011d01fe24f8083003212b402a844d087613cc104800d0cd632bc248853d014a) (ReplayFast.packedGroup 6 0x434c8398087023204cc3b3885f015a0024295832b0f8a0594403813715a605f41c9812f0502465a005c0230126001c012813500ea4aac0198447001500960118025006e001c0238447234603fa023c00701ee069408e4037a55600dc0238447234606f2023c0f7034a047a01bc4d3090a171c01b8443088e03740fc900710ba3f0493481a5095e07d201bc0f7095e00dc0d2810a806f069401d8124804b024c00381e30046024c01b849703b6010c012818d00b60102012c0f7039e01ec32b80f7039e1b9c135854902c208b402c8025019a0abc7df83a1063100de049802302b2076c01b8043888e010625780fa806f171c07940238352017491b801f255605ac26a8007028e122c2e384af0052129432d8023034a04a200fc0930021003625780ee801712bc0784007800e002c01b800d00860812006c00b008200f4006800703450036350800b0592010400f854f006e001c0ab8131001a06dc26a8287008e13841528ba2808f04c40db80df14ce05da021c0950261007e020801f006e001c7e581b70da205dc076929901bd007e00f80378132011c021800b012600dc0cd8b99040d011e04c804909a612142e3800b008e010c0108040809b05440a18102808f12ac081865d0045010e04c800b035e0104021854f00e62aec103404380860104005804901761384243865909561a840cd81510b8e008c0a5810302ca0b240068b068087010443e80410086012424386590016418c12b84ab032a066c2e384d30046040c8b08549033e0674023805701c1011e059815f00a6044c023815506ca422c0f581668087012424386590016001c255887d008601340e0819b0206134c011404d90fa01242438659001612ac20a81330336134c89140498016072a020c00b000e034a00fc00b000e04c2005c00b0126007a017c063246d007e0058073005e001c0bb80f51efa098a005c00b003e0104024804d2556001c06e844301ee46c42e381a5024a03cc08f404da5560132024c0410016007c10292ab000e037422193c30067056c7db80328083002c35080e5001601047be80fa808301042558037000e07442e3801f09a612140ed86590046073c2a7800b088e016c0c6854900b101060ed800b003e00dc00381d102b205a401dc5c7088e03ca005c03b2556002a01dc00b003e00ec02684d32362468c02080490bee401c42f85a925fd01260d99219010901068d880d7037e00e402481a5022d00ee0058041003d002e00f8415095600bc01b80cd0b8e134c242803b0016015c0ed86e90542197415e8023039e00940c6818704ca22dc8a280fb0ece13ac03f4025819a07a401d8051045a03ec1c98025102a09fa005c26b019a00ec01b848509a6153c01785c7000e12ac0ac84e1020e052c04181db0dd20214221844701f6015415082bd00160634256843d0c1e022432e814b00761214214885f10ba225c7e086ad0d621e5408a40898bde195434b85e120da2b62042c14b020e00ec24284d30b8e12ac2118087161e217c42e8459112e200c44081d70f561e4c3d381c9011a1aba041c4d300af0824803404da362001c0ab81b7007201240714041a3620814103815b0326036c1008033834a043a011c14103064cc4934401f803e4aac008401f803e008c2a78007095600440bb889b01ba46c423d8443246e19642268029082e016c0c282bd034a04a42f0914f0065008e01b93c300b9007e00f8007095600440b5817701d246c426a814b246e196424581a50252060c0c8894b0fc9007e103805c800f000c00381ad0d420884072802e800f06ac0448007202210540d6802f00461a84042818d040a076c2d784d30cb21db445b4007834206a40d692370022008c0c2802f04be001c02e8299053a007c0b54007835a00bc12f8041246e1964008848f02ba008c0c284ab0d4201340b581c704220a6497982af000e04a48ad908f12ae3e5c31c8252800f062c25490e7000e4282026c15d019e020c04792a5025216b4014844301d5008e0d681ab0045012e0688126804b121401240318a96133a00ec4a10099003e007801c8047008c04a8023005e1a840d0804b010a0104001815d0332000c35080e5246e05ac018814f051a48ec3eb85a900ad012e350804b010b000c0028f7d01ca018e07a81bc8097099c350800300ba3df407281d30bae03f491b816b0cb20af4439828d091e00c409489d300c625c43e78767025a0a6420682708047022401140498cb2134c2428415095614cc09e8145015e012441c87eb110a0352011c02f0d1a00dc01780410342161405e800301f60664008854f056e000c2698447057a1a8407281db0cb2013c0f281df017a099c0f984ab02b21384869813d10be215c2d487db10c64af404891a70b0614bc29880ab09de18443f087df101e21243fe82490ede17cc0c78b85171a1a0c1e986390502008a024c48b03ed002e85188851112445c3f3800b019100ce3ee8865237500be01780d3005e0744019803f02ee03d48078262805f000c042802f00664c54206826b254a4e3430b844302fe012405881fa805f000c019802f03ce02f40254085806600bc00180cb0182012e01f811103321764987403380660744017812b02ae012c06f407f9fca10ea019c00300fe021403f8109009600bc03f93150065042698a821880ff042403f41158ace)))) (q (q (ReplayFast.packedGroup 5 0x360048011017a079c0ed80030086003424b8075001e056413586e70c2e23545c882af250e027c066400f8012000c0088043090e10540f380bd007242c442b886304d612bc37380fb211a12940278265086a160c0c684eb0c1e12c432d9141027a14ac0e7819700f616ac4f086bb0026006c01380b703890036004800303b6079c05e8011001a074c0c6932304d61b9c07d8617211a07f400d908b018a0332006c0090006004402181db090e105405e81592162215c3ed886304d612bc37380fb211a12940278bd9086a063427585d7096242148d2817f039e473408082af019a06d45c840098012001c0ec8009002e04ac0bb84d3005606dc006848b095e098c252804f088e006400780de80331054107810101c604c2007c009002e04ac2578263009e05dc223802b036e122c32d801d031200340e68d0b001e04c406380192532055a00cc009002e04ac01581b70916286c42f85a92139003e13384b10dce226c14d831b062a1184231800f058242dc1c391310aba03e200bc0070012076400b887d002e01bc00f8153001205dc0db8157090e135c8d78019041e05ca00fc02b001205dc00b8009036e062424384af04c62ce40ff4017800e00240ec800d801207440bb84af04c603d40694009801200348d8801f0132005a006c00d003f00ac004c0990011002e0b282a515e500260058009002f001c0d34009802e002400581a9004a04e200bd05f001700248d7800b001b024c00381e2801700248d78009012600340ed80bd0016068420a8043003e09ac25780fb094a013c00b81cf020203342f6801582f6005419d829907de13742c99019021a011200bc4b10a7a02f40b18a0b07e2067450580b302c601c4373803f066e422c0c08365005a008c02581ef096a005a011c02d00be17aa00fc0930016010c004800d03b601040c6811b03fa14e406682c7039d003600581a10012024c808815903b600340c68b39008100360ac804321621b9c00684630962010c373885710c61f6c42f87c51f6e073c05e826b095e03ec2c1860f0d861afc1578787250a46ec066857301b217b414c80b8801b05640218fb7039e01c4258854300ee195c858885d1102215c431885f0b52135c08380bd095e03ec2c191a70c1e13ac2e985290e9209ac32685ef001a033430581210062132c87a9273003e426c85b401f8532039a006c28b129e1e9c4c7400b801246bc00f4009800e002c0d3800b0336008c0058009035e009407b8103006604cc02d800c806715241168059072605c407040098126008c00580bf09c2009400481ae804b111c006400989a612142e38151009a041c0a58a39161e) (ReplayFast.packedGroup 4 0x24091400d800e00f412f93c321760a6c0b680a3027600342218d2f1f5601ac2f78217020a4aac19587ef0169003600390bb02764f0c051816d053600149558165016a003409190d30072030c42e85ef0cf5001600380a70022001c8cf809b000a05b2006c007016a13640b6400b8026002c051816d255602d48cf81a5014e003409140138136002c051816d09a6005c05a814f0026025c0588bd125fa1a340524013802e026c009816d00160a84374826b0162110c035831b062a06c491a401382da004c0054017813605b4005800f0161004e0028011a62a025a007d32325f9002e033806d014602a40b684d3001e02d427080110246000c053814b0042025c10180a5050e002a008c00d0006029a007c0a302da134c033806d01523f2c04b820325320292006c14b00c2444c42540098bee030a003c00700f20022003c00700060022003c007233e0022003c00d0012001c0f8814700d2078a006c02b0012000c8cf800900060034004800f00220574088803f05a2068413586e70c2e423400d81d5211d00460029323005d003e00484af005e00140b58029009e06e40748295082e226432d800f00ba053c7b3820b20fa061412e8128801f00240f484af0052013c252815d04d61b9c84682d1034210340ba8b91055e0b047c88f97159d)) (q (ReplayFast.packedGroup 3 0x15ac00987d30bde1f9c00b801921fe0cac08380008033001c00680a50012026c0b689330115005e00380150026002404d806502d900560038009051a026a009c007002202d400680a50cb6003c004809b0f1e1b3405484af02da4bf40454011800e16a400680a50cb6097c004809b091e0a3400880a3261a17bc3b686828023001c00680a504be3db4003825f038602840f68014801f001c004809b000a070c0508149027e053405a81230146150c14c8080801b001c004809b02da001400680b50292135c5e8400d800e002404d816d001e022a004c007001a02948d88097007a001414f92ab23d6069405a816d0146) (q (ReplayFast.packedGroup 2 0x5b424582248003001c00080970056002404d800502da003405280b104d6110c00592fd00aa003c7cd80b4801f052426b8ff90bde0a2498e400d800e000404b802b155e002a000c0070012026c247800d014a003c00087d7002a01f401a816c8003001c00680a5001e097c004809b091e001400880b5002a) (ReplayFast.packedGroup 1 0x400180d3000e001494980a2800b001c00280010a9e002c01580970006029c257809d02da00ec94c80b4800b001c2a7800b0056025c000806d014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35170 : (runProg 6 (evenMask 217) (s35170,get4 s35170 0) p35170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h64 h68 h71 h85 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35170 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,Z4446,Z898,Z898⟩,⟨(R Z1627 u30 30),Z5570,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2567 u52 52),(R Z7054 u71 71),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z295 u72 72),Z3729,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1095,Z4636,Z1095,Z1095⟩,⟨(R u37 Z1908 37),Z5871,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2777,Z7199,Z2777,Z2777⟩⟩,⟨⟨(R u91 Z557 91),Z4098,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1231,Z5100,Z1231,Z1231⟩,⟨(R u44 Z2225 44),Z6296,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u121 Z2940 121),(R Z7462 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z725,Z4264,Z725,Z725⟩,⟨(R u91 Z1423 91),Z5338,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,Z6915,Z2380,Z2380⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z4492,Z935,Z935⟩,⟨Z1733,Z5735,Z1733,Z1733⟩,⟨Z2646,(R Z7079 u71 71),Z2646,Z2646⟩⟩,⟨⟨(R u8 Z368 8),Z3780,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u94 Z1136 94),Z4676,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1969 37),Z6066,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2806,(R Z7267 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z628,Z4147,Z628,Z628⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5148,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2242 44),(R Z6454 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2956 57),(R Z7528 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z771 u71 71),Z4308,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u94 Z1528 94),Z5421,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2429,Z6944,Z2429,Z2429⟩,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z989,Z4540,Z989,Z989⟩,⟨Z1817,Z5767,Z1817,Z1817⟩,⟨(R u116 Z2689 116),(R Z7116 u71 71),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z471,Z3825,Z471,Z471⟩,⟨Z1181,Z4716,Z1181,Z1181⟩,⟨Z2064,(R Z6122 u71 71),Z2064,Z2064⟩,⟨Z2854,Z7337,Z2854,Z2854⟩⟩,⟨⟨Z675,Z4184,Z675,Z675⟩,⟨Z1357,Z5175,Z1357,Z1357⟩,⟨(R u101 Z2310 101),(R Z6564 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7650 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4354,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1544 94),Z5470,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u64 Z2445 64),(R Z6992 u98 98),(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3641,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u116 Z1028 116),Z4584,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1891 101),Z5805,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2732 101),(R Z7158 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,⟨(R u8 Z1209 8),Z5073,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6178,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R Z2882 u52 52),Z7408,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u94 Z703 94),Z4226,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1391 91),Z5220,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2352,(R Z6892 u71 71),Z2352,Z2352⟩,⟨(R u121 Z3143 121),(R (R Z7743 u98 98) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4398,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1566 27),Z5496,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u128 128),Z7025,(R (R (R Z2487 u104 104) u108 108) u128 128),(R (R (R Z2487 u104 104) u108 108) u128 128)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3496,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,Z4460,Z908,Z908⟩,⟨(R u94 Z1643 94),Z5637,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 Z2580 116),(R (R Z7060 u71 71) u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u8 Z305 8),Z3745,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u21 Z1101 21),Z4650,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1912 37),(R Z6032 u71 71),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2788,Z7209,Z2788,Z2788⟩⟩,⟨⟨(R Z586 u4 4),Z4114,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1238,Z5111,Z1238,Z1238⟩,⟨(R u44 Z2229 44),Z6314,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2944 121),Z7474,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z737,Z4278,Z737,Z737⟩,⟨(R u91 Z1427 91),Z5382,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R Z6922 u98 98),Z2389,Z2389⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z4506,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1737,Z5748,Z1737,Z1737⟩,⟨(R u116 Z2677 116),(R Z7086 u71 71),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3789,(R u8 (R Z378 u4 4) 8),(R u8 (R Z378 u4 4) 8)⟩,⟨Z1140,Z4684,Z1140,Z1140⟩,⟨(R u37 Z1973 37),(R Z6072 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,Z7293,Z2824,Z2824⟩⟩,⟨⟨(R Z640 u5 5),Z4154,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5158,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2249 44),(R Z6464 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 Z2976 121),(R Z7540 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z775 u71 71),Z4318,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u94 Z1532 94),Z5428,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2433,(R Z6951 u104 104),Z2433,Z2433⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R (R Z1012 u4 4) u52 52),Z4548,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u44 Z1823 44),Z5782,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u116 Z2693 116),(R (R Z7132 u71 71) u98 98),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z481,Z3835,Z481,Z481⟩,⟨(R (R Z1197 u71 71) u85 85),Z4724,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z6131 u71 71) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,(R Z7356 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z682,Z4196,Z682,Z682⟩,⟨(R u91 Z1378 91),Z5187,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R Z6612 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R Z7661 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z800,Z4362,Z800,Z800⟩,⟨(R u94 Z1548 94),Z5475,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u64 Z2449 64),(R Z6998 u98 98),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3647,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u116 Z1033 116),Z4596,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1895 101),Z5829,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2748 u85 85),Z7173,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z511,Z4054,Z511,Z511⟩,⟨(R u8 Z1213 8),Z5081,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6202 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u116 Z2898 116),(R Z7426 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u94 Z707 94),Z4236,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1395 27),Z5294,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2356,(R Z6898 u71 71),Z2356,Z2356⟩,⟨(R u64 Z3160 64),(R Z7766 u98 98),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4408,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1584 91),Z5507,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),(R Z7037 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z4470,Z924,Z924⟩,⟨(R Z1657 u128 128),Z5678,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2606,(R Z7066 u71 71),Z2606,Z2606⟩⟩,⟨⟨(R Z326 u5 5),Z3750,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1108,Z4660,Z1108,Z1108⟩,⟨(R u101 Z1939 101),Z6042,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2794,(R Z7230 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u68 Z602 68),Z4124,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1248 u72 72),Z5123,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2233 44),Z6328,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2948 57),(R Z7504 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z749,Z4288,Z749,Z749⟩,⟨Z1446,Z5387,Z1446,Z1446⟩,⟨Z2404,Z6932,Z2404,Z2404⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z970 91),Z4520,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1775,Z5752,Z1775,Z1775⟩,⟨(R u116 Z2681 116),(R Z7092 u71 71),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1150 21),Z4692,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1998 101),Z6092,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2832,(R Z7299 u104 104),Z2832,Z2832⟩⟩,⟨⟨Z665,Z4164,Z665,Z665⟩,⟨Z1331,Z5163,Z1331,Z1331⟩,⟨(R u37 Z2284 37),Z6482,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2980 121),Z7552,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4328,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 Z1536 94),Z5446,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2437,Z6957,Z2437,Z2437⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3617,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1016,Z4560,Z1016,Z1016⟩,⟨(R u37 Z1875 37),Z5789,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u116 Z2697 116),(R Z7139 u71 71),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z485,Z3861,Z485,Z485⟩,⟨Z1201,Z4732,Z1201,Z1201⟩,⟨Z2117,(R (R Z6138 u71 71) u104 104),Z2117,Z2117⟩,⟨Z2863,(R Z7372 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R Z692 u30 30),Z4204,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u91 Z1382 91),Z5191,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2336,(R Z6624 u104 104),Z2336,Z2336⟩,⟨(R u57 Z3112 57),Z7673,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z810,Z4372,Z810,Z810⟩,⟨(R u94 Z1552 94),Z5481,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u44 Z2453 44),Z7006,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3666,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1047 21),Z4608,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1899 101),Z5848,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2766,(R Z7180 u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u27 Z531 27),Z4068,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1217 8),Z5092,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2207,Z6236,Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R Z7444 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u94 Z711 94),Z4246,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1399 27),Z5319,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2369,Z6903,Z2369,Z2369⟩,⟨(R Z3183 u30 30),(R Z7774 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z878 u85 85),Z4416,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1591 91),Z5526,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2548,(R (R Z7043 u71 71) u98 98),Z2548,Z2548⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,Z4484,Z931,Z931⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5719,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2623 116),(R Z7073 u71 71),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u8 Z361 8),Z3757,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u94 Z1132 94),Z4668,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1959 37),Z6054,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2802,(R Z7254 u98 98),Z2802,Z2802⟩⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,⟨(R Z1252 u72 72),Z5136,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2238 44),(R Z6362 u98 98),(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨(R u57 Z2952 57),(R Z7522 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z757,Z4298,Z757,Z757⟩,⟨(R u94 Z1477 94),Z5400,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2415,(R Z6938 u104 104),Z2415,Z2415⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3577,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z979 91),Z4530,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1799,Z5758,Z1799,Z1799⟩,⟨(R u116 Z2685 116),(R (R Z7110 u71 71) u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3818,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1158,Z4708,Z1158,Z1158⟩,⟨(R u8 Z2029 8),(R Z6110 u71 71),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2845,(R Z7310 u98 98),Z2845,Z2845⟩⟩,⟨⟨Z670,Z4176,Z670,Z670⟩,⟨Z1347,Z5170,Z1347,Z1347⟩,⟨(R u37 Z2291 37),(R (R Z6538 u98 98) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7644 u98 98) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4342,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1540 94),Z5464,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6976,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3633,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u116 Z1022 116),Z4572,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z1885 37),Z5799,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2703 37),(R (R Z7146 u71 71) u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z499,Z3875,Z499,Z499⟩,⟨Z1205,Z5022,Z1205,Z1205⟩,⟨Z2135,(R Z6158 u71 71),Z2135,Z2135⟩,⟨(R u64 Z2873 64),Z7399,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z699,Z4212,Z699,Z699⟩,⟨(R u91 Z1387 91),Z5214,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R Z6886 u71 71),Z2345,Z2345⟩,⟨(R u121 Z3136 121),(R (R Z7733 u98 98) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z819,Z4384,Z819,Z819⟩,⟨(R u27 Z1559 27),Z5487,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),(R Z7013 u104 104),(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,Z3380⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3690,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4620,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z5852,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2772,(R Z7192 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R u91 Z548 91),Z4084,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1221 8),Z5096,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2220 u108 108),(R Z6262 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2934 121),(R Z7451 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z715,Z4254,Z715,Z715⟩,⟨(R u27 Z1403 27),Z5325,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,(R Z6909 u104 104),Z2376,Z2376⟩,⟨(R u94 Z3202 94),(R Z7806 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z890,Z4436,Z890,Z890⟩,⟨(R u91 Z1598 91),Z5553,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2562 u52 52),(R Z7048 u71 71),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z901,Z4448,Z901,Z901⟩,⟨(R u94 Z1634 94),Z5572,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2568 116),(R Z7056 u71 71),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z296 u72 72),Z3741,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 Z1096 21),Z4640,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1909 37),Z5872,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2778,Z7203,Z2778,Z2778⟩⟩,⟨⟨Z560,Z4100,Z560,Z560⟩,⟨Z1232,Z5101,Z1232,Z1232⟩,⟨(R u44 Z2226 44),Z6302,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2941 121),(R Z7463 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z726,Z4268,Z726,Z726⟩,⟨(R u91 Z1424 91),Z5339,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2381,Z6917,Z2381,Z2381⟩,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3539,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,Z4500,Z936,Z936⟩,⟨Z1734,Z5736,Z1734,Z1734⟩,⟨(R u116 Z2674 116),(R Z7080 u71 71),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u8 Z369 8),Z3783,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1137,Z4678,Z1137,Z1137⟩,⟨(R u37 Z1970 37),(R Z6069 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2811,(R Z7269 u104 104),Z2811,Z2811⟩⟩,⟨⟨Z630,Z4148,Z630,Z630⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5150,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2243 44),(R Z6456 u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z2973 121),(R Z7529 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4312,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u94 Z1529 94),Z5422,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2430,Z6947,Z2430,Z2430⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1000,Z4542,Z1000,Z1000⟩,⟨Z1818,Z5772,Z1818,Z1818⟩,⟨(R u116 Z2690 116),(R (R Z7128 u71 71) u98 98),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,⟨Z1183,Z4718,Z1183,Z1183⟩,⟨(R u57 Z2067 57),(R Z6124 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2855,Z7338,Z2855,Z2855⟩⟩,⟨⟨Z676,Z4188,Z676,Z676⟩,⟨(R u27 Z1364 27),Z5176,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2311 101),(R Z6570 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7652 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4356,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1545 94),Z5472,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u44 Z2446 44),(R (R Z6993 u98 98) u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3325⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3642,(R (R u68 Z188 68) u72 72),(R (R u68 Z188 68) u72 72)⟩,⟨(R u68 Z1029 68),Z4588,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1892 101),Z5812,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2734 101),(R Z7160 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z508,Z3888,Z508,Z508⟩,⟨Z1210,Z5074,Z1210,Z1210⟩,⟨(R Z2166 u108 108),Z6180,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u116 Z2886 116),Z7409,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z704,Z4228,Z704,Z704⟩,⟨(R u91 Z1392 91),Z5221,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2353,(R (R Z6893 u71 71) u104 104),Z2353,Z2353⟩,⟨(R u121 Z3144 121),(R (R Z7745 u98 98) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4400,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1570 27),Z5503,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2488,Z7028,Z2488,Z2488⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3508,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z918,Z4462,Z918,Z918⟩,⟨(R u94 Z1644 94),Z5639,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2582 116),(R Z7062 u71 71),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u8 Z306 8),Z3746,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u21 Z1102 21),Z4652,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1913 37),Z6034,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2790,Z7210,Z2790,Z2790⟩⟩,⟨⟨Z592,Z4116,Z592,Z592⟩,⟨Z1240,Z5112,Z1240,Z1240⟩,⟨(R u44 Z2230 44),(R Z6318 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2945 121),Z7476,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z739,Z4280,Z739,Z739⟩,⟨(R u91 Z1428 91),Z5383,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R Z6924 u104 104),Z2392,Z2392⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z956 27),Z4508,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1765,Z5749,Z1765,Z1765⟩,⟨(R u116 Z2678 116),(R (R Z7087 u71 71) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3792,(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,⟨(R u94 Z1141 94),Z4686,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1974 37),Z6080,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2827,Z7295,Z2827,Z2827⟩⟩,⟨⟨(R Z642 u5 5),Z4156,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨Z2276,Z6470,Z2276,Z2276⟩,⟨(R u121 Z2977 121),(R Z7541 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4320,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u94 Z1533 94),Z5429,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2434,Z6953,Z2434,Z2434⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4550,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u44 Z1829 44),Z5785,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u116 Z2694 116),(R (R Z7134 u71 71) u98 98),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z482,Z3837,Z482,Z482⟩,⟨(R (R Z1198 u71 71) u85 85),Z4726,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z6132 u71 71) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2859,(R Z7359 u98 98),Z2859,Z2859⟩⟩,⟨⟨Z684,Z4198,Z684,Z684⟩,⟨(R u91 Z1379 91),Z5188,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R Z6618 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7662 u104 104),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z806,Z4364,Z806,Z806⟩,⟨(R u94 Z1549 94),Z5478,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2450,(R Z6999 u98 98),Z2450,Z2450⟩,Z3339⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3649,(R (R u68 Z192 68) u72 72),(R (R u68 Z192 68) u72 72)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z4598,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u101 Z1896 101),Z5839,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,Z7176,Z2753,Z2753⟩⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,⟨Z1214,Z5086,Z1214,Z1214⟩,⟨Z2170,Z6222,Z2170,Z2170⟩,⟨(R (R Z2909 u104 104) u128 128),Z7428,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z708,Z4240,Z708,Z708⟩,⟨(R u27 Z1396 27),Z5296,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2366,(R Z6899 u71 71),Z2366,Z2366⟩,⟨Z3166,(R Z7770 u104 104),Z3166,Z3166⟩⟩,⟨⟨(R u65 Z859 65),Z4410,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),Z5508,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R Z7038 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3515,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z4472,Z927,Z927⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨(R Z2616 u52 52),(R Z7068 u71 71),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u8 Z355 8),Z3752,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1111,Z4662,Z1111,Z1111⟩,⟨(R u101 Z1940 101),Z6044,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2797,Z7232,Z2797,Z2797⟩⟩,⟨⟨(R u68 Z605 68),Z4127,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1249,Z5124,Z1249,Z1249⟩,⟨(R u44 Z2235 44),Z6332,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2949 57),Z7506,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z751,Z4290,Z751,Z751⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,⟨Z2406,Z6934,Z2406,Z2406⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4524,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1786,Z5753,Z1786,Z1786⟩,⟨(R u116 Z2682 116),(R Z7093 u71 71),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1151 21),Z4696,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6094,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2837,Z7301,Z2837,Z2837⟩⟩,⟨⟨Z666,Z4166,Z666,Z666⟩,⟨(R Z1332 u30 30),Z5164,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u37 Z2285 37),Z6484,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2981 121),Z7554,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z780,Z4332,Z780,Z780⟩,⟨(R u94 Z1537 94),Z5451,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u64 Z2438 64),(R Z6972 u98 98),(R u64 Z2438 64),(R u64 Z2438 64)⟩,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3618,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1018 68),Z4564,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1876 37),Z5793,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u116 Z2698 116),(R Z7140 u71 71),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z488,Z3866,Z488,Z488⟩,⟨Z1202,Z4912,Z1202,Z1202⟩,⟨(R u44 Z2128 44),(R (R Z6140 u71 71) u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u64 Z2867 64),(R Z7374 u104 104),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R Z694 u30 30),Z4206,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1383 91),Z5192,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2339,Z6664,Z2339,Z2339⟩,⟨(R u57 Z3118 57),Z7675,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z813,Z4374,Z813,Z813⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨(R u64 (R u44 Z2454 44) 64),Z7007,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩,Z3375⟩⟩,⟨⟨⟨Z247,Z3668,Z247,Z247⟩,⟨(R u21 Z1051 21),Z4612,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1901 101),Z5849,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2768,Z7182,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z541 91),Z4072,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1218 8),Z5093,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2214,Z6246,Z2214,Z2214⟩,⟨(R u121 Z2930 121),(R (R Z7445 u98 98) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z712,Z4248,Z712,Z712⟩,⟨(R u27 Z1400 27),Z5320,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2370,Z6905,Z2370,Z2370⟩,⟨(R u94 Z3193 94),Z7789,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z883,Z4420,Z883,Z883⟩,⟨(R u91 Z1592 91),Z5529,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2558,(R Z7044 u71 71),Z2558,Z2558⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,Z4486,Z932,Z932⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5721,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2626 116),(R (R Z7074 u71 71) u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u8 Z362 8),Z3763,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1133,Z4670,Z1133,Z1133⟩,⟨(R u37 Z1960 37),Z6056,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2803,(R Z7257 u104 104),Z2803,Z2803⟩⟩,⟨⟨Z619,Z4136,Z619,Z619⟩,⟨(R Z1253 u72 72),Z5137,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2239 44),(R Z6364 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2953 57),(R (R Z7523 u98 98) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z760,Z4300,Z760,Z760⟩,⟨(R u94 Z1483 94),Z5401,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2417,Z6940,Z2417,Z2417⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3578,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),Z4532,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,Z5759,Z1813,Z1813⟩,⟨(R u116 Z2686 116),(R Z7112 u71 71),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z455,Z3820,Z455,Z455⟩,⟨(R u21 Z1160 21),Z4710,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u8 Z2030 8),(R Z6112 u71 71),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2847,(R Z7312 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z671,Z4178,Z671,Z671⟩,⟨(R u94 Z1350 94),Z5171,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2299,(R (R Z6540 u98 98) u104 104),Z2299,Z2299⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7646 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4344,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1541 94),Z5465,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u44 Z2442 44),Z6977,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u64 Z3285 64)⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3635,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4574,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5800,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7147 u71 71) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z501,Z3877,Z501,Z501⟩,⟨Z1206,Z5065,Z1206,Z1206⟩,⟨Z2150,(R Z6160 u71 71),Z2150,Z2150⟩,⟨(R u64 Z2874 64),(R Z7401 u98 98),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u94 Z700 94),Z4216,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1388 91),Z5215,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R Z6887 u71 71),Z2348,Z2348⟩,⟨(R u121 Z3137 121),(R Z7735 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z822,Z4388,Z822,Z822⟩,⟨(R u27 Z1560 27),Z5492,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z7014 u104 104),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3382⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3691,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4624,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1905,Z5857,Z1905,Z1905⟩,⟨Z2774,Z7193,Z2774,Z2774⟩⟩,⟨⟨(R u91 Z550 91),Z4088,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1223,Z5097,Z1223,Z1223⟩,⟨(R Z2221 u108 108),(R Z6263 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2936 121),(R Z7453 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u94 Z716 94),Z4256,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u27 Z1404 27),Z5326,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2377,Z6911,Z2377,Z2377⟩,⟨(R u94 Z3203 94),(R Z7809 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z892,Z4440,Z892,Z892⟩,⟨Z1603,Z5555,Z1603,Z1603⟩,⟨(R Z2563 u52 52),(R Z7050 u71 71),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z903,Z4452,Z903,Z903⟩,⟨(R u94 Z1635 94),Z5575,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 Z2571 116),(R (R Z7058 u71 71) u98 98),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z297 u72 72),Z3742,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1098 21),Z4644,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1910 37),(R Z5923 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2779,(R Z7205 u98 98),Z2779,Z2779⟩⟩,⟨⟨Z565,Z4108,Z565,Z565⟩,⟨Z1234,Z5105,Z1234,Z1234⟩,⟨(R u44 Z2227 44),Z6304,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2942 121),(R Z7465 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z728,Z4272,Z728,Z728⟩,⟨(R u91 Z1425 91),Z5373,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,Z6918,Z2382,Z2382⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z941 27),Z4502,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1735,Z5737,Z1735,Z1735⟩,⟨(R u116 Z2675 116),(R Z7083 u71 71),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u8 Z373 8),Z3784,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u94 Z1138 94),Z4680,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1971 37),(R Z6070 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2813,(R Z7270 u104 104),Z2813,Z2813⟩⟩,⟨⟨Z634,Z4150,Z634,Z634⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5155,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2244 44),Z6458,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z2974 121),(R Z7531 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z773,Z4314,Z773,Z773⟩,⟨(R u94 Z1530 94),Z5424,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2431,(R Z6949 u98 98),Z2431,Z2431⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1010 u4 4),Z4544,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1819,Z5773,Z1819,Z1819⟩,⟨(R u116 Z2691 116),(R (R (R Z7129 u71 71) u98 98) u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R (R Z1195 u71 71) u85 85),Z4720,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u57 Z2070 57),(R (R Z6129 u71 71) u98 98),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2856,Z7341,Z2856,Z2856⟩⟩,⟨⟨Z678,Z4192,Z678,Z678⟩,⟨(R u27 Z1374 27),Z5177,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2313 101),(R Z6572 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7655,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4358,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1546 94),Z5473,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u64 (R u44 Z2447 44) 64),(R Z6995 u98 98),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,Z3326⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3644,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u116 Z1030 116),Z4592,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1893 101),Z5821,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2738 101),(R Z7164 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z509,Z3951,Z509,Z509⟩,⟨(R u8 Z1211 8),Z5078,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6194 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2889,(R Z7424 u98 98),Z2889,Z2889⟩⟩,⟨⟨(R u94 Z705 94),Z4230,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1393 91),Z5276,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2354,(R Z6895 u71 71),Z2354,Z2354⟩,⟨Z3155,(R (R Z7746 u98 98) u104 104),Z3155,Z3155⟩⟩,⟨⟨(R Z829 u72 72),Z4404,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1572 27),Z5505,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2490 57),Z7029,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3509,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z920,Z4464,Z920,Z920⟩,⟨(R u94 Z1646 94),Z5671,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2592 u98 98),(R Z7063 u71 71),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u8 Z308 8),Z3747,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 Z1105 21),Z4656,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1914 37),Z6036,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2791,Z7212,Z2791,Z2791⟩⟩,⟨⟨(R u68 Z593 68),Z4120,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1242,Z5113,Z1242,Z1242⟩,⟨(R u44 Z2231 44),(R Z6320 u104 104),(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨Z2946,Z7477,Z2946,Z2946⟩⟩,⟨⟨Z745,Z4284,Z745,Z745⟩,⟨(R u91 Z1429 91),Z5384,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z6926,Z2401,Z2401⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),Z4512,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1771,Z5750,Z1771,Z1771⟩,⟨(R u116 Z2679 116),(R Z7089 u71 71),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z406,Z3810,Z406,Z406⟩,⟨(R Z1144 u85 85),Z4688,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1995 101),Z6084,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2829,(R Z7297 u98 98),Z2829,Z2829⟩⟩,⟨⟨(R Z643 u5 5),Z4160,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1329 u30 30),Z5161,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u37 Z2278 37),Z6474,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2978 121),(R Z7543 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z777,Z4322,Z777,Z777⟩,⟨(R u94 Z1534 94),Z5430,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2435,Z6954,Z2435,Z2435⟩,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4552,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5787,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u116 Z2695 116),(R (R Z7135 u71 71) u98 98),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z483,Z3841,Z483,Z483⟩,⟨(R Z1199 u71 71),Z4728,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u121 Z2106 121),(R Z6134 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u64 Z2861 64),(R Z7362 u104 104),(R u64 Z2861 64),(R u64 Z2861 64)⟩⟩,⟨⟨Z686,Z4200,Z686,Z686⟩,⟨(R u91 Z1380 91),Z5189,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R Z6620 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,(R Z7664 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z807,Z4368,Z807,Z807⟩,⟨(R u94 Z1550 94),Z5479,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u64 Z2451 64),(R Z7001 u104 104),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3341⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3661,(R (R u68 Z193 68) u72 72),(R (R u68 Z193 68) u72 72)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4600,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u101 Z1897 101),Z5841,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2758,(R Z7178 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u27 Z518 27),Z4060,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1215 8),Z5088,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2175 44),Z6224,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2916 57),Z7431,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u94 Z709 94),Z4242,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1397 27),Z5313,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,Z6901,Z2367,Z2367⟩,⟨(R u64 Z3172 64),(R Z7771 u104 104),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u65 Z866 65),Z4412,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),Z5512,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,(R Z7039 u71 71),Z2537,Z2537⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z4476,Z929,Z929⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5716,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2618 u52 52),(R Z7070 u71 71),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u8 Z356 8),Z3754,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1114,Z4664,Z1114,Z1114⟩,⟨(R u101 Z1941 101),Z6046,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2800,(R (R Z7249 u98 98) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u68 Z608 68),Z4128,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1250 u72 72),Z5125,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2236 44),Z6338,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2950 57),Z7509,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z753,Z4292,Z753,Z753⟩,⟨(R Z1470 u30 30),Z5390,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2407,(R Z6936 u98 98),Z2407,Z2407⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z973 91),Z4526,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,Z5754,Z1787,Z1787⟩,⟨(R u116 Z2683 116),(R (R Z7108 u71 71) u98 98),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1152 21),Z4700,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u8 Z2021 8),Z6096,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2839,Z7304,Z2839,Z2839⟩⟩,⟨⟨Z668,Z4168,Z668,Z668⟩,⟨(R u94 Z1344 94),Z5165,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u37 Z2287 37),(R Z6534 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2982 121),Z7559,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z783,Z4336,Z783,Z783⟩,⟨(R u94 Z1538 94),Z5452,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2439,Z6973,Z2439,Z2439⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3620,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u116 Z1019 116),Z4566,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1879 37),Z5796,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2699 116),(R Z7142 u71 71),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z497,Z3868,Z497,Z497⟩,⟨Z1203,Z4923,Z1203,Z1203⟩,⟨(R u44 Z2130 44),(R Z6146 u71 71),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u64 Z2868 64),(R Z7375 u104 104),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R Z695 u30 30),Z4208,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1384 91),Z5193,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2341,(R Z6884 u71 71),Z2341,Z2341⟩,⟨(R u57 Z3124 57),Z7679,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z815,Z4376,Z815,Z815⟩,⟨(R u27 Z1554 27),Z5485,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u64 Z2455 64),(R Z7010 u104 104),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3376⟩⟩,⟨⟨⟨(R u8 Z258 8),Z3670,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u21 Z1057 21),Z4614,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1902 101),Z5850,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2770,Z7188,Z2770,Z2770⟩⟩,⟨⟨(R u91 Z544 91),Z4076,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1219,Z5094,Z1219,Z1219⟩,⟨(R Z2217 u108 108),(R Z6254 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2931 121),(R Z7447 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u94 Z713 94),Z4250,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1401 27),Z5323,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,(R Z6907 u98 98),Z2371,Z2371⟩,⟨(R u94 Z3194 94),(R Z7803 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z885,Z4428,Z885,Z885⟩,⟨(R u91 Z1596 91),Z5550,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2559,(R (R Z7045 u71 71) u104 104),Z2559,Z2559⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z4488,Z933,Z933⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5723,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2627 116),(R Z7076 u71 71),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u8 Z363 8),Z3775,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1134,Z4672,Z1134,Z1134⟩,⟨(R u37 Z1961 37),(R Z6062 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2804,Z7259,Z2804,Z2804⟩⟩,⟨⟨Z621,Z4140,Z621,Z621⟩,⟨Z1254,Z5139,Z1254,Z1254⟩,⟨(R u44 Z2240 44),(R Z6370 u104 104),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 Z2954 57),(R Z7525 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z763,Z4302,Z763,Z763⟩,⟨(R Z1499 u85 85),Z5402,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,Z6941,Z2418,Z2418⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z982 91),Z4536,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1814,Z5760,Z1814,Z1814⟩,⟨(R u116 Z2687 116),(R Z7113 u71 71),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨(R u21 Z1164 21),Z4712,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u8 Z2031 8),(R Z6114 u71 71),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2850,(R Z7333 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z672,Z4180,Z672,Z672⟩,⟨(R u94 Z1351 94),Z5172,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u101 Z2304 101),(R Z6558 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7647 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z789,Z4346,Z789,Z789⟩,⟨(R u94 Z1542 94),Z5466,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u64 Z2443 64),Z6979,(R u64 Z2443 64),(R u64 Z2443 64)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3637,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1026,Z4576,Z1026,Z1026⟩,⟨(R u101 Z1889 101),Z5801,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7149 u71 71) u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z504,Z3879,Z504,Z504⟩,⟨(R u8 Z1207 8),Z5066,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2162,(R Z6162 u71 71),Z2162,Z2162⟩,⟨Z2875,(R Z7403 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z701,Z4220,Z701,Z701⟩,⟨(R u91 Z1389 91),Z5216,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2350,(R Z6889 u71 71),Z2350,Z2350⟩,⟨(R u121 Z3138 121),(R Z7738 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4394,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1564 27),Z5493,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2485 u104 104) u128 128),Z7022,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3384⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3726,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4626,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1906 37),Z5869,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2775,(R Z7194 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u91 Z554 91),Z4094,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1228,Z5098,Z1228,Z1228⟩,⟨Z2222,Z6276,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z7455,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4258,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1421 91),Z5333,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2378,Z6912,Z2378,Z2378⟩,⟨(R u94 Z3204 94),(R Z7810 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z894,Z4442,Z894,Z894⟩,⟨Z1606,Z5557,Z1606,Z1606⟩,⟨(R Z2564 u52 52),(R Z7051 u71 71),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z906,Z4456,Z906,Z906⟩,⟨Z1640,Z5616,Z1640,Z1640⟩,⟨(R u116 Z2578 116),(R Z7059 u71 71),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z298,Z3743,Z298,Z298⟩,⟨(R u21 Z1099 21),Z4648,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1911 37),(R Z6030 u71 71),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2781,(R Z7207 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u44 Z578 44),Z4112,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1236,Z5106,Z1236,Z1236⟩,⟨(R u44 Z2228 44),(R Z6310 u98 98),(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2943 121),(R Z7466 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,Z4276,Z733,Z733⟩,⟨(R u91 Z1426 91),Z5381,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,Z6920,Z2388,Z2388⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z4504,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1736,Z5747,Z1736,Z1736⟩,⟨(R u116 Z2676 116),(R (R Z7085 u71 71) u98 98),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3786,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u94 Z1139 94),Z4682,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1972 37),(R Z6071 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2815,Z7280,Z2815,Z2815⟩⟩,⟨⟨Z637,Z4152,Z637,Z637⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5156,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2245 44),(R Z6462 u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z2975 121),Z7537,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z774 u71 71),Z4316,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u94 Z1531 94),Z5425,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2432,Z6950,Z2432,Z2432⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u52 52),Z4546,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u44 Z1820 44),Z5778,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u116 Z2692 116),(R (R Z7131 u71 71) u98 98),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,⟨(R Z1196 u85 85),Z4722,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z6130 u71 71) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2857,(R (R Z7354 u98 98) u104 104),Z2857,Z2857⟩⟩,⟨⟨Z680,Z4194,Z680,Z680⟩,⟨(R u27 Z1377 27),Z5181,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R Z6606 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7657,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4360,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1547 94),Z5474,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u44 Z2448 44),(R Z6996 u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3327⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3645,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4594,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u101 Z1894 101),Z5824,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),(R Z7170 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z510,Z4052,Z510,Z510⟩,⟨Z1212,Z5079,Z1212,Z1212⟩,⟨(R Z2168 u98 98),(R Z6196 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u116 Z2892 116),Z7425,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z706,Z4232,Z706,Z706⟩,⟨Z1394,Z5278,Z1394,Z1394⟩,⟨Z2355,(R Z6896 u71 71),Z2355,Z2355⟩,⟨Z3158,(R Z7756 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z830,Z4406,Z830,Z830⟩,⟨(R u91 Z1580 91),Z5506,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z7034,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3510,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z4468,Z922,Z922⟩,⟨Z1649,Z5673,Z1649,Z1649⟩,⟨Z2594,(R Z7065 u71 71),Z2594,Z2594⟩⟩,⟨⟨(R u8 Z309 8),Z3749,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1107,Z4658,Z1107,Z1107⟩,⟨(R u37 Z1915 37),Z6040,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2792,(R Z7228 u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u68 Z596 68),Z4122,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1245,Z5114,Z1245,Z1245⟩,⟨(R u44 Z2232 44),Z6326,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u57 Z2947 57),(R Z7502 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z747,Z4286,Z747,Z747⟩,⟨(R u91 Z1430 91),Z5386,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,Z6929,Z2403,Z2403⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R u91 Z967 91),Z4516,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,Z5751,Z1773,Z1773⟩,⟨(R u116 Z2680 116),(R Z7090 u71 71),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3811,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1148,Z4690,Z1148,Z1148⟩,⟨(R u101 Z1996 101),Z6090,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2830,Z7298,Z2830,Z2830⟩⟩,⟨⟨Z647,Z4162,Z647,Z647⟩,⟨(R Z1330 u30 30),Z5162,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u37 Z2281 37),Z6476,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2979 121),(R Z7544 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z778,Z4324,Z778,Z778⟩,⟨(R u94 Z1535 94),Z5445,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u44 Z2436 44),Z6956,(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4556,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u37 Z1873 37),Z5788,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u116 Z2696 116),(R (R Z7137 u71 71) u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,⟨(R (R Z1200 u71 71) u85 85),Z4730,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2112,(R Z6136 u71 71),Z2112,Z2112⟩,⟨Z2862,(R Z7371 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z689,Z4202,Z689,Z689⟩,⟨(R u91 Z1381 91),Z5190,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,(R Z6622 u104 104),Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R Z7665 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z809,Z4370,Z809,Z809⟩,⟨(R u94 Z1551 94),Z5480,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z7003,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3372⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3663,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1044 21),Z4604,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1898 101),Z5847,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2764,Z7179,Z2764,Z2764⟩⟩,⟨⟨(R u27 Z522 27),Z4064,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1216,Z5090,Z1216,Z1216⟩,⟨(R u44 Z2179 44),Z6234,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2923 57),Z7432,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z710,Z4244,Z710,Z710⟩,⟨(R u27 Z1398 27),Z5318,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,Z6902,Z2368,Z2368⟩,⟨Z3175,(R Z7773 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z872 65),Z4414,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1590 91),Z5515,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,(R Z7041 u71 71),Z2541,Z2541⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,Z4480,Z930,Z930⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5718,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2621 116),(R (R Z7072 u71 71) u98 98),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u8 Z357 8),Z3756,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1121 u30 30),Z4666,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6048,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2801,(R Z7251 u98 98),Z2801,Z2801⟩⟩,⟨⟨(R Z614 u108 108),Z4132,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1251 u72 72),Z5135,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2237 44),Z6354,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u57 Z2951 57),Z7510,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z754,Z4296,Z754,Z754⟩,⟨(R u94 Z1476 94),Z5394,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2414,Z6937,Z2414,Z2414⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z4528,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,Z5757,Z1788,Z1788⟩,⟨(R u116 Z2684 116),(R Z7109 u71 71),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3817,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1154,Z4704,Z1154,Z1154⟩,⟨(R u8 Z2027 8),(R Z6102 u71 71),(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2841,Z7305,Z2841,Z2841⟩⟩,⟨⟨Z669,Z4174,Z669,Z669⟩,⟨(R u94 Z1345 94),Z5168,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u37 Z2290 37),(R Z6536 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2998,(R Z7643 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z784,Z4340,Z784,Z784⟩,⟨(R u94 Z1539 94),Z5453,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u44 Z2440 44),(R Z6974 u104 104),(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u68 Z1021 68),Z4568,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1880 37),Z5798,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,(R Z7143 u71 71),Z2700,Z2700⟩⟩,⟨⟨Z498,Z3873,Z498,Z498⟩,⟨(R u8 Z1204 8),Z5020,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u44 Z2132 44),(R Z6152 u71 71),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2869,Z7383,Z2869,Z2869⟩⟩,⟨⟨Z698,Z4210,Z698,Z698⟩,⟨(R u91 Z1385 91),Z5213,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,(R Z6885 u71 71),Z2342,Z2342⟩,⟨(R u121 Z3132 121),Z7685,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z816,Z4380,Z816,Z816⟩,⟨(R u27 Z1558 27),Z5486,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2465,(R Z7011 u104 104),Z2465,Z2465⟩,Z3378⟩⟩,⟨⟨⟨(R u8 Z259 8),Z3689,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4616,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z5851,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2771,Z7190,Z2771,Z2771⟩⟩,⟨⟨(R u91 Z546 91),Z4080,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1220 8),Z5095,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2219 u108 108),(R Z6256 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2933 121),(R Z7450 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u94 Z714 94),Z4252,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u27 Z1402 27),Z5324,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,Z6908,Z2374,Z2374⟩,⟨Z3201,(R Z7805 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z887,Z4432,Z887,Z887⟩,⟨(R u91 Z1597 91),Z5552,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,(R Z7047 u71 71),Z2560,Z2560⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z4490,Z934,Z934⟩,⟨Z1726,Z5734,Z1726,Z1726⟩,⟨(R u116 Z2630 116),(R Z7077 u71 71),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u8 Z367 8),Z3776,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u94 Z1135 94),Z4674,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1962 37),(R Z6064 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2805,(R Z7266 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z624,Z4144,Z624,Z624⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5141,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2241 44),(R Z6372 u104 104),(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u57 Z2955 57),(R Z7526 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z766,Z4304,Z766,Z766⟩,⟨(R u94 Z1527 94),Z5404,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2427,Z6943,Z2427,Z2427⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3589,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z985,Z4538,Z985,Z985⟩,⟨Z1815,Z5764,Z1815,Z1815⟩,⟨(R u116 Z2688 116),(R Z7115 u71 71),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z465,Z3824,Z465,Z465⟩,⟨Z1173,Z4714,Z1173,Z1173⟩,⟨Z2032,(R Z6116 u71 71),Z2032,Z2032⟩,⟨Z2853,(R Z7335 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z673,Z4182,Z673,Z673⟩,⟨(R u94 Z1352 94),Z5174,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u101 Z2307 101),(R Z6562 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7649 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4348,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1543 94),Z5467,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2444,Z6980,Z2444,Z2444⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3639,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u68 Z1027 68),Z4580,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1890 101),Z5803,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2729 101),(R (R Z7150 u71 71) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,⟨Z1208,Z5072,Z1208,Z1208⟩,⟨(R (R Z2164 u98 98) u108 108),Z6174,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u64 Z2879 64),Z7405,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z702,Z4224,Z702,Z702⟩,⟨(R u91 Z1390 91),Z5219,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2351,(R (R Z6891 u71 71) u98 98),Z2351,Z2351⟩,⟨(R u121 Z3142 121),(R (R Z7742 u98 98) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z825 u72 72),Z4396,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1565 27),Z5495,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2486 u104 104) u108 108) u128 128),Z7024,(R (R (R Z2486 u104 104) u108 108) u128 128),(R (R (R Z2486 u104 104) u108 108) u128 128)⟩,Z3392⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3727,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4628,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1907 37),Z5870,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2776,Z7196,Z2776,Z2776⟩⟩,⟨⟨(R u91 Z555 91),Z4096,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1229,Z5099,Z1229,Z1229⟩,⟨(R u44 Z2224 44),Z6294,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2939 121),Z7458,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z724,Z4260,Z724,Z724⟩,⟨(R u91 Z1422 91),Z5337,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2379,Z6914,Z2379,Z2379⟩,⟨(R Z3205 u128 128),(R Z7815 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z896,Z4444,Z896,Z896⟩,⟨(R u64 Z1626 64),Z5568,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2565 u52 52),(R Z7053 u71 71),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3463⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35170 ok35170)
