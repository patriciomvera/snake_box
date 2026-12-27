import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s39952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 1062952877965025420) (lf 1116999922857476160) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925325) (lf 9298167914032467279916) (lf 1925325) (lf 1925325)) (node (lf 1135037413930598604) (lf 8781541968785162420236) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918820095555379338) (lf 3187075) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 466983) (lf 837755302262030364) (lf 466983) (lf 466983)) (node (lf 1108007568553853078) (lf 12013748250) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131093) (lf 129754989428796) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404369013426501148690) (lf 1135014318682636312) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738221977629) (lf 1008922874427998292) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025195735) (lf 108863664291910) (lf 123710025195735) (lf 123710025195735)) (node (lf 139105067180253) (lf 8707863098672456384560) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11342766243) (lf 954870334929666092) (lf 11342766243) (lf 11342766243)) (node (lf 11806492703664705568816) (lf 9297996768450533867548) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 108203214782563847118798886) (lf 8560081958509419560968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224751841) (lf 1071977664975962192) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 130854635823270) (lf 963886881576763476) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832738445) (lf 9298276011418640646208) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696787118) (lf 9445777877827245113356) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1269907) (lf 107212853870620) (lf 1269907) (lf 1269907)) (node (lf 2023591) (lf 774711504548495400) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 13288529990) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 130855172161606) (lf 16443547829) (lf 16443547829))) (node (node (lf 1279072875734867994) (lf 963877533110681628) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 103916399665325) (lf 1008916277895102488) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338129) (lf 1044956066809086003) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513899808129212) (lf 8707908141265799938108) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10920940896786378440712) (lf 954870335063883822) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1614019) (lf 8486529180390187106332) (lf 1614019) (lf 1614019)) (node (lf 57731273498665) (lf 1152996279988125704) (lf 57731273498665) (lf 57731273498665)) (node (lf 3211529) (lf 8781713156148537688168) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783081) (lf 1035951072684589152) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 8657936465) (lf 7305757414586021543962) (lf 8657936465) (lf 8657936465))) (node (node (lf 116558702772370) (lf 13423370384) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622837) (lf 1135001673762045996) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 15839158380) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 140752387571806) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10551960982613777399830) (lf 109964250300446) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7084401006900703232156) (lf 7822176177757792567324) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 1153057310265835630) (lf 15504007331) (lf 15504007331)) (node (lf 140204578824383) (lf 8781641078763290329156) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 128105521225897) (lf 1008913530995081268) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027736550504854511682) (lf 1008916278968844328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108474212521) (lf 107761535320076) (lf 128108474212521) (lf 128108474212521)) (lf 3195163))) (node (node (node (lf 110512261177481) (lf 3309933) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482931) (lf 1135043454868357240) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 1153019920025387016) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 103365904662576) (lf 2056437) (lf 2056437))) (node (node (lf 14429708439) (lf 702645114081869848) (lf 14429708439) (lf 14429708439)) (node (lf 1126004373065261234) (lf 1135009370343440442) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344076) (lf 882808893070671932) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846119099) (lf 891809488611885104) (lf 16846119099) (lf 16846119099))) (node (node (lf 12148121763) (lf 963877533915988008) (lf 12148121763) (lf 12148121763)) (node (lf 8523341855) (lf 6862972507520915324956) (lf 8523341855) (lf 8523341855)) (node (lf 15906676963) (lf 8559982879317617229832) (lf 15906676963) (lf 15906676963)) (node (lf 70927023611969) (lf 8191345269503022563398) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 7315365933) (lf 1116994971498381370) (lf 7315365933) (lf 7315365933)) (node (lf 128106595131529) (lf 9372080988917983051816) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764565946594) (lf 8781442889593360089100) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3178801)))) (node (node (node (node (lf 155655) (lf 3522881) (lf 155655) (lf 155655)) (node (lf 7449485359) (lf 1144021520621748288) (lf 7449485359) (lf 7449485359)) (node (lf 1925327) (lf 9297996781644673400884) (lf 1925327) (lf 1925327)) (node (lf 9298226494919463764140) (lf 1044912086343876620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 148439304486918) (lf 3416479) (lf 148439304486918) (lf 148439304486918)) (node (lf 1515699) (lf 963856091828633628) (lf 1515699) (lf 1515699)) (node (lf 5839167513) (lf 12013928496) (lf 5839167513) (lf 5839167513)) (node (lf 8389566517) (lf 13153992772) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008776339) (lf 774704907143184412) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311901) (lf 1026943870007279712) (lf 68723839311901) (lf 68723839311901)) (node (lf 122610245099679) (lf 1112516664597741638) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719069) (lf 8781713125362212110384) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745419427) (lf 1026927928967725100) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 1117002669220626460) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777063) (lf 7305757404690416893960) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157564759124410592) (lf 1153043558988234832) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 873787397950750854) (lf 3293515) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3288719405) (lf 1035944475614822484) (lf 3288719405) (lf 3288719405)) (node (lf 7449747535) (lf 1008923977697722454) (lf 7449747535) (lf 7449747535)) (node (lf 8657952877) (lf 96767358402586) (lf 8657952877) (lf 8657952877))) (node (node (lf 14161240211) (lf 107213659177000) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 1008898685172187176) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 974928) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 15570108496) (lf 974951) (lf 974951))) (node (node (lf 103914386186381) (lf 1116978478823964700) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 9150539907251877609496) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838173) (lf 1071977665580089436) (lf 8657838173) (lf 8657838173)) (node (lf 70927023726687) (lf 8560181070686570725444) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11342766217) (lf 1035935128356700206) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 9298275991627431346204) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 8781641045777941495816) (lf 8121032805) (lf 8121032805)) (lf 3195149))) (node (node (node (lf 1188963496369373188) (lf 3514795) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318390276241) (lf 1144037463741677664) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 9150621013826612281444) (lf 14698586323) (lf 14698586323)) (node (lf 8657903665) (lf 8560172040397571784730) (lf 8657903665) (lf 8657903665))) (node (node (lf 1237015) (lf 123154967126112) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 109962840899630) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 15973376110) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 130857722298476) (lf 2056315) (lf 2056315))) (node (node (lf 122056462254230) (lf 1116979578335592478) (lf 122056462254230) (lf 122056462254230)) (node (lf 9298010295745849426076) (lf 9150341751067296202780) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328745951333) (lf 6936606350433440595976) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099733975230) (lf 8781650085962545086532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3959808045) (lf 1116999922052169780) (lf 3959808045) (lf 3959808045)) (node (lf 127007486189767) (lf 7896161319033439420456) (lf 127007486189767) (lf 127007486189767)) (node (lf 1049465172316979368) (lf 122055186694156) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490077))) (node (node (node (lf 900812294115631238) (lf 3441009) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1482805) (lf 1144052853146370172) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 9396215820) (lf 16443482325) (lf 16443482325)) (node (lf 2056439) (lf 120958090969136) (lf 2056439) (lf 2056439))) (node (node (lf 1677910025) (lf 878296495538143256) (lf 1677910025) (lf 1677910025)) (node (lf 1548349) (lf 1026926277821235264) (lf 1548349) (lf 1548349)) (node (lf 9298154428528259072156) (lf 1112497972765573188) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889492541) (lf 8707755012281399296048) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15369347241) (lf 1035935127954047016) (lf 15369347241) (lf 15369347241)) (node (lf 17114341567) (lf 8412499009715336232988) (lf 17114341567) (lf 17114341567)) (node (lf 15906709733) (lf 107761266884616) (lf 15906709733) (lf 15906709733)) (node (lf 8658067521) (lf 9445723866517553774662) (lf 8658067521) (lf 8658067521))) (node (node (lf 59926672416781) (lf 1144016569262653498) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 9297969755648862617644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478821) (lf 8560136003903971360780) (lf 68726792478821) (lf 68726792478821)) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3227973) (lf 548899) (lf 548899)) (node (lf 7449468967) (lf 125357748478052) (lf 7449468967) (lf 7449468967)) (node (lf 1925339) (lf 9298167918430513791028) (lf 1925339) (lf 1925339)) (node (lf 7449927727) (lf 8560280119092047478796) (lf 7449927727) (lf 7449927727))) (node (node (lf 96766755176584) (lf 3383707) (lf 96766755176584) (lf 96766755176584)) (node (lf 2023609) (lf 1116978479159509020) (lf 2023609) (lf 2023609)) (node (lf 8120967253) (lf 12617932860) (lf 8120967253) (lf 8120967253)) (node (lf 16980582645) (lf 129755526299716) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618172539944263818) (lf 837755301926486044) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570745373) (lf 1144037460319125600) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194654) (lf 135804450734160) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224522429) (lf 8707746011679214305340) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503515783) (lf 1135001673426501676) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118384) (lf 9150539909450900865052) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266394310) (lf 8781532959386884407304) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157563659344150720) (lf 9445732885811436437596) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 1008923977362178134) (lf 35737416605737) (lf 35737416605737)) (node (lf 647239) (lf 1117015866312949856) (lf 647239) (lf 647239)) (node (lf 7449944145) (lf 10335420442) (lf 7449944145) (lf 7449944145))) (node (node (lf 12147990675) (lf 107214061830190) (lf 12147990675) (lf 12147990675)) (node (lf 4362543145) (lf 783720902826508332) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 14764925020) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 122060555403356) (lf 2023639) (lf 2023639))) (node (node (lf 14832345229) (lf 1144021518205829148) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472885) (lf 900806797361922076) (lf 139101174472885) (lf 139101174472885)) (node (lf 140752589668572) (lf 1112516666208354398) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457101795695841518534718) (lf 990899676335702084) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104447402121) (lf 1144009972192886830) (lf 128104447402121) (lf 128104447402121)) (node (lf 11953940565910645915652) (lf 900815593589293086) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835916005) (lf 9445795890026731372552) (lf 136904835916005) (lf 136904835916005)) (lf 3326221))) (node (node (node (lf 84122371432583) (lf 3457381) (lf 84122371432583) (lf 84122371432583)) (node (lf 864788446912544936) (lf 1117018065000661092) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569875) (lf 12013600776) (lf 14698569875) (lf 14698569875)) (node (lf 13577380159482921549872) (lf 9445624763136495632410) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 5838725143) (lf 125357412974692) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 864790094165835828) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 17181892736) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 8707709976285125509168) (lf 17114833147) (lf 17114833147))) (node (node (lf 1335331) (lf 878296496611885096) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 7084324429206577840156) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418583777378) (lf 8190984947447971807240) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023841401) (lf 8781713136357328388164) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1342130966965370924) (lf 878307492936286266) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8486466157489772093634) (lf 9150548923247225389096) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 140746884644876) (lf 7449976939) (lf 7449976939)) (lf 3408169))) (node (node (node (lf 1269899) (lf 3424627) (lf 1269899) (lf 1269899)) (node (lf 12685090997) (lf 864774701003046936) (lf 12685090997) (lf 12685090997)) (node (lf 6376054855) (lf 98415686582284) (lf 6376054855) (lf 6376054855)) (node (lf 2056403) (lf 130853695766576) (lf 2056403) (lf 2056403))) (node (node (lf 101165338640520) (lf 109964250251288) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723839311931) (lf 116561655496788) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690034719) (lf 1044942877702815812) (lf 53332690034719) (lf 53332690034719)) (node (lf 114852675792889672658419804) (lf 1044931877553176624) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125355869667490) (lf 878297596391964716) (lf 125355869667490) (lf 125355869667490)) (node (lf 12819226783) (lf 7084360458003596869660) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079493) (lf 122054918258696) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926620958785) (lf 9445732873716808532038) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15906250925) (lf 954870336271843392) (lf 15906250925) (lf 15906250925)) (node (lf 876623) (lf 9297996777246626889772) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 8707745985290935238668) (lf 68726792429613) (lf 68726792429613)) (lf 3408183)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 1071961176731410598) (lf 136352864755832) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832738501) (lf 1008916280579457088) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 8560289126291302236172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11812348040) (lf 3539327) (lf 11812348040) (lf 11812348040)) (node (lf 1564839) (lf 109961767157790) (lf 1564839) (lf 1564839)) (node (lf 1549291054145634328) (lf 13154803780) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980549861) (lf 120959567364166) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 109964250284060) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 1144050654458658936) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 129754385449040) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 8560181066288524214332) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57727649128457) (lf 878300895061114926) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231119024) (lf 9371909845535072895004) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870067985174806694) (lf 8707754990291166740488) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 8781713149551467921500) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3227993) (lf 4765048839) (lf 4765048839)) (node (lf 11215908654132681343016) (lf 1135024766928781398) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14966972615) (lf 1117019164847833190) (lf 14966972615) (lf 14966972615)) (node (lf 7449747505) (lf 129752707727386) (lf 7449747505) (lf 7449747505))) (node (node (lf 14295474329) (lf 107214867136570) (lf 14295474329) (lf 14295474329)) (node (lf 8120639529) (lf 109962706681900) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 15570722920) (lf 14967070875) (lf 14967070875)) (node (lf 141303956283625) (lf 140752253354076) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302559) (lf 783713205909569566) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 9150296715071022415900) (lf 103915996946589) (lf 103915996946589)) (node (lf 17181712604) (lf 1062977062656868403) (lf 17181712604) (lf 17181712604)) (node (lf 141304358887647) (lf 1071964470836330564) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12416524425) (lf 878307492533633076) (lf 12416524425) (lf 12416524425)) (node (lf 1026932878649893058) (lf 900818892795314216) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835915945) (lf 693631313797922828) (lf 136904835915945) (lf 136904835915945)) (lf 3260687))) (node (node (node (lf 110511187370119) (lf 3424615) (lf 110511187370119) (lf 110511187370119)) (node (lf 864788446778294416) (lf 1144039662764933220) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6241820741) (lf 1112497968739041288) (lf 6241820741) (lf 6241820741)) (node (lf 1007715) (lf 1153006175592775706) (lf 1007715) (lf 1007715))) (node (node (lf 14429659287) (lf 138548129915004) (lf 14429659287) (lf 14429659287)) (node (lf 138001528627387) (lf 864793392700719162) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218709) (lf 891809491229130800) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 8560172052492199690288) (lf 17114816747) (lf 17114816747))) (node (node (lf 1859747) (lf 878307491728326696) (lf 1859747) (lf 1859747)) (node (lf 4228341791) (lf 8486276978811053899804) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132963) (lf 9445363544462503018504) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 1044943972181082182) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 4094042157) (lf 1008913531397734458) (lf 4094042157) (lf 4094042157)) (node (lf 8486466157489704943750) (lf 8486529186987256873000) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726115) (lf 792710505600253964) (lf 15906726115) (lf 15906726115)) (lf 3162411))) (node (node (node (lf 147337511141389) (lf 3424633) (lf 147337511141389) (lf 147337511141389)) (node (lf 16443220149) (lf 756690508969213980) (lf 16443220149) (lf 16443220149)) (node (lf 122609976533143) (lf 1112510063635562508) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 12617121852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404224882845128286226) (lf 1026904287253135384) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064438813) (lf 126457260146790) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232909938719) (lf 1112518863486812228) (lf 52232909938719) (lf 52232909938719)) (node (lf 114852675792886373586534460) (lf 8560280138883256778800) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368103) (lf 878307491996762156) (lf 1368103) (lf 1368103)) (node (lf 70922862567473) (lf 7822257242551085383708) (lf 70922862567473) (lf 70922862567473)) (node (lf 9003074085041039229124) (lf 140746616209416) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002305) (lf 8781713137456840015942) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 12684992653) (lf 1026926277485690944) (lf 12684992653) (lf 12684992653)) (node (lf 1486246157188972610) (lf 1026930677746794540) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127590605) (lf 8117459182130410602508) (lf 139104127590605) (lf 139104127590605)) (lf 3244349))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 1135012668542779456) (lf 1433647) (lf 1433647)) (node (lf 1679499) (lf 9371954890327439704108) (lf 1679499) (lf 1679499)) (node (lf 1135037413930598572) (lf 9445624755439914237964) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 417831) (lf 864776900026302492) (lf 417831) (lf 417831)) (node (lf 9076798001593970114710) (lf 10335739930) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 130854501072956) (lf 8121131061) (lf 8121131061))) (node (node (lf 87421711769747) (lf 1144021517937393688) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311925) (lf 1135023663994601556) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 135802974240838) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 8781650074967428808752) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745435815) (lf 1008900883859898412) (lf 11745435815) (lf 11745435815)) (node (lf 11806492703664571351088) (lf 9298023790048298139676) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 131407277777123) (lf 8707655911099364409352) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751809) (lf 1153042459476590672) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 1008922877850550356) (lf 1450033) (lf 1450033)) (node (lf 15906480269) (lf 9372062987713613070400) (lf 15906480269) (lf 15906480269)) (node (lf 1144045712428351662) (lf 8781713105571002810380) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1728659) (lf 86871083409438) (lf 1728659) (lf 1728659)) (node (lf 2023575) (lf 783718703803252776) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 16577511494) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 140750776959046) (lf 16443416757) (lf 16443416757))) (node (node (lf 10537361549) (lf 1008892087766876188) (lf 10537361549) (lf 10537361549)) (node (lf 103916399665309) (lf 1117002668952191000) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838175) (lf 1044956067815817308) (lf 8657838175) (lf 8657838175)) (node (lf 9335178535360133824700) (lf 891820483728162884) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 89464347826477860678582280) (lf 963877534318641198) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630403) (lf 9150611967044938924060) (lf 1630403) (lf 1630403)) (node (lf 8121032807) (lf 8191345235418162102280) (lf 8121032807) (lf 8121032807)) (node (lf 3227913) (lf 9445804952201567518828) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 13356032135) (lf 13356032135)) (node (lf 97318524493969) (lf 1117015862219309152) (lf 97318524493969) (lf 97318524493969)) (node (lf 6107603027) (lf 9150593984532266614870) (lf 6107603027) (lf 6107603027)) (node (lf 8657936433) (lf 8560136011600552755226) (lf 8657936433) (lf 8657936433))) (node (node (lf 116560313385106) (lf 116557897359444) (lf 116560313385106) (lf 116560313385106)) (node (lf 12953526441) (lf 810743600102408238) (lf 12953526441) (lf 12953526441)) (node (lf 53332555817045) (lf 15838666860) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284664) (lf 129757942218856) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076311) (lf 963877533244899358) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697964) (lf 8264898035527627112476) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 5682227753418909384712) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140203773386943) (lf 9445723865418042146884) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 128104984289417) (lf 1026919680415924276) (lf 128104984289417) (lf 128104984289417)) (node (lf 12027664488512300269574) (lf 1026930677478359080) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835670185) (lf 108861046964236) (lf 136904835670185) (lf 136904835670185)) (lf 3277083))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 1532083) (lf 1135043458626453624) (lf 1532083) (lf 1532083)) (node (lf 14295916741) (lf 1153057303420731400) (lf 14295916741) (lf 14295916741)) (node (lf 2007267) (lf 107763951239216) (lf 2007267) (lf 2007267))) (node (node (lf 14429642887) (lf 878287699444989976) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 109964048859200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265136760400524181660) (lf 1112496872717058108) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9372081034554964132026) (lf 8117459201921619902512) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15369347235) (lf 1008913530189774888) (lf 15369347235) (lf 15369347235)) (node (lf 12953575611) (lf 900815593455075356) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 8781343808202534502408) (lf 15369789637) (lf 15369789637)) (node (lf 8658067577) (lf 8560280150977884684358) (lf 8658067577) (lf 8658067577))) (node (node (lf 7315234829) (lf 1116999922454822970) (lf 7315234829) (lf 7315234829)) (node (lf 127556839325892) (lf 6862999537914772619308) (lf 127556839325892) (lf 127556839325892)) (node (lf 1941613) (lf 7231970430594467725324) (lf 1941613) (lf 1941613)) (lf 3375413)))) (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 385063) (lf 116561655914580) (lf 385063) (lf 385063)) (node (lf 1695883) (lf 8265006135112823734324) (lf 1695883) (lf 1695883)) (node (lf 1135037413527748780) (lf 1062926485121794060) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 148439304617990) (lf 3441021) (lf 148439304617990) (lf 148439304617990)) (node (lf 1564857) (lf 1008892088102420508) (lf 1564857) (lf 1564857)) (node (lf 8120967255) (lf 11812134960) (lf 8120967255) (lf 8120967255)) (node (lf 7852564565) (lf 120959433146436) (lf 7852564565) (lf 7852564565))) (node (node (lf 120409073901723) (lf 878296495806578716) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661785629) (lf 1035951069262037088) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579551) (lf 1112518863621029958) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719037) (lf 7305793462074738245692) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503515811) (lf 1035935128222482476) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 1135017067730141212) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108608413863) (lf 7305793433487435923464) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157564759124410560) (lf 1062977062656868432) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 35737416622121) (lf 1117009268907638868) (lf 35737416622121) (lf 35737416622121)) (node (lf 663631) (lf 1117010368754810966) (lf 663631) (lf 663631)) (node (lf 7449976913) (lf 103364428267546) (lf 7449976913) (lf 7449976913))) (node (node (lf 10537345171) (lf 94567664803884) (lf 10537345171) (lf 10537345171)) (node (lf 3825639465) (lf 1026913083681701928) (lf 3825639465) (lf 3825639465)) (node (lf 8255135771) (lf 2023504) (lf 8255135771) (lf 8255135771)) (node (lf 2040055) (lf 15838576720) (lf 2040055) (lf 2040055))) (node (node (lf 121506572230797) (lf 1116999920441557020) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 8265105198911463276568) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313297) (lf 1112519964609069148) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634747966) (lf 8707755023276515573828) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15637749927) (lf 1116988374428614702) (lf 15637749927) (lf 15637749927)) (node (lf 1459221260487139394) (lf 9372062967922403770396) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258153) (lf 8707908112678497615880) (lf 7047258153) (lf 7047258153)) (lf 3244301))) (node (node (node (lf 1188972292462395396) (lf 3375461) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 106114751766673) (lf 1035953267949748324) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 9372081032898448162936) (lf 14295916691) (lf 14295916691)) (node (lf 7047094321) (lf 8707745992987516633114) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677910035) (lf 123154966773827) (lf 1677910035) (lf 1677910035)) (node (lf 16711622825) (lf 1008901983707070510) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 15972884590) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 140753327095916) (lf 8523849851) (lf 8523849851))) (node (node (lf 122058542669978) (lf 1116999920575774750) (lf 122058542669978) (lf 122058542669978)) (node (lf 9298023808193998979228) (lf 6420241642551826022428) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430971973) (lf 7305541231908302716936) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881518900173848766) (lf 8707908145663846449220) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7181033517) (lf 1135014320561684532) (lf 7181033517) (lf 7181033517)) (node (lf 127008023060679) (lf 8265096200508301541416) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129196200) (lf 127552744914956) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3440927))) (node (node (node (lf 900812294652502150) (lf 3457393) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11363716799950966136882) (lf 1144052856904466556) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443416773) (lf 16577036300) (lf 16443416773) (lf 16443416773)) (node (lf 2023651) (lf 122057602613296) (lf 2023651) (lf 2023651))) (node (node (lf 3825410057) (lf 878300893584719896) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026805) (lf 1116998270368809024) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976408625308) (lf 107764152664132) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889361469) (lf 8781541988576371720240) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15369412777) (lf 1116999921246863400) (lf 15369412777) (lf 15369412777)) (node (lf 12819325103) (lf 9150368772665060474908) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644037) (lf 108860778528776) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889394241) (lf 8560289158177139441734) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 59927477723149) (lf 1144021520219095098) (lf 59927477723149) (lf 59927477723149)) (node (lf 127556839325832) (lf 7084387488397454164012) (lf 127556839325832) (lf 127556839325832)) (node (lf 8389501029) (lf 7305793435686459179020) (lf 8389501029) (lf 8389501029)) (lf 3506485)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260741) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 131403519221927) (lf 125357748936804) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794187) (lf 9298023806540972556346) (lf 1794187) (lf 1794187)) (node (lf 8523735087) (lf 8707854071681992327180) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731932296) (lf 3408255) (lf 9731932296) (lf 9731932296)) (node (lf 1564851) (lf 1134992877669023772) (lf 1564851) (lf 1564851)) (node (lf 6510256153) (lf 12617441340) (lf 6510256153) (lf 6510256153)) (node (lf 16712114405) (lf 130855037943876) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043618171440365453450) (lf 864776899690758172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899919622172) (lf 1117018061578109028) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918371161129118) (lf 127555362160720) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527069) (lf 8781532987974186729532) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8486285992611741450374) (lf 1135014320024813612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 9371900838335818137628) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394278) (lf 891787498379329544) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162371) (lf 8707908158857985982556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 73735) (lf 3260753) (lf 73735) (lf 73735)) (node (lf 3288703017) (lf 1026938375871692886) (lf 3288703017) (lf 3288703017)) (node (lf 7449862223) (lf 1135030264822464608) (lf 7449862223) (lf 7449862223)) (node (lf 7449944113) (lf 120956614574106) (lf 7449944113) (lf 7449944113))) (node (node (lf 14295474323) (lf 98965711314996) (lf 14295474323) (lf 14295474323)) (node (lf 4362543129) (lf 810742500590780460) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 16577691740) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 127558113624156) (lf 2039929) (lf 2039929))) (node (node (lf 14832607389) (lf 756691608145297438) (lf 14832607389) (lf 14832607389)) (node (lf 106115557073053) (lf 7822131141761518780444) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101313244) (lf 1062971565098647603) (lf 15101313244) (lf 15101313244)) (node (lf 141304358985967) (lf 999906875724660804) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12416589993) (lf 1144021519413788718) (lf 12416589993) (lf 12416589993)) (node (lf 125908377215173) (lf 900822190659158046) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659657) (lf 9445804897225986129928) (lf 128108608659657) (lf 128108608659657)) (lf 3162383))) (node (node (node (lf 92918464454791) (lf 3539301) (lf 92918464454791) (lf 92918464454791)) (node (lf 797232803100295312) (lf 1135032459752079460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043744303020015894674) (lf 9127780360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380159482652917808) (lf 990876586591518746) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10268893331) (lf 126456924602470) (lf 10268893331) (lf 10268893331)) (node (lf 4094124059) (lf 109963243552820) (lf 4094124059) (lf 4094124059)) (node (lf 12839492372788973043740) (lf 882803945067020336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 7305793455477668479024) (lf 16980599019) (lf 16980599019))) (node (node (lf 319523) (lf 878297596123529256) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 900814493943431196) (lf 4362592287) (lf 4362592287)) (node (lf 13134568226422340206660) (lf 8559919828922833928200) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 8658083965) (lf 9445795923012080205892) (lf 8658083965) (lf 8658083965))) (node (node (lf 1342130966965354530) (lf 109964250529850) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7896134315035445444742) (lf 9150593959243499175976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893035) (lf 6936768482219049484300) (lf 893035) (lf 893035)) (lf 3424553))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1515701) (lf 109961364504600) (lf 1515701) (lf 1515701)) (node (lf 122609976631495) (lf 135799081926668) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 140749300564016) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 954870333587488792) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 117661167124566) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 1112516664463523908) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419772) (lf 1062946276331094064) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125356406538402) (lf 878300894926897196) (lf 125356406538402) (lf 125356406538402)) (node (lf 17114325167) (lf 9297969746852769595420) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 127552476479496) (lf 16443613413) (lf 16443613413)) (node (lf 8657838145) (lf 8707908146763358076998) (lf 8657838145) (lf 8657838145))) (node (node (lf 103915728511117) (lf 963877535526600768) (lf 103915728511117) (lf 103915728511117)) (node (lf 745539) (lf 900825490133614636) (lf 745539) (lf 745539)) (node (lf 13429788191944845590572) (lf 8781532961585907662860) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424567)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 130853696299174) (lf 136352865214584) (lf 130853696299174) (lf 130853696299174)) (node (lf 15906480325) (lf 9150593972437638709312) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712696983758) (lf 8707863078881247084556) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 96766755176584) (lf 83572548526104) (lf 96766755176584) (lf 96766755176584)) (node (lf 1564823) (lf 963857191340261406) (lf 1564823) (lf 1564823)) (node (lf 12691900407449786155032) (lf 13154312260) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980549845) (lf 122059079008326) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069837) (lf 954848892238331932) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557187757) (lf 1144052853481914492) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510338141) (lf 129750358917200) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131228) (lf 8781541995173441486908) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57728185999369) (lf 878307492130979886) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620096901296) (lf 9150593952646429409308) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1908841) (lf 8781541966586139164680) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 9445804943405474496604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3178845) (lf 10134560903) (lf 10134560903)) (node (lf 97318524526761) (lf 1144031966183538774) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714439) (lf 1135043458961997944) (lf 16040714439) (lf 16040714439)) (node (lf 8657936489) (lf 130852219371546) (lf 8657936489) (lf 8657936489))) (node (node (lf 14295670937) (lf 105562781081664) (lf 14295670937) (lf 14295670937)) (node (lf 8120639513) (lf 963864887921655852) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 15570231400) (lf 14698569883) (lf 14698569883)) (node (lf 136905641238713) (lf 127558247841886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52228882915351) (lf 878300893987373086) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905971885) (lf 9371657643955939688476) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 1062977063395098728) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 1153029265336959044) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15637881001) (lf 109964250480692) (lf 15637881001) (lf 15637881001)) (node (lf 1026937276696404162) (lf 9297969753449839362088) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608430249) (lf 8559982881516640485388) (lf 128108608430249) (lf 128108608430249)) (lf 3326223))) (node (node (node (lf 110512261111943) (lf 3506535) (lf 110512261111943) (lf 110512261111943)) (node (lf 434227) (lf 1117019164512288870) (lf 434227) (lf 434227)) (node (lf 7852499029) (lf 98415418146824) (lf 7852499029) (lf 7852499029)) (node (lf 1007667) (lf 8560280126788628873242) (lf 1007667) (lf 1007667))) (node (node (lf 10671546515) (lf 138551552508028) (lf 10671546515) (lf 10671546515)) (node (lf 138001394393243) (lf 109963646206010) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 1112497971423395888) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816731) (lf 8707746005082144538672) (lf 17114816731) (lf 17114816731))) (node (node (lf 11611218083) (lf 109962438205480) (lf 11611218083) (lf 11611218083)) (node (lf 8523341883) (lf 9150359765465805717532) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425541) (lf 84671522357256) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023808577) (lf 1062958370958999622) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 3288702989) (lf 1026922978950807610) (lf 3288702989) (lf 3288702989)) (node (lf 128106595147973) (lf 9150611973642008690728) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 8117360102938608271372) (lf 16846266603) (lf 16846266603)) (lf 3195179))) (node (node (node (lf 1206988891270258692) (lf 3449251) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 16443220149) (lf 774704907478728732) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568553951430) (lf 1153019920293822476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 120958896275516) (lf 2007157) (lf 2007157))) (node (node (lf 10404368998033204142098) (lf 1026927927625547800) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860077) (lf 136352864796792) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 1071964470836232243) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768237) (lf 8707854091473201627184) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 3154452519) (lf 109962706640940) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 8264979100320919928860) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 7231916385199915925512) (lf 1892455) (lf 1892455)) (node (lf 141304358969569) (lf 999920069864292432) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15906349229) (lf 1026927930309902400) (lf 15906349229) (lf 15906349229)) (node (lf 1695949) (lf 1035937877001551916) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 8191246158425383026700) (lf 139104127590573) (lf 139104127590573)) (lf 3277117))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 286725) (lf 286725)) (node (lf 401455) (lf 1135014321366990912) (lf 401455) (lf 401455)) (node (lf 1695939) (lf 9372062976718496792620) (lf 1695939) (lf 1695939)) (node (lf 1067481769849749676) (lf 990868890010124300) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828892453707914) (lf 3375485) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 516135) (lf 109961632940060) (lf 516135) (lf 516135)) (node (lf 6510272597) (lf 16577151002) (lf 6510272597) (lf 6510272597)) (node (lf 8389566565) (lf 140750105870396) (lf 8389566565) (lf 8389566565))) (node (node (lf 102815008792731) (lf 756690508633669660) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221912093) (lf 1008923973939626070) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025162911) (lf 1112510067527876678) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067049149) (lf 8707908134668730171440) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11342766215) (lf 1008900880973979692) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421873) (lf 963880281889751068) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 8781442887394336833544) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224555201) (lf 1062971565098647632) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 26941189365801) (lf 1026937272601968724) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465223) (lf 9372081002112122585152) (lf 5436465223) (lf 5436465223)) (node (lf 9372022478413690945710) (lf 9445795892225754628108) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 107212988088350) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 864783497096069160) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 655411) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 14764703824) (lf 991351) (lf 991351))) (node (node (lf 12684861595) (lf 1008913529384468508) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021045) (lf 7896161310237346398232) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329681) (lf 1062970465587003443) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872510601273245884) (lf 8117459212916736180292) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10920940896786848227336) (lf 1026916381881040942) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1728707) (lf 9298185919634883772444) (lf 1728707) (lf 1728707)) (node (lf 7047274537) (lf 8560280116893024223240) (lf 7047274537) (lf 7047274537)) (lf 3326217))) (node (node (node (lf 891803995751907463) (lf 3318163) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 106114751783057) (lf 1117015865977405536) (lf 106114751783057) (lf 106114751783057)) (node (lf 5704933395) (lf 9298276029010826690656) (lf 5704933395) (lf 5704933395)) (node (lf 7315529777) (lf 7305793443383040573466) (lf 7315529777) (lf 7315529777))) (node (node (lf 116560313417874) (lf 116561319952468) (lf 116560313417874) (lf 116560313417874)) (node (lf 12953526425) (lf 837765197866680366) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 16577822828) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121531563521933496) (lf 130857453863016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365592731) (lf 1008893184392585246) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697948) (lf 8412471988117571960860) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 8560289157077627813956) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128105521160329) (lf 1026927929504596020) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736546106338197510) (lf 1035937876733116456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129425608) (lf 9395896332) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293467))) (node (node (node (lf 756688309946753158) (lf 3375473) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1466531) (lf 1144050654123114616) (lf 1466531) (lf 1466531)) (node (lf 134705007206597) (lf 9395658764) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 108863462883376) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 878288798956634136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126003273486450842) (lf 963875883037933632) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811344028) (lf 1112516663926652988) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2072701) (lf 8191246178216592326704) (lf 2072701) (lf 2072701))) (node (node (lf 15369412771) (lf 1026913083346157608) (lf 15369412771) (lf 15369412771)) (node (lf 12953575599) (lf 7822203199355556839452) (lf 12953575599) (lf 12953575599)) (node (lf 134706081112293) (lf 96766150443016) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590849) (lf 8707854103567829532742) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 33538393350157) (lf 1135009370007896122) (lf 33538393350157) (lf 33538393350157)) (node (lf 110514207752328) (lf 7084360466799689891884) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315742821) (lf 7305757406889440149516) (lf 7315742821) (lf 7315742821)) (lf 3391797)))) (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (node (lf 516143) (lf 117661167542358) (lf 516143) (lf 516143)) (node (lf 1794243) (lf 9298023803242437673012) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 1071933684510752780) (lf 1957999) (lf 1957999))) (node (node (lf 148439304618014) (lf 3539325) (lf 148439304618014) (lf 148439304618014)) (node (lf 1515687) (lf 1026906486611935260) (lf 1515687) (lf 1515687)) (node (lf 6510272537) (lf 16577331248) (lf 6510272537) (lf 6510272537)) (node (lf 7852564533) (lf 122058944790596) (lf 7852564533) (lf 7852564533))) (node (node (lf 6862900449933387776138) (lf 878297595318222876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570810925) (lf 1117015862554853472) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194702) (lf 1112519963132674118) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653533) (lf 8117450201319434911804) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745419399) (lf 1116987274916986924) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 8265096193911231774748) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143526599) (lf 882780299124572168) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124213952) (lf 1071984262045827152) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 3288719401) (lf 1135023667417153620) (lf 3288719401) (lf 3288719401)) (node (lf 6375989319) (lf 1026943873765376096) (lf 6375989319) (lf 6375989319)) (node (lf 7449976881) (lf 107762474844186) (lf 7449976881) (lf 7449976881))) (node (node (lf 12147957907) (lf 107213927612460) (lf 12147957907) (lf 12147957907)) (node (lf 3825639449) (lf 1035920282936459304) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 14764703795) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 15972810832) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730843) (lf 1134992877333479452) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138605) (lf 9150548914451132366872) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838161) (lf 1044957166320730163) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634616894) (lf 8781541999571487998020) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318121824393) (lf 1116999921649516590) (lf 97318121824393) (lf 97318121824393)) (node (lf 1459212463387459588) (lf 9372080982320913285148) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500738601) (lf 8781695088973470040072) (lf 66527500738601) (lf 66527500738601)) (lf 3260685))) (node (node (node (lf 1188972293469052934) (lf 3391845) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751733905) (lf 1035953271707844708) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698602707) (lf 1112466082901360648) (lf 14698602707) (lf 14698602707)) (node (lf 8657707057) (lf 891797393983979546) (lf 8657707057) (lf 8657707057))) (node (node (lf 2080579607) (lf 123158389719136) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 1116988374764159022) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861204) (lf 16577839214) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 140753461313646) (lf 8389615675) (lf 8389615675))) (node (node (lf 122058542669974) (lf 1134993976845107230) (lf 122058542669974) (lf 122058542669974)) (node (lf 1564735) (lf 6641602571436743295004) (lf 1564735) (lf 1564735)) (node (lf 64328745918533) (lf 630578719991365640) (lf 64328745918533) (lf 64328745918533)) (node (lf 9408965512754617893054) (lf 8781695121958818873412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1342104577880981538) (lf 1144021519816441908) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 127007083520135) (lf 9150539916047970631720) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020815994978472) (lf 129751768203276) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3490079))) (node (node (node (lf 900812294652559497) (lf 3482023) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1387172460663054386) (lf 702645114417414168) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1098999269653364932) (lf 1112496869495832588) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023635) (lf 127555160834096) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 878304192119652376) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 1135012668878323776) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 999906881429028932) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 990888681219424304) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15369412781) (lf 1135014319756378152) (lf 15369412781) (lf 15369412781)) (node (lf 12819325087) (lf 9297942725255005323292) (lf 12819325087) (lf 12819325087)) (node (lf 16443580645) (lf 9127460872) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 8707863110767084290118) (lf 8658034785) (lf 8658034785))) (node (node (lf 12685025453) (lf 109964048818240) (lf 12685025453) (lf 12685025453)) (node (lf 127556839309448) (lf 900822191598682156) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315693613) (lf 882782498147827724) (lf 7315693613) (lf 7315693613)) (lf 3522869)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 131404458762415) (lf 126457260105830) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925259) (lf 1035937877941076026) (lf 1925259) (lf 1925259)) (node (lf 69826438291503) (lf 8781641047976964751372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96766755176584) (lf 3441023) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466535) (lf 1144000076923781148) (lf 1466535) (lf 1466535)) (node (lf 8120868889) (lf 16577429564) (lf 8120868889) (lf 8120868889)) (node (lf 16712114389) (lf 140750642741316) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618172539877081226) (lf 878307490923020316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95509714816837451367415836) (lf 1117019161089736806) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918370892693662) (lf 135805256138832) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527037) (lf 9445615774628938547260) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1384489) (lf 1144008872681259052) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 8265105201110486532124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076843046387410583718) (lf 8117459179931387346952) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227907) (lf 8781695135152958406748) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 4764803079) (lf 4764803079)) (node (lf 4362477613) (lf 1035945575126450262) (lf 4362477613) (lf 4362477613)) (node (lf 778319) (lf 1035953272043389028) (lf 778319) (lf 778319)) (node (lf 8657952849) (lf 122056126218266) (lf 8657952849) (lf 8657952849))) (node (node (lf 14295670931) (lf 107214464483380) (lf 14295670931) (lf 14295670931)) (node (lf 8120705081) (lf 837764098355052588) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 14899634270) (lf 14967070931) (lf 14967070931)) (node (lf 8658034793) (lf 129757136912476) (lf 8658034793) (lf 8658034793))) (node (node (lf 121508719730829) (lf 878294296917508126) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472877) (lf 7895918118056491204636) (lf 139101174472877) (lf 139101174472877)) (node (lf 140752589668572) (lf 1062971569863491678) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985951) (lf 1044942872669454404) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 11879653513) (lf 837768496066019380) (lf 11879653513) (lf 11879653513)) (node (lf 8412670172896167502018) (lf 1008916278297755678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608659625) (lf 84671790792716) (lf 128108608659625) (lf 128108608659625)) (lf 3211535))) (node (node (node (lf 110510650499207) (lf 3359079) (lf 110510650499207) (lf 110510650499207)) (node (lf 864788446912544912) (lf 1135032463510175844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 16577003528) (lf 1744981) (lf 1744981)) (node (lf 1007733) (lf 999883785980477466) (lf 1007733) (lf 1007733))) (node (node (lf 10671562903) (lf 136349106659448) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 1008905282241953844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441811996) (lf 1112496871911751728) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599003) (lf 882802289357127728) (lf 16980599003) (lf 16980599003))) (node (node (lf 811043) (lf 878300894658461736) (lf 811043) (lf 811043)) (node (lf 8523358271) (lf 7822194192156302082076) (lf 8523358271) (lf 8523358271)) (node (lf 13134604255219359170628) (lf 8707493781512778776584) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70927023841345) (lf 990900775847329862) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1342130966965370914) (lf 954865384912748602) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8486430125394151096454) (lf 9298167911833444024360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909419) (lf 7231916387398939181068) (lf 909419) (lf 909419)) (lf 3457321))) (node (node (node (lf 147336437276676) (lf 3375481) (lf 147336437276676) (lf 147336437276676)) (node (lf 16443187381) (lf 1008889889079164952) (lf 16443187381) (lf 16443187381)) (node (lf 122609976631447) (lf 990868890009886732) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 107764756545596) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 963877532842246168) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504349) (lf 123158725263456) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 1062957271447273523) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658288700) (lf 1071953475720052784) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125356406571170) (lf 837764098019508268) (lf 125356406571170) (lf 125356406571170)) (node (lf 17114325151) (lf 7084387479601361141788) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 129751499767816) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002361) (lf 8781695123058330501190) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 130304812916909) (lf 1008911878976176192) (lf 130304812916909) (lf 130304812916909)) (node (lf 876611) (lf 9298023798844391161900) (lf 876611) (lf 876611)) (node (lf 139104127639781) (lf 9445615748240659480588) (lf 139104127639781) (lf 139104127639781)) (lf 3522871)))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 130854635831471) (lf 138551888470140) (lf 130854635831471) (lf 130854635831471)) (node (lf 13758931085) (lf 9298167925027583557696) (lf 13758931085) (lf 13758931085)) (node (lf 1144045712696983726) (lf 8707908114877520871436) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10109185075051814371347) (lf 107212585435160) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 2023615) (lf 1008893187614048286) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 13288128563) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 127556637229126) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569883) (lf 954870333855924252) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187741) (lf 8264843990133075312664) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051153) (lf 140749501890640) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131196) (lf 8560280145480326545468) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10920940896786848227366) (lf 109962840858670) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 565315) (lf 9298167905236374257692) (lf 565315) (lf 565315)) (node (lf 7047274597) (lf 9445624753240890982408) (lf 7047274597) (lf 7047274597)) (node (lf 3383707) (lf 8781713150650979549278) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3195229) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783085) (lf 1026943869671735392) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 8265105231896812109908) (lf 16040845519) (lf 16040845519)) (node (lf 7315726417) (lf 140747824168986) (lf 7315726417) (lf 7315726417))) (node (node (lf 14295670941) (lf 107215269789760) (lf 14295670941) (lf 14295670941)) (node (lf 12953526453) (lf 1008900884195442732) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 16577790056) (lf 16846119067) (lf 16846119067)) (node (lf 141303956185273) (lf 129757271130206) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596059) (lf 837756401438113822) (lf 6375596059) (lf 6375596059)) (node (lf 139100905971869) (lf 6346436651858344083484) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 1112519965414375528) (lf 15504023779) (lf 15504023779)) (node (lf 141304358756543) (lf 8560280149878373056580) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15637749897) (lf 954870335466537012) (lf 15637749897) (lf 15637749897)) (node (lf 1026937276964839618) (lf 900825489865179176) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835899593) (lf 96766418878476) (lf 136904835899593) (lf 136904835899593)) (lf 3391763))) (node (node (node (lf 92919001391241) (lf 3178861) (lf 92919001391241) (lf 92919001391241)) (node (lf 483379) (lf 1135033563021803622) (lf 483379) (lf 483379)) (node (lf 7852433477) (lf 135798813491208) (lf 7852433477) (lf 7852433477)) (node (lf 111830139851395718072385586) (lf 8707854079378573721626) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 139647641542782) (lf 14429642899) (lf 14429642899)) (node (lf 138001528610971) (lf 1008908580776837178) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218653) (lf 1112510066051481648) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816699) (lf 8781532981377116962864) (lf 17114816699) (lf 17114816699))) (node (node (lf 12148088995) (lf 109964250382376) (lf 12148088995) (lf 12148088995)) (node (lf 4228243487) (lf 9297933718055750565916) (lf 4228243487) (lf 4228243487)) (node (lf 15638241507) (lf 693629114774667272) (lf 15638241507) (lf 15638241507)) (node (lf 8658083937) (lf 1071965570347958342) (lf 8658083937) (lf 8658083937))) (node (node (lf 7315267629) (lf 1026927929907249210) (lf 7315267629) (lf 7315267629)) (node (lf 110514274869385) (lf 9150620980841263448104) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943843) (lf 8560081960708442816524) (lf 16040943843) (lf 16040943843)) (lf 3309867))) (node (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 2007221) (lf 783712106733486108) (lf 2007221) (lf 2007221)) (node (lf 1108007568553951382) (lf 1153057303689166860) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 122058407919676) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501156891) (lf 1035935126880305176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860061) (lf 138551888052348) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 1071964475467087940) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768221) (lf 8781641067768174051376) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6912548903) (lf 109964250415148) (lf 6912548903) (lf 6912548903)) (node (lf 11806492703664705601592) (lf 8412553052910864777244) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 61029942616135) (lf 7305703361494888349704) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969537) (lf 1044956066809086032) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15906218125) (lf 1035935129564659776) (lf 15906218125) (lf 15906218125)) (node (lf 1679555) (lf 1117002670294368300) (lf 1679555) (lf 1679555)) (node (lf 130307497500845) (lf 8560181039900245147660) (lf 130307497500845) (lf 130307497500845)) (lf 3309885))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 548869) (lf 548869)) (node (lf 7449485359) (lf 1144019867797536832) (lf 7449485359) (lf 7449485359)) (node (lf 1794255) (lf 7084387492795500675124) (lf 1794255) (lf 1794255)) (node (lf 1135037413930401964) (lf 999876089399083020) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 148437157003270) (lf 3391869) (lf 148437157003270) (lf 148437157003270)) (node (lf 93696104730989123072213014) (lf 954848892573876252) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120885333) (lf 11811577904) (lf 8120885333) (lf 8120885333)) (node (lf 8389566549) (lf 108864805060676) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407194837147) (lf 878294296783290396) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311917) (lf 1144031962760986710) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862815) (lf 1112511167039520838) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 8781695110963702595632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503532199) (lf 1026915282369413164) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 1026930676673052700) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777095) (lf 7231970428395444469768) (lf 131407277777095) (lf 131407277777095)) (node (lf 141303956119745) (lf 1071978764487606352) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (node (lf 35737416622125) (lf 1026937276360065108) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 1008922878186094676) (lf 6376005711) (lf 6376005711)) (node (lf 7449976937) (lf 9445804899425009385484) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161207443) (lf 92368641548328) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 109962438246440) (lf 1515577) (lf 1515577)) (node (lf 8255168603) (lf 1466448) (lf 8255168603) (lf 8255168603)) (node (lf 1040503) (lf 14898937936) (lf 1040503) (lf 1040503))) (node (node (lf 14832345243) (lf 1026906486276390940) (lf 14832345243) (lf 14832345243)) (node (lf 103916399599773) (lf 8265096191712208519192) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510321745) (lf 1062970470351863900) (lf 6510321745) (lf 6510321745)) (node (lf 2089087) (lf 8191246189211708604484) (lf 2089087) (lf 2089087))) (node (node (lf 11879653543) (lf 1026927929101942830) (lf 11879653543) (lf 11879653543)) (node (lf 1859779) (lf 9150620974244193681436) (lf 1859779) (lf 1859779)) (node (lf 66527500754985) (lf 8707854069482969071624) (lf 66527500754985) (lf 66527500754985)) (lf 3178765))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 106114751766697) (lf 1135030264486920288) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150867) (lf 9372063005305799114848) (lf 14430150867) (lf 14430150867)) (node (lf 8657903697) (lf 882790194729222170) (lf 8657903697) (lf 8657903697))) (node (node (lf 116560313417880) (lf 117660831580246) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711688377) (lf 864786795630952494) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 15972810803) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315186360) (lf 140753058660456) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 104464276209814) (lf 1026907585788018718) (lf 104464276209814) (lf 104464276209814)) (node (lf 9298023808194401632412) (lf 8486258964412544385052) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930162520133) (lf 6493884492663606050824) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099734106302) (lf 8707863109667572662340) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8560118009301034123400) (lf 1035935128759353396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027736550504384708614) (lf 1117002670025932840) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117020816129425576) (lf 120955675049996) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3326235))) (node (node (node (lf 900803498022609030) (lf 3408241) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466515) (lf 1144050657881211000) (lf 1466515) (lf 1466515)) (node (lf 14832804037) (lf 12013633548) (lf 14832804037) (lf 14832804037)) (node (lf 2007219) (lf 11811815472) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 878294296514854936) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 1008911879311720512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811278492) (lf 1062952878165819452) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889492573) (lf 8560181059691454447664) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12148121769) (lf 1026927928699289640) (lf 12148121769) (lf 12148121769)) (node (lf 12953575583) (lf 8264925057125391384604) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132933) (lf 103363220307976) (lf 130307766132933) (lf 130307766132933)) (node (lf 8658067553) (lf 8781641079862801956934) (lf 8658067553) (lf 8658067553))) (node (node (lf 59927477755949) (lf 1135014320964337722) (lf 59927477755949) (lf 59927477755949)) (node (lf 1044945627757707400) (lf 900818893063749676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389501035) (lf 8117414146134136815628) (lf 8389501035) (lf 8389501035)) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3195205) (lf 548883) (lf 548883)) (node (lf 909359) (lf 123158725681248) (lf 909359) (lf 909359)) (node (lf 1925315) (lf 1035937877538422836) (lf 1925315) (lf 1925315)) (node (lf 8523735143) (lf 1152998479011381260) (lf 8523735143) (lf 8523735143))) (node (node (lf 97316510998665) (lf 3359103) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515671) (lf 1035913685866692636) (lf 1515671) (lf 1515671)) (node (lf 8120885273) (lf 12616958003) (lf 8120885273) (lf 8120885273)) (node (lf 7852433461) (lf 127556503011396) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043492070650799079562) (lf 878300893853155356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 1135030261064368224) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265145767599913156766) (lf 120958292295760) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653501) (lf 8560172059089269456956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503581351) (lf 1116999921515298860) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 8412670146501176623132) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143297191) (lf 8707745983091911983112) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564758855778496) (lf 8707863122861712195676) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 4362477615) (lf 1144030866671910996) (lf 4362477615) (lf 4362477615)) (node (lf 7449731143) (lf 1035951073020133472) (lf 7449731143) (lf 7449731143)) (node (lf 8657952873) (lf 108861986488346) (lf 8657952873) (lf 8657952873))) (node (node (lf 14295441555) (lf 95667176431662) (lf 14295441555) (lf 14295441555)) (node (lf 8120639541) (lf 1116985076229275688) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 14765416540) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 17180917840) (lf 2023655) (lf 2023655))) (node (node (lf 12684861581) (lf 1135014318951071772) (lf 12684861581) (lf 12684861581)) (node (lf 106115557138589) (lf 9150593950447406153752) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490653) (lf 1044957167327445086) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711701987074490430) (lf 9445624786226239815748) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104984289447) (lf 1135014320159031342) (lf 128104984289447) (lf 128104984289447)) (node (lf 1459221259480481796) (lf 9150359766565317345310) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121032745) (lf 8781713103371979554824) (lf 8121032745) (lf 8121032745)) (lf 3293453))) (node (node (node (lf 1188972293469052932) (lf 3424613) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7084346957107568115856) (lf 1117018061242564708) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430134419) (lf 9127223304) (lf 14430134419) (lf 14430134419)) (node (lf 13577380159482921549904) (lf 8560181047596826542106) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 5838675991) (lf 125353990381668) (lf 5838675991) (lf 5838675991)) (node (lf 9150449853405299277976) (lf 837768496401563700) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839366271999406669852) (lf 17181335680) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833403) (lf 7231970450385677025328) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459926) (lf 1144001176099864606) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592315) (lf 6862963500321660567580) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076773038304280644) (lf 8117197971152999383048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 2105473) (lf 9445777908613570691140) (lf 2105473) (lf 2105473))) (node (node (lf 1342130966160048162) (lf 864793392365174842) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 127008023044231) (lf 8265105207707556298792) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 130851279847436) (lf 1925227) (lf 1925227)) (lf 3375401))) (node (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 12685090997) (lf 774702708455473176) (lf 12685090997) (lf 12685090997)) (node (lf 1761367) (lf 1112497969007476748) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 129754184122416) (lf 2056419) (lf 2056419))) (node (node (lf 12416393353) (lf 878307490654584856) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026781) (lf 1144019868133081152) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690034775) (lf 1112511166905303108) (lf 53332690034775) (lf 53332690034775)) (node (lf 68726792364093) (lf 999895880608383024) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 98967590600866) (lf 1144021519011135528) (lf 98967590600866) (lf 98967590600866)) (node (lf 17114325179) (lf 6862999529118679597084) (lf 17114325179) (lf 17114325179)) (node (lf 15638241477) (lf 120955406614536) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 8781650087062056714310) (lf 8658034753) (lf 8658034753))) (node (node (lf 11879686285) (lf 109964250579008) (lf 11879686285) (lf 11879686285)) (node (lf 745551) (lf 9150422824656682041388) (lf 745551) (lf 745551)) (node (lf 8389500973) (lf 8560172032700990390284) (lf 8389500973) (lf 8389500973)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 104465417232550) (lf 126457260564582) (lf 104465417232550) (lf 104465417232550)) (node (lf 8634058124478226382986) (lf 9298167921729048674362) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203773452495) (lf 9445723834631716569100) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11812348044) (lf 3473791) (lf 11812348044) (lf 11812348044)) (node (lf 1466519) (lf 756691608480841758) (lf 1466519) (lf 1466519)) (node (lf 8120967193) (lf 13153894451) (lf 8120967193) (lf 8120967193)) (node (lf 16712114357) (lf 13288210502) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286173) (lf 109961632899100) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899516968988) (lf 1135043455203901560) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371950412022486253726) (lf 129749620490291) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664395965) (lf 8117459208518689669180) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26940786663433) (lf 1144021519279570988) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151792) (lf 9150548916650155622428) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870068535266164902) (lf 8560181037701221892104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 9445777921807710224476) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 3211609) (lf 581639) (lf 581639)) (node (lf 4362477609) (lf 1117010368419266646) (lf 4362477609) (lf 4362477609)) (node (lf 909391) (lf 1117018065336205412) (lf 909391) (lf 909391)) (node (lf 8657952817) (lf 127553684439066) (lf 8657952817) (lf 8657952817))) (node (node (lf 12147990681) (lf 102264246198330) (lf 12147990681) (lf 12147990681)) (node (lf 3825541145) (lf 864785696119324716) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 15570108467) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 130856648556636) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990895282651873420) (lf 774706006654812190) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472861) (lf 8264852999531353325596) (lf 139101174472861) (lf 139101174472861)) (node (lf 17181712606) (lf 1112519964743286878) (lf 17181712606) (lf 17181712606)) (node (lf 141304358985919) (lf 1062957271447371844) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15637815465) (lf 878304193998700596) (lf 15637815465) (lf 15637815465)) (node (lf 954875284611965122) (lf 900814494748737576) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136904835915977) (lf 7305604284502109274124) (lf 136904835915977) (lf 136904835915977)) (lf 3244303))) (node (node (node (lf 92919001325703) (lf 3408231) (lf 92919001325703) (lf 92919001325703)) (node (lf 864788446912512144) (lf 1144039659006836836) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5704933445) (lf 1112485874110955528) (lf 5704933445) (lf 5704933445)) (node (lf 958563) (lf 1062934181703188506) (lf 958563) (lf 958563))) (node (node (lf 10268893319) (lf 136352529252472) (lf 10268893319) (lf 10268893319)) (node (lf 105016045559963) (lf 1135006071808557108) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766869) (lf 891809487940640816) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 8191237171017337569328) (lf 16980598971) (lf 16980598971))) (node (node (lf 1368227) (lf 878304193193394216) (lf 1368227) (lf 1368227)) (node (lf 4228341807) (lf 8412490002516081475612) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418583777348) (lf 8781280757807751200776) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 8658083961) (lf 999907975236288582) (lf 8658083961) (lf 8658083961))) (node (node (lf 1417261) (lf 963877535123947578) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 9371954888128416448552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 7305703363693911605260) (lf 16040960235) (lf 16040960235)) (lf 3522857))) (node (node (node (lf 147337511018500) (lf 3408249) (lf 147337511018500) (lf 147337511018500)) (node (lf 1548469) (lf 711654512695427100) (lf 1548469) (lf 1548469)) (node (lf 118211661586583) (lf 990868891822161932) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 108864268189756) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 1008913529116033048) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860085) (lf 125357748519012) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 1062957276212330564) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672121417788) (lf 8191345257408394657840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125356406571176) (lf 878304193461829676) (lf 125356406571176) (lf 125356406571176)) (node (lf 1581121) (lf 900822190524940316) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 130851011411976) (lf 16443547845) (lf 16443547845)) (node (lf 141304359002337) (lf 9445777909713082318918) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 130304007577741) (lf 1008913531800387648) (lf 130304007577741) (lf 130304007577741)) (node (lf 876635) (lf 1008916279237279788) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 891789697402585100) (lf 139104127639725) (lf 139104127639725)) (lf 3440955)))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 1071961176731410598) (lf 139651400097918) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906611405) (lf 9371954901322555981888) (lf 15906611405) (lf 15906611405)) (node (lf 1076488969238724782) (lf 8781695091172493295628) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237139) (lf 85771571781660) (lf 1237139) (lf 1237139)) (node (lf 1368215) (lf 1144001176435408926) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 13289021510) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 129755660517446) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569869) (lf 963856091493089308) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 963880281621315608) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329693) (lf 140754065293392) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345000124) (lf 8781641074365243818044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10920940892388331929608) (lf 109964250431534) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 581699) (lf 9371954881531346681884) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 990866690986868744) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178761) (lf 9445804944504986124382) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3244381) (lf 13355786375) (lf 13355786375)) (node (lf 97318524526737) (lf 1026943873429831776) (lf 97318524526737) (lf 97318524526737)) (node (lf 184724396580942) (lf 9150548947436481200212) (lf 184724396580942) (lf 184724396580942)) (node (lf 7315726385) (lf 8560081968405024210970) (lf 7315726385) (lf 7315726385))) (node (node (lf 98966516727954) (lf 13422952587) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622745) (lf 1116987275252531244) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 15838576691) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 130856782774366) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 52231030431771) (lf 864777999202385950) (lf 52231030431771) (lf 52231030431771)) (node (lf 139100905906333) (lf 900812294920142876) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 1153057309863182440) (lf 15772475619) (lf 15772475619)) (node (lf 140204578824415) (lf 8707854102468317904964) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 101716705222793) (lf 963877534721294388) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630279) (lf 8265006128515753967656) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 103363488743436) (lf 136904835899561) (lf 136904835899561)) (lf 3162395))) (node (node (node (lf 110511187435657) (lf 3244397) (lf 110511187435657) (lf 110511187435657)) (node (lf 417827) (lf 1144040762276560998) (lf 417827) (lf 417827)) (node (lf 121510330785989) (lf 1112518859460280328) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023669) (lf 9445777885523826507802) (lf 2023669) (lf 2023669))) (node (node (lf 10671546503) (lf 139651064135806) (lf 10671546503) (lf 10671546503)) (node (lf 855787295844221082) (lf 1116994971833925690) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053717661) (lf 1112519961656279088) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 9445615768031868780592) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369314467) (lf 954870334661230632) (lf 15369314467) (lf 15369314467)) (node (lf 8523341871) (lf 9371720694350722990108) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 8191047997842755108872) (lf 130307497681093) (lf 130307497681093)) (node (lf 8658083905) (lf 1153030364848586822) (lf 8658083905) (lf 8658083905))) (node (node (lf 4094009357) (lf 1035935129162006586) (lf 4094009357) (lf 4094009357)) (node (lf 128106595147913) (lf 9298275998224501112872) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 8707655913298387664908) (lf 16846282987) (lf 16846282987)) (lf 3326251))) (node (node (node (lf 774704907479523466) (lf 3539321) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 516153) (lf 810733704497758236) (lf 516153) (lf 516153)) (node (lf 1108003719927611542) (lf 10335182874) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 127555966140476) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426366930962) (lf 1116999920173121560) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977645) (lf 139651399680126) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664121374) (lf 1112519962998456388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768189) (lf 8560289146082511536176) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6912598055) (lf 954857688331354156) (lf 6912598055) (lf 6912598055)) (node (lf 11806492703664705601584) (lf 9150422815860589019164) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 108203214782563847118798918) (lf 8117360100739585015816) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304358772929) (lf 1062970465587003472) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 130304812884109) (lf 1116998270033264704) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794253) (lf 9150593961442522431532) (lf 1794253) (lf 1794253)) (node (lf 139104127393965) (lf 8707754992490189996044) (lf 139104127393965) (lf 139104127393965)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p39952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71a404c6cb0d4e1d4c309872a8d8701c413dc263213903d643c8413080601bc00e8117214242b407a8271068a02fc3f680ef059a42e449b80910d86139c739827b114503d685082e910f242c407a874f140624fc4a6909306fe2004448888f129220244a786a70d961cac30686131271252685681170826100c0378948940703d485681170826100c037827b1293139c85c427b80de42e409e852f1cd503d685890ad10f239cc13d894901ea1b0c3f689cf13ca1d944f046c394ca29845018751140d09ee8508117003a1aac361827b0d2a0312530c75b0eca29a24ffd04d13fe1da453050b180de42b485890b8a17b022485dc0490f671ecc440879ea17336f408d8e68a163045c43c8413080601bc27384e908d242dc2978507191a39cc04b90b0a16f01c40a44949927e25343b28948a16b00cc859c0770f52220c3d08048a1631b0c83050af8f62174c3ff882b90560fe2856c0711c5142ae1ce802f087e0eb4854c80f105d428603890a11c51429e01790a580ee10fc851c7b10ffe20d2850c06f1b7a0464730509f858202fa84ec36d05bd426e1b48392a0ef1aac3614bd18d562f42824c7ab00961e8e43987a29273086c49c48af915e244417d8908915f0bf4188897490f31054205887920e622bc824821b06ca416e10b818f0c35412620a840b0c424272457c7ed06d2412445788a290f301bc04b80711c5221e409e8e6b21361fb41b488af80e238a400f88b705a603d4730889f06660cbc45581c9115e416c0b7487980e2228c0a4887920ee426c39c909d915e083c738509b8826102c28990950a19413e827888e9fb71aac7ed5027a04e09aa84cc2cd1fb5425e02f8090a12b01c41b3908781c2051a4a3c097113d0b5612e82d4927b025c45d493780e224ce147828b028d21e603890869013424c3a787ed0ef624f44a486cd05e21a9415a867d06f62014404887b101621e444686b70de616bc2d485ef1266251c0b48936a1270d3c1aa893d0fda253a848c801211f2244447508d895204f407d508b85360e62407c883101d41de0389076a11301bc04a508786ce0e641478146a10b1efc3d35083873a41ee017907b00e92f462e18bd0a103038483fc44708fd41f61ce807720f70eb483cc7b10ffe205a83bc371042e0a7c0a35075903a21cc3db507380de025a838c809101622323f3c87b0fcd41be1b88216a0db01c40378dc9027a36d2835c07120d30c9480a50678236356a832c69d0189418e11388aea0c322ec46a875b11b9417e0c38594a0bb0d9482d45598ab219e24d8c6ab059626c282dc1830482085a82cc6ab0b7e1b0282bc6ab136141560c18216a0a719c438f504786e6187a521ca430ede1db44fa4fd7833a0a1c7eb87ce8fdb0dbc823479b8f361fb2135c25b04d5414635686d10e89413e4488874a09b1d8c3b78a02a09740fc0d147d590da1f52824c0710a0e052280fc507203d411e03882630dba0b9a822c805208721ec43c50418d321c7a817c07104c640ba81fc7d510da21f281ec5fb02e5052e3f288768293052414d814aa0770b4c71a50398d3a1c7a81bc69d0da21c7a81ac79b101140ce1b48398a06314f42bc502f86c60b7a816c6ab0d2640a414686c0a0571aac34b82c10d8140a629e8594a04f200c3f2c8890fc91fbe36e87488f3b1e743f7828693d320143e9c87b0fa52156448885493631a44360486b90da21aa4cac9b1132a07244f450258ce60a92811c6d10cf1408619780c2948727fc3b98a42a03f03941524fbb84c63eea80ec2630d5a1b7433c4a6594c229943aa89fe9f771b747dd501b90aa22443e7421d8da21d1a10dc21b0532087280cc1570325405e259810e8e4b098c170866905491c8639286610e41405613186d705c9404e35880d9088e11f2808c6ab0d262ca2807c26305bd402e355900aa01b0e041438fd710012f263558bc887371abc0c585410b250e5e1cd828b072d402e16586950d89402634f8578a00f1dfc1b48748a00b0b240e3408180de0202801c38f070e0a92800c06f03fa108c041485f90be204643988109fff0b0c0e38ffd85320e4a7fdc42102620202363c2c70d8d0f561d183d49ff31aac5e84ff780de10740414bd185961b1a5e7c6610ce211b25e6c1ef01052cbe16480d901e12cb60c3859696530b2c3624b27964e2ca45968485165d2f2e16686c697930b343624b2b96562f445e9848517992cae5958bcf090e2f2a595c48b09222f22593cb251656121c5934b25891612445924ff5831e14f42c94ff38d261afa3ecc8810fb13fc61ce854b005a0eba3cbc0770f561e5c40883ae9fdf0af41ca4fed8f5a1f7643188408f331e643ee4feb896a19e23edc8830fb53fa601b8fe78412022a7f2c08b1f8b3f143ed4fe38972105a7f0c6ef0be53f7e01a804a9fbb175410381ce9fb71a443614fd9858a0e6240cc88110313f5e44887ee9fab06d40344fd38fb222043d34fd1806e022a7e7c1bd00d13f361f881ce9f971e9c7e4c8810f651efe44087be9f8f1f047e2c8830f693f0e26286870de93f0605580289f7f10f43114fbd8d5e061c1524fbb86de0b9a7dcc15f00513ede20e83b89f6b0b140784fb38d5a18647d8c18f0b312f762ce85ab17b93ebe0c385929f5b167429d85509f57036423e41af838206bc1524fa985520bac1bd4fa78a7616027d2c15b0051) (ReplayFast.packedGroup 6 0x45c62b185770cf145be39c878ca2db15f4136516b806601228b4c1b500c9459e16881d2a2cb02840875163805601d28b0c41908ce43c28afc02f075945762388bcca2b7174c3de515987b624fa856c43b2159455e00881cea2ab00cc044515383d2430a8a8c43b07a5453e2ae85830a8545360199137841e022a87bc0330115437e05080c0a1b701dc000808aa19b174c10281d0a18f1b741b782e09f5308247e84fa7827a423400480889edf008c05f41bf8b0e0f520d6c1ad037e0a925e6c03707852c9601987a71f92022a530c08b0016073a49cc41917bd22267e48887840a3f42441c03311030814045487b805644da439c0d501e121c61ce90f690df177c866486d887a437a428c6a91271213e0378bcc8e63125c59246b78d523e9a2bfc6a90afd16063548580875b0e741d643b1873a0ec21d5c39d07550ebe1ce83ae8d4b1a9435b472d8d4e1cb2397c6a70e5d1cae3538730878f1a9c39543c1873e0f021e2c39f078d09b61cf83c484b7096c13643c3873e0f0a426c34f1f51212613190da886710cc2128f6e908b10ec530480b887a431a3ebc80b0fad197643d865c850f21ec14347ff90f6213a3efc7ff0fbd1f1e3ff87c68f771ffc3dd47f391061fca3e4c8490f9120e6436885090532224437409d91120272413c889110d2096444884c8ffb21143fe401390e6004a411c87310712076439881c8f7b22043de479391021e4a32ec8710cb90fe641383f8904320941fc47f390460fe23f8c82907f11ef641083f8850f1fcc14347958fe20a1a04ec7bd0139004e3ca80128f271e4c0094fd188623f4284cc6ab21311456037851490130d7c404505f8d5e417a448c44f11210876356821ca0b30b2c82c502d8b6240b2814c6af2051401e356900697971aac5e54ff38d563fca363c6ab0d8d2ca63558b289feb1abc7fa4b2d8d5e2cb2088c07102210436038810c822701c4089411580e204521ecc3a307b10f461d183d08e8b1ab43a242e784c60b9a172c26305c91d36356874c8e8f1ab43a3410f80e2043a229c3a508a50216037808480ff01bc03f46c58d561b12360c6ab0d811afe35586be876f0e841db474b8d5a1d2a2cac6af0b293ec63578fb08b331abc2cc45918d5e16427d7c6af1f5d164e35785928b2f1abc2cb43d787460f5a1e9c3a307a5150e1d38542876b0e841da43bb87420eea041c06f01053eae3588faa88f71ac423d44838d62120a23ec6b108f912063588480877b0e841de509386a6424a808c5bf20213ede1d08fb6a297163c0c9514984e602fa8a3c80f0f410ef620c84650aee0ef28a2c43b082d44ae258912aa28711c41fc83c31046220c40d514187f6101c271513f8ab615ac33c513d88320ee61d083eb0771033e01b839f0f421ed440d80490096022404583c3019e0d740bd9136a27300ec89c513b83c601da89cc03d054944de8108049056e3f5a80dd01b033924fe1d0893e8f4b1ffc3d251358dde1342899c035204144c60dd82a4a25f1a64391512d858a02fa895c4af0cf13e1e00680fe8f2f00bc3cb4433886610b42178f86a25304dc53d41c5838a0a92893cdc5023238c2892c7990f891fd6143880b0fe91f0644187c0a2473a9408e8e30a243008c061511f85860e4288ec5cd0b9614f42cc511b87ca172288cc1bd02ed445e6df91159cf6046c7154f158f421ea644187a897c30e9420b4bdf87420ee2431c02b2209210678686e71e29204e420886310252f5636d87488eb32f7c5ea875917c144361b3910d02990b8e131836d05c5444e889811f023a36d2889cdc7023238ca888c95112f208ac4b8447f8d62199423f510f95de2b9c3ac8aeaa21b0a3c1c8508786e2421a885c67921ce0e9c20b485990f62162884c27302dd441e2238678a20b06647ef486f90de197287ed0fd01fd440e1698e58a20300640b850ff803205ba3e6c8490f9943f600681d2a1f700140e950f987420f8449f50f7805e152c3cb404f907a20ba026c04f0002013287ac11f08b2420a7fdc06f1ff543ce232845f21cd43c61d083bca1df03547da50818d624202876c18304310b8613182e0a1cb12b487250eb859a0a9283fc6b120fd43a680786e2a1cf177c2ee8678a1cb04c427350e3857a0e427aec273054910ce7b78f5d08663d5a7b7c429084e3dba870c0e70181437e3a18512a1bb1ce431050db8dae0b8286cc3a70cf1435e1628390a1ab147c26850d381de0a92868c1991a951fee43187fa8f631ffc3d850cf823201e2866c7330c4120f6441883ca1971ac423f50c7895a1ce486350c9895a431e2978512a18b0e8420e856f0771405e03880a1202d430e0158076a1831ac43568516a17f0ffc1fd90b98d621ab428650b188020fec856c5870c3d42860dc806a8d771aec33c50218056012a3e1d02101811c2e43187c28dff1bfc3858678a13b00fc1ee83d4a09b085c3124f9188020fec2c3861a9f130ff42018a6984ce09940144a658a4e3ac2530c58707b60f52503c7390f11280e41a8843087e0fbc267494d929a253e4a785210a4e3e424a7c94d1f06146c7c4494d8a4614b42948f7a92930714077806a927f106423383b6927305f47d34861908a218228ac41d0109144628a84070a2124de20484110a1d224606e847c8fdf1ab41b787ee8e931ab43a442df84c60c8416f8161111f028401448798596)) (q (ReplayFast.packedGroup 6 0x1c6a991c68709961bd2990c32f07294c7e36583c6a63b0c0c135531b9d161b9c74853199d863b1c3738eb286fb1d541aa837ca62f0d4c1be42e3820a0b8a98ac5d70c0d4c4e3688748a1ab127c86a5311827a12a495b8088a0371eac3d4881120360eba987c4ad087a105a986d2d31fa13efe39c8fbea617101c312530983de0212983c5cf0dca181a982c15302fe073a981c15502a64be280dc0350f42206c024804b04da0adc80d51f38bae47cc20b53018faa1fa2944d28922c94be60ce92f90aa14bfe26183aca5fb104430252fb9f5a4be641287d0a5ef104427152f58bda0eba979c6a5208a0dea978c52f22cd4bbe0988084a5db4b4c21f52eb88d645d28d2c1f70ace4692974c4b925cf048c8b252e58ade06dc87881ef02ee02f404252e388de459a970c7b114054b6601592d88f2b1e5421f51a5810a43c426f860aa2cf10f48d250fb8fb61ea42e981e30fe601dc24e800522ce044a07bc7db0f52174c0f187f300f201dc07b90faa5bf0fe43ee84cca3e315a48f852dd8d56171a96dc56723794b6603b92d58f524b54417843e88cb176c2ec846525af117c33c52d5806a1e9c3d588190f46012424683c2a33f467c41652cf88564b3c21f52d38f7620d2968c1390a254b3e4168fc922a91e563d28834813b02743ca4fdf9fbe09b2964c42525914b3638684e0a4c715d4931513d8aea44f2913c8490229483e212802b244e483a965c81d1061483e01a87a11036483a964c03500ea1e9c3d588190f46483a963c4a50fe53f7e2d08fde8fc33f243f050a181de4282962c11724754b0e7e492a4a58312e40a652bf811e46628bcc02d22f14af60ee84311fc94aee2eb8620a573203487052b78f7620aa95ac1b903523e94959c09f054947068e080fea5630f6c86252af85c21b7c20b5217885e485a956c7a500954aae2358463244a1812954c53d0cf14a9e25b84b50abd4a9601b84310111208640e8820a1c300b487052a3832a094a950c085253f07bc04c529d8ba61fca908c3e124214a6e39c861aa52f048c94b529982624a5e0f78514a52b174c0e75249822649240874fe7886e3f9a949c42102560202948c2af0d494a3e1078fd0a51b04e48aa528b86ee095a944c36d02254a1e41386f2a50b023c941c1f701054a06047884e8abf157c2b88678a4ff12141e1527d87ba24fa911c5d7244507160708480836306c40e2527b88c2489293cc44f219549de24e8416a4eb049c939c0a1022549c620b81130dbe0b82937c47508a549b6051926b88e6114a934c56f22c1499e0b28028a48f106c9235265a2e243c28b6c42f22d9498e0f88176a4c3489420b501b82fa406c428525f81de44e292ec01902e53f8e8738fe29fa7174c0f181d31fa601e292dc7390a7148e61d19238a1bf049c86f525980ce01ac92bc1b5012d495607682a4a4a7010c152525186da0b82927c071083e175c21e8fe323e70e9c8f94fcb81123f2c03a524d883e1c4c23484e8a497175c7f1c0711fc549261b68848a48f15d48f4524587ba119c06080c501aa490e15f80f0a48348ac03a523f83c621c20dfc43b037d48f62b38fb6a477108c0fe8084a473175c8a252378e1a3f6a905c697241548a69148fd0a46b10d409e808ca46701c405080bf02ba00a2918c0bf0d460302917c6d705c548b603b922ba0f20eba914c7b5244f1ea403b52258bb6176433c5223883e18128fdc02f040a47ec7e8522184da080c2bd861ea43f207441f521d88e20f0a900c5d70ad2480290dc56722c148661d0841b082d485e2ea87f2a42b40a430f50e1875a012422a90e0a427065402552118836159c5ef520f84da169489951d78836475a906c5d72159478e21a91e2a4170b0483b52098146114a903c02302e147968f29132a40b08148fe8fd09113218c444879ea40709b483a8fd0a403453c8f951ffa1863c5678a9020a3fb00ac8fdc7b50f5247e60ed8076a3ef1c0433c51f5897619e28f9c41f0c022f86389870122562f8433c51f183e206dc0b88023018147be1b58848a3db479443151eb83b6430a8f4c5d723cf07c430251e59e2a430a8f1c13d011147867e4914ca3bf15d48b051dd8e0e19e28edc41f0e1a1802530c7af0f4e1e647e48a60a3b3106c1ee91d78aea2f7a8eac88723a71ed43d48078a3a31e9c03d43c589120f128e7c57521e11d361b786dd0e9915662b28558a39b46fc1d751cb8a7a164a7e6cfcd21ed47263ba871ea29b10dc8a651c787f6102430251c5888e11f28e1c0bd02ed461621b9184a3831c2c1fc51bf8a8a18128dec5d70c0946ee23c80e4a373205c8dbc7b100e946d61d691b3903220328d8c5690c0946be0da817102ee006405b8064a35b1a6c38f51ab883615d430251a98836159c30251a787ba00fc03351a58e7214328d1c6e105c5468606d80df0051467e7e480888f731c2c3dc8088a33b1b942f9519b802e019a8ccc1ef00fd465e2c383d09fc710f47f151958406022a8c9d01307a5455e10291570f6a022a8abc7db0ba608148ab87f2a323451c1d74fe5840a3f94866518fa316073a8c6d13900c9462e3ef882aa31306dc12c5187883a02028c2c0331fcd453e0ac914ea30720a442b518187b60eea8bfc5ab0095126e35980e7093545f63d38078a2f700bc8bcc459075945de0ab802881fb129407e517588c619e28b9c3f709a1) (q (ReplayFast.packedGroup 6 0x80419cc33913860aa4a21c68904d55106111824906f60ac44b2543d867e1374a1e48f986ee50ec46785190f1a0cfca1e931709be02dc512849311f1509e367834f284e0f1c4d2860d047e086aa1dc071082a100c300870f202a276c386943b287a27e2a1fc16712c950f6038806f026e249c1779116a87710542018605119e01bc1258096a873125c47c5437a0e21bcaa1ac071201e0b9414586610d8950ce341826aa8631e0c1638fdaa85f23e424a8a24a85b137429c542b803e05d2a14c1b502e1509e309875f0d9e4cc2a12c7e704d5501e0389406a8471b2c396542186d61882a0fc01f2753482c7fc8172a62f01bc00f8175275205ca848c07106524052842d08f078d3e1e8489316936b273c4da830313c91f663ec87bf03a207341fb8f8681f7129407d908500f1507648285af1251425603881490826102c84a87850ef21432a0dc32d040150662a29240a82f1b3c27b872ca82b1a5ca08541386ce0e527e6c7a71f921ebc3cc8fcc93d30ac44f4819ca8230b0436247fb88621c2a18ac11905a601ec18a87fb0f59503e20a840303e2181aa06c319205d502e3e9819ca813423c3e7540786d6403aa02c7190c0d47560ed91d4a8070e8c1d29398919323344648028a8031dd47ed509b858e1df484d53ff8d2a2f2283ad07522d94ff614d847c908f1eec4235125894a0b4c07f912526594fee1998396a7f309bc0dc816ea7ef04d49f148238256021224cc82309314fd64168fc9110540662c590188e2f1c5c33c53f38c723d429f8c4b50a194fbe27384e3082e1c5c382846121b14fb613781bb02dd4fae0918080a70710d49c153e9885622029f3c67921ce0e9c98753e583f2020a9f1c1f901094cb62ea932ca7c300fc03453df905a3f2494753dd806e45b2027c04f09a1208e4118830a7b70db41524f119be2077c78853d9a46211b406053d7903e1eec94753d580320e6c1ea53d3807e0f5289bc53d0b211f167e4913687eb076c6f843f383b23b6a0e9c3f3001e0fd407f82d30f8a1e640e940ff85a6047407f53d184ee05ba9e7c1a902ae05ba9e6c09f01da030a07dc11b01f54f2e7f68078a79315cc2b08678a5fb0ffc97e53c7855e096a7efc02d105e20b4418880f10321e8c7ef83ae979b10c45e652218ad21fc621181fd23791c2e01b8fc91032488404543f98ba6078416983f90fe21c2c3cc80ff001a4d029e2c02d07594f0e296843ea6af0f845ef4bcd90323f2401b8bcd011211bc9ab53c189264dc2982d3050d6d4efe01a826ca77b07a403b53bb81c211f28dbc5690c05210e26891b710854ee61ed856f17bd20fe41f881107554ede3878602a59b12b429792cca76b0f6c8eb479580561e52929c04124a54ece20e83b6a7633e9c3d353af81aa143a9d6c08f07c94eae08c8fa6a753092410053a7a24205d29d2c07d04014e8e02f80f0a7434c0412d539f85c2044a9cec833087d45161d191448f6700cc21591550f664dc28cbc43b232d4e6e1628394a7330364865539785360a2c078539595222a1c2438a888f2b00cc215879500914e4e418843ea16700cc01590b2a7234a440a5825aa71f092c1cb525182264944087538d81864e2e0118172a7130bb45685387883243c29c2c43117994e0e09e9154a7030654026537f8e321c5c2bc537d8266031a9bdc421026a0212057c0af00514de623e873097c7055c2068413007a00a25a8c30506160be46034b4d97c64d7c5a682eb16a14d7e5f182ef05ea2f925e3d35f178e168c5e2537783e24c525fccbf90b522ff2790c1e303be3c825d9c13d05a62eca9bac42726e7148421f4beb8b0e085c30f4be3969e2f8c1808bea97e34dcc5fa8be905d62fc29b9d37317d60bdc5f2537385e20c0c5f14e4f805a46449b840d7827a393a069c0d701a600a29b8c02d00914dbe0178076a6db10ac04550bb885600cc85d808aa6d716bc5554fa78f7e3f2421a8fa6a48300bc9204c2b81ba00a2591c5830c3d021e01980868cb7423c353835f2662196c3ce4b2186a208ac0bd9334963f2c7c6158b2109162c8a615c48f091a30c258fcc29163e125c6155369885602329b3c41126cb0ffc30052918d064a429b1c79b11194d868218868a6bf16bc2d28c38a0fb00bc83e508d8822101c621c6af0d5a186a620c033009530fe02083d4987b16dc3624b279f8e4232398cb270e6230f42468489188130f661f849318851cc624a8731091e30f2959c0c701820984959535da27201aa9add35b0b5616bc61b535b978e16a45e1535994c201e29abc1390a1d4d5622c84cca6a720bc9a55351893e109c3f9534f840602329a6c7ab0f52204441783ad087e115428c84e489d700dc13644e589ca0ffc275534b8a4e10fa9a4c7a91f924d0c03a42e38dae0b8a27fc72909fd204e1d68813099d4d1e015803321ee0224810804906ba0334112817b10f509c60778271017d4d16215843ea687000404453418ba6074a99fc03507854cf62938459087e42a41d6533b82364ce60178074a66b0ac499a528588464a12305c5c31651180e30184010c15401e3688503200d4cde25c8110831300a4534818905494cd60d189e993d20e02369c6d30daa105a999c2cd01e14cc61af83c6a65f00640ba532d840e0742995c3df007e06fa994c3a10832105a993c78f0f1a1a445944797873a1e5a992c6d10eee) (ReplayFast.packedGroup 6 0x4576218915ca19f07ac86751a588464692990c2bd26414b9620e92e4a37701048dd546f83e246c2866c1dd219950d62119434a8db0d9c9cd49658b3a2592a35c2af286513ae21884eaa78f1a0c9e34c3d8d2a30f2999c0d9266521462d08850a5df108497753f788424fdaa34c7812131519e20e90f0a8cb036483f514f8bba453a448c6b1112141663499058a8c7102430354618e32107c0fa8606a8bf09dc0bb545d8e32180a7e3cfc702012c6e58c8aef0eca2c6aa02c41f280925d60ef8974a8af107c0e1856902ee47a40b8815702b2180c386945d0032515aa2ec3df0b32482c2e35457a8ae01aaa2dc0d502995166215852d2155515e84c85cca8ab076c83e5453837a01b29ecc0d908ee4f62a28c6a10af14ae63cf92b8a08f411c30d4faf8a7a16d47d7544f805e5136215933ca89715bc1dd5449811e511e20e884ea88b049c80b544187ba2f7aa1ec03526e150ee21293bea87312cc09684e8a86b07fc041507582be02ba7f4c037086241d47f4542f8ad205c2a15c2cd20ed509e01b927ea84b20bca0b541b805e47e2a0bc42b26955046017933ca81b17943de5409887e4a744175407819a21ea9cec0ad00514d4e213851d087d438609390e0a62f07a443850d9874a4362979c02d26794b660fe8608a55b191473c52a394ea123c582521d8d2a1afa8f7c1e3239f109496c51c184064a8a8d1c41b21e145de7e48880a22f00d45255093806a1e9c40c8a4aa123133c21387dd273942260238098a0e71ea49a9506b8836473a82dc3dd076d042e08591a2a077028408a4fc3886a02227d1d2ad102d188e223847a86530ca48f7461d8c46102430e414ba866052c9484dd38846021252bc2d30baa4702529c0a10219293e1d1804322ed292e216921c8e971d2c3f78369068d0df6365943706f928f6038903a93f338ac09e8e7c93b71b3437a49c38d0a1b342f586f2934b01c40378987a226445a4b2c17f0c221ada493c3070be21bca467c67f0b5a201e15c86a486b70d6ca0b47ed882a102c113d05b0435053e070814e81eb1054201801f0816233c07a8227130e201c4938a4f13862594126824313f218144d2876f0392276c3f6817514ae1884835861314a617bc7d14a2584ee05d24e1c227003e06540b84927844e03d400f920b02e923e67ed8600844f089c403d073119d1f8ea12888a8d8708dc193c76f1ce5089e07a88cf049627e41138a532122276c19382eb05de270c493920b016e02f4a178a4e864f233c12589f9047e26941a8824912ca0ac411183270fc6293c2d7876f06f61b0c40285e30fa650e23f1c8cf049203d400f920b02e51b0e1a8837b100e083c19cc86b0ca10c9e1138a53119e092c4fc823f134a0d441248965044603d400e833b067e270c1918a4f213202fa191c2b10b5e1a0c3b792f2844f233c12589f9047e26941a8824912ca0ac411180f50ed2089c1bd88050fce410ca1f8a4f24165112113c415119e100c3728601049627e41248965056208fc4d280f505d20bc418189db13861fb49058a57149e2024a04943881eb233c3a7943b0672276c3f68a57044e424452980f504460924125823f12ca27e44d2878b056205ec1aa8809112a22643e9903528820ba4a1a859b033903d63f68a572122294c365806f04020ba418d8327064227e449389c306aa03d4154868904d61f8c3cd908f111a4c7c31686f2844f0ce44ed943b00e201bc4c38323205e4054a0389f914a6269418382270d86374c0f18ed08d870ce44ed8323205e27e44c39407134a089c038901514a60c1c36190930fda295c3a788f913860aa41bd8801211e202247cc33913b60c8c817801f144a05c2191c33913b61fb452b874f05d20c8c111838d13f20d5447c906b14a628944b282b106f62004847931f0c1a28f41b582210c1e063c5254a3d91f20ce44ed8323071a0944512c33913b641ac3f6878b0d2e06dca0848f98672276c3f68a57119e0c8c1c689f906aa088c174874f13860aa41bd880510021f9c84788f90486269430993310caa09aa47cc22313f21fb452b83550e9e270c154837b100a1f9c038826b0d12294c36b82e706d60942191c987003e05d4835940d064627e449380f50462089c4b289a503060d161b582168673233ca1d833913f2289451e8987068a091447c4345919e50ec19c89f9144a28f400f8171068a422251ec06f0496506a512c33913f250ec467806f003e0074a15824b04020ccc0b9809100ba02fa508c6950c150ce619c801f02e20d144c388cf2112090c47cc1c913490d16467806114210ce6a1d88cf00de23e4a138345100a1f4c19c8201262e088c124823f12ca2694158817b28720674527859b28290ce6467943b11f2509c1a288050fce410c3e9943d14a61b34401882705a21d3c19c8223049208fc4b289a5056205eca1f8a4f0ef628f47e18a250d2a502c2cd9411288b510c4e1543f8cfa16bc352543d8eea293c15a9439067650cc4e1543980de08041118249047e25944d285af02f60672a13c2f105d60bbc52989c3124e1ddc3ba80b7147a50e45274345869e1d3ca20907286730ce419d87751386293c15494328673294c19c8377124e03d41a28237287d23e61a7874f119e01bc52b9427112622643f2903511f2249c1779441012d23e61a7943b0e9e233c03788f9147a50f452982f12882)))) (q (q (ReplayFast.packedGroup 6 0x1e9c7e486410c5635dc6bc8c4f18a635ac6b792a5007204e44058d70ab4b1e5c2a2862b036e19046bb959d1af1568e017842b03c642d4ad0d07d2b3f124c853559d8b0e18743be85c687e30e3412a425f81ce52ba0e8d59d1ada5674101859b005e00cc0f190b521861ebc3d387ab0f323f243d190f7010e0fc4066820304464a540e8825f02a60d64654887aab3b080c01781e32ae1474601781e320fa01dc3d4882f23a242eaacdc727221e1d6c3b08b0cab3306d4a4854f38cbe19a435694f2ab2f047c08c8e52a91b07b4a4655958b0e465c61f861b208e11f43388748ab2710d43de5591807e0f5aac7d25308f20f6285ec03321795636356861c899b127c266558b84ee3dbaac4c7a10f6a4d1aac3c5452af13dbe7b793d0a03700bc80d431382320c4aac2c07708564a2e01b87a7214e41f440c927e862701ec3d787fd0fb20b4c101928b0625560e9898620ab0309cc929557f8fb6073a80dc431203555f610890c2a45b1514916557b8d561ab43c7557983da517aa03c1e32185084621b80330f4e1eac7e487a30112022c10880489a5f0b440864d2d86062aca691c0330112012409c84f1019a202c6968d2f10f5348601780770f5220bc3d587a30f4e3f24215863d073a10fc83e8797281a130c6d28d211a4600cc87b80890092082c1069406837f10ec2c381bf187e559c0d75577886e55d61078a6194c201daab9d1f5022955c6215954b80ee1ebc3d387991f92552aab7c7b7103a4572aa5d54b011555b62e4857b09d54f861ef93e0a99f00bc21580770f2e1ebc3d387ab0bca1e647e48811299e022aab5d4851b3d41e60178459023e41e2a06c42b281955a62b6869d02ed06fe21d8587037e172c61f80430d7a0a94ab3c2150e761872108c0cd06ba084443d51d189264d123ecc2d302321f648e85565831a0622ab1c02f09c2139c22a811720f152be13b94aeaa1b00bc1d7915f0a8a5432a6ed4dd214d55862a2922aaabf104422990e6aabb109caadc521214d556608c8e80aaaf1094853555586c60c7c4244ab1845a2ac2aa9c3a702b200a218bc5eb062d129e82783c6807318f4315802f073a1e5c03b907d214e15342a385e50f4e1ef440c8443094e13bc41483c30782215c01c8580aaa31864286554f857a0a92aa6c5450f2d552e0059294aa93028c2364f818c5a3e02aa3c2d326595516006918eaa8718642e35541979e0b9aa9fc429267954f613980c6aa77432c28b553988de145aa98c49f084e0e7494e9530aa6f4b2c52555358c7a3be2a99c6b10d5a1442a98c82f26a51aee15291310d76171aa97c6ef023a1342a96c4a9253954ae3888790aa5312941fc552786ca0e4aa92c2d124e9217e1d7885f0be5548e1bc8eaeaa431a7c23654b3825e09dc7b794b2aa3f11c4506551da6a220baa8dc62b1b095466101861ca7cf1bf438493e6aa2f18f473655158b1e0f62a89c80f22f15446212933caa1f05642a1550d88aa4e32a85c6391aed54261f784ccaa0f14746b845e9875617a4266486f90de19e2a82c73f0dc5540e01180c4aa030314a7fc02302e953f622c8da6a4e7048c93954fb9052215c42854f9901e4f12a7bc68b29eb3eb435b8855109553ce391878aa9e318b475654ef89520fe27c6c63f0c5a3e328a4c0ef229153b631f8e08a9d718ac73854e988da030aa73c7390a5e1e3aa72c3030295538e0a89294814b029401454e1a07e1a92a6fc26104ca05caa6ec425084e3b920fcc1f929a9536e13382610185536631c8ec8a9af3c143188f08a9ab04bc03f54d381da027c06054d1837206a415254cf8016000497a81cea99b049408954cb81aa0a92a64c0ed013e03928c1d1832609531e252811d07f1531631e862b1e0d530e31c864b1f41530622c8eb2a97f11541d554bd8c563782a5dc63d1bb908661b58218a973192c70e510983724422a5bc02302dd4df613b937ca96b09dc1a148238842208aa59c1f927a144c60d59130a963028409180c0a95f028409280bea95b12e481d54ab86ce0e42a54c12314a549d62599274a94f09841328174a94b06cc1398176a42700c49099100a22b01cc8899114a94740ec09b54a19fda01eaa4fc4a502361342a4ec3a307ce2302a4dc3ff0822181aa4cce83023e3adaa4bc44708d941e603d90790759357e252849f1abd51760fa945ca92b10a42128ea0a8ff107c38c947f28c1524e35783d8a9230f8c034548f883e180420884e0a8c70feca314fdf806a3f7a9c0c277274e05dc0739380a2db00d48b6548d836651ca72ac4a5093e3952a45c26104c60d22a44c26704c6044aa43c0db01aa02fa026c17702ea065401180bf018a039c22a804d228e4f12a42c45920f9520e0dc8064a90302840928277018947d625e91f4a8ff1044273547d88221822a3dc45909a951e636b869d20d2511438f5477804e05baa3ac01927a151ce137817688130fec2048608a8e31ac407082a4a8af0a940ab93d0a7b30d0c082834aa6bf1c3c98952dd8d5e4b72854c3af21524d4a06ec0dd27b10df63aa837c862b077c18a5311886a4c42922d245127d3f960ee8fe48e9741443a549278d0a249a191c2370645436e21590daa24b076489240fb823603ea5a8cb5126bd4b2601592c8a57b00dc95e543f83e2515a0a5c2af029503fe25280fea83f3fcca0f41d38ec650fa008c01103a5) (q (ReplayFast.packedGroup 6 0x3f2401c82231f9a45346ae8eaca3a341f4a73954e9f9b0ea41f2956d0f9935762eb90ad04064c0c7e64313819601340178073012648b48e88d3925aa39e46ae87a70f563f243d18d6d083e00bc62083130c02175c8a68eac8627065473c86e5005e0c4a96ac42b214e41f428c8455291e1c3421590a729ce14b46bc4d5d805e430c03d81191ab9474601780772ac25172870d4d3018a099c15250d5805e047ca5086eb21a934e620f9275288a0db469c4e5787ca173269dc143054934e6a2e82e11092176c3004d17884a4b52539cafb092a29ca4a4c1f5276d161620884e881970134065858523a121ee01795848b1756dc9a245858b0a162a3c9c5d52aed162e83e803908b23ad22c2d07d038600e40178cc11d56331403b842b0f4e1eacaae90a71032204475e85190a5a12141d78ecb270a151474f83df007e10e41ea85cd00d625241e985850b161ae407695ba8197013401c802f073a088c68b8d391a7636ac85a90c300661e9c3d5907d0f46204462083af056e1a2c98187931f9a032c105887a9a2f013468b8d1b807235d268bc1b7007200bc11190b52186039c3d588112a1a09dc01790c30f561e8c62087a9105e204483e8033216a533c24980e921c24d1472b8d1b1a2e39e43ec817b10f7083443d54e7a0fa00bc85a842b2b3d0276065809ca99f45e424993451efd51fe2a291e8809b077c02654279886095aa0cc1172831503605083af0a8a4d1e97e92490c054c164248602a4bf0c9406251f188b23dfa138c3df07a5013602682711cfe3aa492f81b523e1497e1ce81170266530483d51f1a3a210ac01795790a8a0ebc4088831268a4cf428c947f1d65474601c8ec284e300bc1388e7908564744a1f933d1cf5474601c8e8084e3070c01c8271191e3aaa138c1c3191e09c492081c32b0d4706a268eb484e3070c0eb8039005e045c6608cc504ee4f449e7802304e202fc06280ed08aa0a94a2c944d070a3b2c75a87110695324e1c68eca991f15a4abc404d809a39fc0268e7903ae00e40178073036e024c7408d67191e324c215958904a640643d48203075a01d485d8455022e039c8f85019901a205c7e487a5203101360eb802f04ee47047548d73197632dc21595890f52203c03a83af022e15140264d21805e34840ca8c40a38309dc0eb8039005e06dc0bb85450ad20ebc40688171f921e946618d751d5632fc2159346a0cf1c6420f8608a03331048e090f69a4700cc620842b2382022a336c66d08d921c68338d6e89ff20b49e144c3886e12a409e84fe8073078c01c84c310e23aa2629c06924be01b2261c1e3007200bc1ce887100ee41f43158cb9197a1e9c3d88ec50ba61904215957110323b1c41590a70406127428c84c32b6e3acc74e91d1189f10ec39c850d0c4211cc20a84011a45216ead4825304b20d94801939a905315eca8c47cd88b23d52255d20b20ee1a4c0b94257854a567412b844386d2188201cc59b03c6313c01c8c530c1a110a189c3131c61110e017839d00ee1e5c83e8ca9194a1ebc3d387b10a9a151c21880370ba629843cc8fc9103220ac1e1826d041a4c14952844309f2215c42d80d110521f3425581408073313c01c8c5326563a5a629cc4f03c63ab42e89576989f00e480c932b18a6078cada81c3005e0e7403b879720fa1ebc3d387a90a8a1e643df8819105e537ca1385c90b9a15ec2c48641268a503427585190986127474c8ea30d7a557474d880b22ce04e4a388c4f028a38baa13c039038640640f187970a8a4b74a6f802f00ee1ea441787a7103241f4995839d0c8210ac9a2940d0a32130c24e94271d323a8ca67955d04063a6c405873922ce187407085b70b12400ca73501983c600e40e1802f073a01cc03b879720fa18ac3d387a90a8a33346648819105e19049a2940d1d9a146426195711d6e080cadc85c90b9a15ec35c86bd09d63a84aae803f2032161475f9259087203b41e995bb854a400c239873d0cf21bf43c655b987be3a84adbc485270956d60178077085641f431587a7214e3a0c40c932b284e39da385c431087a1c2aacec2132b3956ce218843e98a700e40da8c52ab6304948b255af8d5e1aac2e55577805e55daad6c38d04b156ae9ec82e7068556a6130826502dd569e1c69188ab4b03b48c655a3a88a04e4952559d842a0a92abec3af075a151422a957c98a7078c629557d83da09dc0999500aa9f11646b75539827254e2aa6c113015219e29f3cfdb20ee1a5427450e18142438291fc2612a9d3486017957904ee4f442a28023075e02fc40b80e70f4a45aa01cd23f1a4200e47544d21807234840f188711ae54e060f69380a3a3557475d4d218072078c6904d23a7ce558a690c02f00ee1ea441787ab0f461e9c7e488710f2e18ac111839d1d8a10ac8e88641268a5034690820b041a348c763534184ee55e49e8802302b24024062516f8a5e45ba80dc8190f4d314eaa69578989f046407cc2d32682003407c45e58f02482a0e8c38d04a100e601c8d6d0072166c0f181d12186088c0178ca519523a5cabe901a83a300e4039809303a2078c017803321861eac3d1804b032a1e5c2a2859b044617946528ca92afa3ab22f2c58704a6095c30e85c703da56741b482c7072900e60e880730126568c0f181b704ae569421590a720fa0e743cb802f0bca01dc3d8882b0986) (ReplayFast.packedGroup 6 0x1c5c64c8c910ce629a463381e519ce01e43d4882f0f62477c65785270c9610fc5018cb9084a11541da8c9e8e2f29a463386731922079449e8379199e41f4aae8459196a1c5c657493d8ce6088c534829305120e4449e826504ce2b0c0148a6918ce32445628ce784c6047c08c8caf24ea3202562c67304460a4c144839114d20a545628c9f007e026c10b9602958b29a463391d50ce52b0e5348c670ce632440f2822305260a241c8826504c609844bc88bd1372274404d82f7140a27bc2fd806102e529a6561867304460a541498217040a3304037826504c240040fe816f00a601844cf8a68958719cc11180990ce6088c14a8293042e4004b00867304460a4c1448391040a098c1308ac3158a2b1c1758ce6ac0f08bc4585601ac0207e2b02c12f0a29339e3228ce6ac07081456356018ce6088c04c4ad195a22b6417b8aec9983191466055ff83fa3142afcc06f2be14d264179349105957de0f992eeabeb023c7fd51bf826657d280cc20f0baa077c5304c8983be1e4a628c26504c215d40ba4b0383e257e2339cc89085640645818cc103ee4a1462880330ce6326428a95f701163fdc0988cae9fef3f24416934a8ce740646448b0319824a14628803303ee108c215839d005a4bbc6e98caf024604bc64084a50ce61ed440787f3075e173c8df46738ce6199c04580890406083c09e8cc9196a175c98a843d21ba1c7a581cff716060a2414b826104ce57fc65781312bd557fe7fb8c9916063144afec02d28992c0e0478c990bc619cc33386771ff65354657846d19221c8c22c86ef16053fde7fb8caf2bf707bc9774ff7885607bc2938289052e3fdc28a95fb011e045c078843f105e20f426a845529b557ee13182610dca1bbc3738c91199e0e341a155f7841e491c66450199912406464c95fb0c6218f4afb8cc8abf7322480c8c9904ca098465c856f036e05ca80ccc67005e10ac13282610b1607c4afc8c51012640641d7854502e957e60da95a8abef491c66043b588360f6c1da55f58e32522aaf9c41f247157c61d1803f14d157be15482eb204e21325c1cb8305ee2dd2961c425087e4b0c41655ed950229fc1758a82abd703c405f55e983fe374aaf3c05101e157962599488abc701f404b47bf8f7e03faaf0c1ed0e3246daa66d0030f1d46762a2919d09c10b6e05082db2999577e16881511fa5577622a9480a96b07b4a5a55db8a661e32aecc6a10cf124e62b7893884eb09d42b68176abaf18c476155d59cfe54a471b55d38aea0ee2ae8c6311ae5573e3158d74ab9b1e8c7b755cb8c563732ae4d33d1d69571e3188da4a97f18ac6aa51378a8a52fa87ad0f51cf1446e3188d52989f15a42ec817102ae166488d4b2d965a44dc62755c5a5ba4892ae1c0a1026d56fe0f681b704ee56faae0c40709d156fe062802327a13dbe0158277006a44cc024819501ce3dbaadec1b70ade55e2addc93f22c215bc1f54c8f836e323aadcc5450af6446aadac62b0c6236aaad3c1ed2b4d567e1f591d6a91f1c34a47552b871a54aaac4c545291d561e68b8076ab0b1c3430143b58ace0ed2941c423250520861cf849f1042445a8d9d1b322d9075600681d4aaef0ae40ce55718c62372aab6d22520cd55ae05d8176aac318f47bc55598c7a3b228c3c123230d553e31586311ee554663158f22aa1b18c43158ec2aa0319c438e54fd81b21202a6ac1f329a9533e3188e1ca98314746e450538cca414a6aec02f101e3572a50c70d28c55036a01850c8e2f12b420f852f0e2d0fc60fa83f08e2f1c34ab147058e0a1c5a812c66920494d3e13b8340a5ab09dc96a51f195061d7c54a51c18f6a1edc40787a31a4345fc1d74c4f873605c22c5c04d1a425034017907d0072162c8e091f08b1700e4627802f00ee1ea441787a7103241f4755858b1d3d313e01c87931d9200e401780770f5620441d78545036a537c01780770f5220bc3d38fc9198a3aac21593450c8e557428c8ecb1d7a202c2568139269e313aa2ed5591c7150360268d21005e00e403b87ab10220ebc03b87ab0f4650346ba52e38a324b8aa0ccfcd240d5036019917ea5834b0408951158c8e3a127e6c1b3034e0a92690c04d0b3600e469081b51f9a49042a2957922294e0653c85a1151d3f360ef83a903ae045c7e68e809a4301342cd81d71a42445601c81df1d0141ee740811f1d69348601c802f073a4454690924100ea41ec2a287ab08aa1e8c9c094fc9a4309dc01c802f022e35d469087a1101e4b561d783ad0a8a1154a805115807200bc1d481332afa4d0440b81950f4a31046ba501b95f616a457b4fcd836a4d026aec3af0a8a180a189c41f0c06526ca0c84e68197406c8ae404d805e01340658313245a3574a60907c9abb3aa483e84550856429c28c948f0e1a10ac01780770f5220bc9e18ec68f9b10ac85343138626032c026802f1f9a48b488a81c3005e01dc83e87a71f92206496a87cd1fa213ac101857b0b8e07c46ae91b6a5ab00bc43d91d1a89a3a6288ac1c3005e0f7c01f85cd00d601dc3d5881123a24b540399115026e07c45a952d5838607c40bb80b7281947460fa89492132180a85ac6030c0a46f412c82530bb250c47d885c69f9b032ca1f83129abb50c412843138196013418991d12ad6474483e802f21861eac40883af0d16151485a87a318820adc0ca87a71032))) (q (ReplayFast.packedGroup 6 0x29b43a28a8c951306040144a6d952229b453c81d32c1216bc5498a7f0d4a1a74340904e94db2a44450889f02d629fc948859b0b462a14547818720520f2c1e68a89272a123c83a8a6ca09f2a1c05d8a6d092e123c5428a8b15120ecc26c94968e8b19fc2d486a4838b0714448847b089a0452397c6130eae0d7c352904f0e5d1b6636c874494d31164534933ca2e7107c256870d22e6139c22a965aad031cf41b88512a5ef100497b567f9cde48ec6de567d8d064a44943d28710ed03e63e087db01f159ee1d083e89c930b4c724567988d6519ab3bc505038959d633a866f097d59ce1698e2cace33a041698e38907f116441f84d4acdf10b4410566d8cea198c2364bdb8b4a2f6a5ecc5af0b4616a45ec566b8b72417a329c60f0ca559a63068fb0accf184c329c3c70ca6599643588969cbf3a141698e5eabd304bcaf45663a01e0b8405084bd24e1598624f84350066455a930c3a1254e4982957c4b925ce49cc0a2925f255d597e04c8ffaacbb0004a264bf5a1061ea45fa882f2b65596e08b9082ab6f175c21e92189067149c26787dd10664d12838d28924e1157e2af8bdea01b10443fd4bf5ab6e1e9a5f4c44b0892044a5f2c12324750c2e5f48be506220c2c6064be597d22fd41878be497d30c14184830117d11be63b482f106f641c44e146f78b5a4c021c1c6f70caa1be21bfc6a9056205f4806427f870609fc1bf4c07861a0bec603565986f641149484c0985da0c1c17f8c08a34f00fc1ee91a700d2404c7d79590acaf0264800565587ba00fc0354ed183be3b427c6c6451f19530e32294c2a98b1914a625217873e485a970c56125c14a260509288ac23108cb084275837609d2936c4b524d9532601d94c8aca71a54a4b565183e246da0e9c2b903a558be070962e994f0ed46534d19876a3462067c431019d2fae21d8beaa7df04cc9f7527180e249c28f9c41f23e5455e0ee91569a431e8c4088d20ac9f02849448b50ac9b118c89f564b8ade06f41dd8177017601aab24c7330c35590eb21934aac8f083c9b655b7903256dab22c13925cd4fa601b8739087a480e310861b040615ec90153c1805a590c215843f00664fa43da87b7101e1e8c9e083acac8700cc2158cb8ac3b10acb0e5439885a00d42909438a33701b48cd8167017d50963d494249da3078c0ed8ed0ac831e9c3d58819102213ac2ce83aea3270f7401f81bd0ade01aca2083bb07f6464ab1fc12300fd58f601f8fcea18b0f84862563b884615d491083b8ac7307f497756378056345a970c1590b1a4b820dfc3db037d58d60fe8604ac67411c10b55138c36411c5ea5185a30a544c3da5631a2ee1e9aabac1e32ae9471623e83d2987f30fc8e2562f8a0a4712b16caa301853b7e76f8f4b1ea6192476d4edfac5a3b6431d8edeac5b190c31f8f4eac57482c05f562983ca41e2a2ac45928a9589e40c9384ac4b035c7b55623803201a2336c66d0cee5342625c76f189530863ab875f0ea6308210fc371043d312e3b48c4aac4309041619526a37300dc6f543b1805e46e41d84239840a08e4440561f8f5620448bd55378966049c27142db897a0b6aa1cd537087d491605092448f931f24a1c5393903a4e4ab0ec521087e4b2c8ae44fd8116211c27e554b83d20814aa55337a9464cda0ffc1ff26f5586e21c803f07aa3ebc03456198cf2118c22942118f4e3f248c28210ac2f1f1c41552a9896a12dc208843d0e724c54302861b0e0e4aa2969c06f276643ce87992d2ac2b186c310818f2c270d9410b561183fe583e3879314ac1b04cc273560b805a0eba966c11b22c501ee015807aa4bf04a49f15173883e4b322a0c18b0a8216523f5c0790f5e1eb443087dd22e617ca3e4c1330142497c93a412184d604843e487eaac1316bc948527981b20f2c07892790b2a01640c58028a9f70b1c34994e58f0e41da9cfd39b072e0d949cb805f04a54c063b294e4a46309ac98081a0988f1aa429d94fa96eb518c3104b5181424524038866d0cee2f3c89c8b51017603b415294d102ae05cc014869f21b12d460508bcf246252bc2368449273d19b632f866c8cef19dc333846c969b2d345a88b7516de0bb45b84b7585fe0bcc5ba4c1f983e582460d875f188d58263ae87731845307e3b7876d0eae307ab01c94d160a2c342438b00ac031d44576534dab362c42970c5d90a85420625691672102202a969c3a108324c3a88cd25d00d543f62ba8170a1f7107c386931480eb046c03a4fc380663f0a551c69520ed1f7e552822f15451f1e3e387df21f933ae1da8ceaa1bb10041ff90db86d20d8c37140078f5210ac0f1913b00f2001c08b90fa81ef1ea489d800701ed3f760028fdc99cf10ac87b4ccf8b360132664c43d21b933060f881b70ad205da65cd2d3110132d60ed8792995f175c20f930e993f2b6c56982eb15c52c5658a85a5155d2ab62d185af1559326603c852725c119ce417882d0f523f2486d43b58ce60ed46604c9180ae00a2633c5d715893146017924100ee045c9a64ac583f650123f0c41b0ace180211cc7e104712b0e86187a71f9210ac4414a6987de204a1daca690ce6319c0ed83b514d2319c5618c992aba41f465a845508b232bc20f81330e3212b42744ac38ce60ed431c8cc90bae106c326864b199e32e42b3870f0c0124f60fd8c508e2f07ec2b49118876b) (q (ReplayFast.packedGroup 6 0x2a12110c2570212210493a80b7257e02ec05689e5192a2eb4110893f036a19ac5ce4bddab220f4c21d839a8cd706d405680b70af22f74335955304a6063442d4c95857e3d0c0da80ad04c256bc64a85cd0b96157458a912b04a60144933840507fa4364a0184e309d21e143688f4f8a2e14da7a1d0771beb50c43c384e4992b06d4ad78261049605b462985cd070e41da110c2bf0212210493a80b704ae48ec078943f04422eb66e58e37023239fa110c1f1015a02dc0da8bad17ba094c7ea8365031a4e6c87d822097bb014448c9266975b06d40f88b9da852588c1228b7716c626460e48b52908302b405b8257021202ec4c8946d2736294c1b28bdd24864afc905940d175a21040f89663173315a42e64841821202dc9cd92bf281a482c5ee836904ae2e645ce8840975b0e841dd816d192a499a420c8411e9e05b42e64b9d8e422e725ccc721021202dc9cd92bf281a482c5ee836904ae2e645cec53917392e66390920b257e3a145ba81d702da17347cb90791c4121063908b99175a1ba637488411d011ba637586e91e7d2eb65d4875717592e663908e851e863d4c5cc8df4973b2e743b38753173d2e765d4876d1739557eaaf8620ad2739fc71b811d1d65598e71b8dcb1cfe0b4cb314991857e26440da80f09323095c4c895af197926464c882612006055c1c380b72486314c028891927395a3e81f9576acc7077c5a74991857e0e1c05680b702122e94078808f13212e968cc899084af166ca0a82569717269448b4b7597162ddc17d8b5293232e944c342579322095c5ee824516ea09f4a0ed41d057e4e8aa0ec0b70b3602ec9ad941d178e14f42bc83a1076e1b7c1fd8401155a18842c9499184fa2dd412b8bdd0b360afcb31899126b624fc818499184ae092c977899096eb095c5ee82bf16ea598e9d18bc696eb2f7412b824b2cc6107cb478561016e09f405682450b3602ec13086af225613a4386939b05322dd45f18592ad1f166c4d08171237a0e6ab31c25717ba0afc05b93a326b65074b318bc6a83b2694a0e56638ac209f405682450b3602ec1308b7517c64dae527859297c7163c2eb843b155a18825bac6af0ac209141258b2d2052175c14c939b19923ed4a7e8be308a619e437d873316e92e9e5d385af0b462d1a5d3cb490b4a2e9a4f2c3672c35264602f80928a23144459a8e7c915f22bc4c889e505f224b261cc05901e12b3622986e30cf12ab63568369247d095e5568bdd04a6095c0b6936b15992b7e0569553273a0e8c2ca4aad959a2f7458a8aac959b2f745668b1515be268258ac3650d5e063c91f4adf959a2f742cd82bf04c22c54357959d1fe92b360848adf18722b3455f561b974a051aa06c36714a6261a960c53d0dbe0f342ca4acd83922b3261ccbdd04ae05840b680f514a24d6c4d086df273a30de02c83cd0089095e5ee8256986b16742d48c3897bb06d492142578a8a166c05d82bf04c22f7461a8cb3186e0e8487883fb08024b04a0686af0dbe095c2cb540d8a8a2682960c3dd01e132ce02f8fb4986f30d45ee85450b3630dc0b089a113464e7402c83cd07cd268e2a285a9134530de2a2817102ae30dc9cd829d10b531260f08de2986f151413090030d5e268261ac54526b52f5e3a88bd697132cfc2d68b8897bb151400f80b717b205c412581f113421abc05b84150826100c205859b01760afc130827d134a138c274878527361c7414c866f04ae164a5edc9a5113d2f6649485ad12092f0e61b85a3186916865d385a116912e96960810c966f2e945be82fb16ad1b7e0c586de934725ac2d58a5093432f645ee8bdb1891132e26584c914451b7e0c8939c82130d8c15f8261016e2cdc1708669021244e487741858c563e52085c10b030a169461a41859786042e2ce85ab17890426a06902f057e0d8c1709025072202dc59b900f0212293c13086691f9a1b7c33790c71092042c0c280bb273a064c20283fd09d21884b0d82bf07220ff420282611f9a4e6c05d86210b2251bcb3189a102e216cc0a6878909da1414659968f2d2619f44d1848714155a4e5158a67131e26b4265861306223c7a4d0c78904c23f340b6814d09da1414659968f134228ac5338a51135a132c30985eb1f31268633e89a3090e257c51796911341268e51d89a312c25a4615c872eacc70e447e685b70b6203c40b8824b18a5503615f836305c240941c886df218e212405b8b3702164e6c0c2902f0176091411e818d273a053420283fd0c0e50343c385051966598cb47ca2d1472121c531566391ae598c4c083112d1b17bc7405663890e231a659c921123a121c4954c9580a2094a5ccc1eb0dde2d7259dcc6b1966047c64a4b3786c62cdc8b2900e966f101c2069662966b2cd459b8b9509f62e7a59bc4f709ea2e6259acb37166a13cc59d568bad123b743158ed4ad1319143168f38ac37166c2c847258796432a0c2c1570e49060615f8261054a06140c0939c95130614544421f8306087aa4fc6cf211e081c99851a7a5964e12373d61b234d126622c8499269514a629486e7293d5a1e9369264ad0b11ac932566387fe598ab41c1e32149596e237841122cd48ae8239312a40700b491590c2a22b00dc2189202a0eb1afc7f986910c01413e215880d10223f2440c8831254a4e1427a843e94db10949f49114800f028400347459522) (ReplayFast.packedGroup 6 0x294c188498d986a2f0a188c31103020e5c3c28117120a2ab405d898d1356100404280bb062206041cb8785022e26ac2c28b04935702ec0c08aad120a0c441cb8785131a1e1c08b891b13562cd40b68ba5153e10849cb8081196601742e6935b1d852e962118600966b02b459a49ab81760604556890506220e5c3c2898d015a1e1c4d58b35a5de045c037808500fe0ff404c805d00a2499c59a49ab81760604556890506220e5c3c2898d0f0e246c4d58b05857e05b405d810903022ab44828311072e1e144c6806f0f0e246c14e816102ce2c1461c8acc935705b405d8117084213949cb86210102017c02e85cd26b63b143158ea8931b045c4c3858509ca18844c691db02da107c30344e587f65702188c11712360d9c4828aad0302042405d839714a60c444c384e525ee45043868621131b2e944c689ab1c7618b471449ab823236f43168dce931b39843168e828623042448d8367022e294c0c08aad017601bc4d584e5131a0e8c921803f273a2eb402f831124762a7e75a8e81023a38e2188c11709ca178c0b08085125a2a7c891831117ef1484532431197ee0c446194bad822e2de60b0807e931b045c4d5810912360d9c0c0829d155a26345d692c516f12eb603780ad06ce0a7405d8261010a01fc1fe83ff125a437402894fd273a114c13e8ba982b219e25bcc117017613940378a5302c22b34028805901022bd449694fd153e19ac5329122959b09f40568261273a554c206840f28062b324c6c11700de06045bc83fd013201144c6807e96f3045c04c8080960f39d45bc8e8a935701bc08b80bb13563fec9778b1502c24e740288fb49357045c0c083970f06042448d836714a626ac5838b9780ba0262583c91b06ce042408b8a5303020e5c3c189ab00de02b4583808507fa2cd4933805101312de608e8e2c966b2c1402f8098960f06041cb87830212246c1b3811714a605b46598b049357045c15f806f010201fc1fe816d02ce05844d58b05a6b61734b494a9f9cc22a6e9568e80925b0fec1ff85128cd719ac4968a9f09e62a6a4eace851cfa149473c492d89ea13dc583491b857e06041c849058302584a3ecc1df0fb106361b2818d247d216e4a68a8a882b246c4944257808610eca8a422196f22dfc2488b7a8303060490582bf0176105405b827d175a08840788c3900be018c44f885b2739060615f80bb082a02dc13e8bad015a088412b822301e2011c02f806300b227540c08b050f0a216c0148905125a0ae40e9903f0349216e05d816102ae216c3589394960b060415f80bb082a02dc13e8bad044203c402c8109015a2794031825704c2246c9ce926702ae2ab480186b12a662cd4582491b92361244491418184420afc078806300b2275405d8415016e09f45d68181172d275613086ab282a16f480185b702ae27542a14b97857e09f45d68261172224a45cd939d090a055c5cb86b12005060611082bf01e20164031805f070e02b405b841504ae04243c3878512522dfc5d4939d24ce05845ad818105f64b746724bad923a500c4908487090a24aca728924960b4b7469849d5847a064a4bfcdcb009a3a3a20ac97f082a095c4ea8b052d25275620a82571759060615f923f0302559412946699b7637a408e8e108abb0464716454382ae05c220ac1b70442275435081650b7a15a42a1829d0cd21ab42ae84150e461e249cd4415857e06dc4ea81650a8615740568415022e088405d8b151872499a58ac3fd081a138a2aec29d082a045c11080bb057e03c461c939b257e4e743c28b3b07fa10342744543836e2754350855d02ca150c20a8117044202ec1308b15225632541298365247e06349ce83fd21b213a437e939e992b0afc9d18220974b51746e64b15857e06dc11093a3015a150c08b810904a60d945d249d58a86098496e89d50b8e05c49058157200527562a18221162a32cc129499587420f922a1c54307fa26524d5cc392739150e12581170176150c4bf8081130e13a42068995882a088415f8c39131b05849ce497f822e1b7e08480ad1929150e08b81090d3a07c4056854324ea044c25e87228a87045c125919902c225fc0f8816d0d3a091c20a8257017609845d6898725ba138c97b840d0daa44ac38e85430dbe400a4bfc41504420afc61c8785273a51b49cd8725880a1034a0183691e9d105608b822104ae042405d801d081601bc0388403082625fc0b3841513ca26945d684e90d3a51a43c2816d03e24e6c29b85c70e3a0da428b86710e491056209840300e201bc08b80bb082925fe209840300e201bc08b80bb12fe13a44c3497f857e02ec1108413080601c4037897f01e21e14031939e92ff045c20ac4e3130d088612b810901760884205801500de01c42018413082a02dc7a9824d0496091483c89a5175a13a427195af0d3a51a43c28b9927361c7414c83690ce218844ca911d07a63eac276898d12fe1a044ce969112b525fe4ea897f0eae0be4742498d93c226ac0e4898ca0f3088405b89169fab242420a8403115e181cb46892c9ea722fc1104e5b8232047c72d4f43886e1744aba4c9593ca294a2c2c4010b092e765ce8ae105f22b025cec31105fa2ad2582cffb04964bba420c1af0b99088613e82bf044203c2335cb11160a13ec54e42219082042493a80ad016e095c05d92bf13ca32545d682210496))))) (q (q (q (ReplayFast.packedGroup 6 0x45c41887a303ae1304039825f1cea2cec20d906b0aea11ac23180a124264894aa986090cf21b54924425f876a00ac99e8527214a10fc41787a922c64b345b1825f16d3075c26080731c5a32144c3841b20d615d42358463144a48940ac860916cb1c0c33c4b638a4e00ac852843f105e1ea49668b630a4e10fc41787a922c600ac85284c116ca078c83d4b658a4e097e12f8794849f0c641274b6383c638e25b0c1db21492d7e2eb8533199214e25aeca79046e2a0a5adc3730da24c4c10e871f195e1c725acc77526252d5e16386c096ab0b1c3c38aa296a70da45ea4111872a504c1b18110969f0dc4a654b4b8d124c725a3c69528552a26544806a84f7041413d4b4381c630aa5a0c0d300a12cfe41c87e8967b1a349d081a08db31b648288606967307649964b37a47610842ba906b08ca137c96c4b3583864f82599c0c1018609dc09b4b3187ee146c9aa4b2589b611b258ac4d908d92b860db817695bf1fec3d34ad78b462852566c80f25e92a566108c4b184929de3628bc693b70ed468049ab964a430a403c7d710fe201a4a3c2eb0295246e7e2936c922f2b5c1758ae092170f6c8cb84010bbe0edc5ef8447227d24161ae80cd0f3915c62b892608dbf00cc72746db8a563a222d0ce6b166a39a22c9c1dd03c637522a1c6e321b114f62c2940489cb0da43a4441386d21df41cc43c98db63faa1adc413081a00a2028c27700a10c460d4854285fb38dc759811b1b950606204892d28fa144a028c181057e0144112c29907210426458822d1151035e24888d680b30bf44ed4057896a144a028c0510b36505402880d7016e02b4188818100ae0d6c20183fd00b2499c1e44059862202b405b80510302015c02c839b186e26aa02cc2bf02120c4405680b700a201640c08057120a05b461c8b3f16ea2d8c5a982251cc1015e2cd900500ae018c0ae8415922e246401443c99356425c5c3439b873616845d1439b87362d142cf8b468737169c2d68ba086b70164028859b016e0c4408480bb057e2e9c1ad86a102ca05b429e91cb1faa4c5456f857918720eda1adc311016e01441cd935b174e0164028859b015a246c14e8905155a042405d82bf18720d6a1cdcbd901e90d6e13e82bf04c22b34aa980270a820e6c93c83c92abd016605d8181062202dc02884e5120a1a741ad80590b360574802805700c6263420a8ade80b302ec482891b062202dc028869d030213941ad935b00b20d9c5568cb3152a2a421adc59b155a05940b58ba7205214f42c98be320620e8c21d84150c422b7c20092c1076d016602880b70622241408480bb00b20d6c3408b8f0b5e05ac5a0435b96fe2dac5d1816d03922d6a028c2bf00a21a741ad878320ed0d6e0c0805109ca035c05b831106b6025c05d86de915f184c99846df9516124454344e58f0a0e5a1adc311016e06045cd835b0e9e0e5a1adc31112360d9c06b80b7155a04245bf89050302139454881951671016633f868b1721014615f835b01ae02dc188891b053a2ab40c08109017605840788051128e2b32028c05100b22a12272ca911692017404d435b81ae02dc1888905155a060408484e50a8a1b7c1ad88af072e180c3a7890b14ee17c47688dde94ef2d7c3098809132317acb32865092172e040e48b5c915f04244828311016e060455684e50dbe07642728109062202dc0c08aad120a1b7c1ad82bf045a2cf453d888580ba03c236fc5451cc21b7c4578b5d16be2d3c5a58b5b0ea2527c44289c2915f180c73081dd1d011b7e73085450dbe07743018e808dbf0afc05d890916ba2d545af890b16961a1c1168b3d02ba4e7402b81c70b722d64307817f0bd653d2272c0d7016e0c4448281810212139473088af02d61b7c5a5822d167922be5be8b6903922d5a36fc1dd1d0215a40ed8de889cb02dc1888109166e059405d8109062202dc457891b053a2ab415f80f1159a01645ba435b96c22db417d8b4a81af02dc06b422197de2ebc1ad8c0481af08840c080bb072e37d415f8221120a0c4436f842103020e5c3a792ef02da3fec4c880bb00de246c1b3834d155a042458a852f0f0a03c4659858509ca13a402e805126b6173431084af081a4e7475d8fab27aa29dc06b847117092c565bd8b9f02ce1b3c5a14991844201bc05d82bf0a322c547fd92ef02c2579c9ce42218622246c1b3834d120a2ab40c081090176264434e80b724761c84391874f0f0a1e0c3648b79168608845988b3316ca2e4c5c88b4106b605ec15c822d0b5e2d9ea05889496872e7c5b38b8d17362d0c3408613094e2dda5bcc0b702ce2e5c03f4b778b5e201a598c9910d3a02dc91d87210f061e1448d874f06220d9c4828aad0302042405d8b3104422e5c5bb849116732ce45d58b6b16920d6c0bd822d112a1f4c844819e96ef2414a0e4b31816e01fc0b6816715221a0454aca7d152a2c1453c8a8d0b525a4253bcb3100be29da4c8c0b724862414188899114fa017c5b14991862202dc92180ad132202041fe80b716f22a124c8caad0622246c14e80b7248604245bb806f00be01445c4939d02c226425c4c06f0176009c5664b77971201fc02f8b76971302ec0378161159a01445404b87951a2a442d68a7896f301bc02c805f16f200a236fc0b70dbd2cd628e8e66960b2a2c53b84f7152926ae5c48b868623246c1b38109022e) (q (ReplayFast.packedGroup 6 0xabc5dd4b4f858a0d945a782a501b2145a717c36504820e62716c78728551f8e3f18382967f09ac59f8fac9c571f9412d4e29898a0e0a6fac769046e0dea6f4c5fb225d37561618247072536ee1618247072136d62d4814a9ab70d441bd4d31857a0cb41c84b79858a435c1cc82e916f1221606a88849a4705f40d14d21a4a60f624a1c01d017d0ab6156944291cb250c4a5848f11c9340601280be99cb0af41968392831f186c0c7862097832f042d28c2e8abf106c2af4cb38a8216541d380289933175c30d4c9588c211a48854c858df618022abc1e9040a552c2e980050002073c7e288808aa7154c32b8556990700bcb0f93bc990307ec301453d8e3214f22c2c1fb2ad9097e12f85848a7b501412f853c97531c0c38a906b0aea118c5d48bd498ff18d473943d18d621abc1e84c39905e30de0eb8d5c986b1634a874c33851e0a2c0a645f58bea17e420b47c98832119c3e44c2ba54e56da612c4ad0a5e42042704bef8c8e01325f1c237081a0094454807d120e0c24177896d12ae492480a4bd987fa103c3024bd583f628925e1c12f27c52ebe20783a7074a10142b685b32c9219e25d6cb9f0c0d2eae34d846c974f1bec38390d89743103c1fe8606973f1c0c38a90d89727108c09193eb170a02625c8c2990516071a5c7c02f0e32501430081d72459142628493ba971b05ec11695768c2b05fc30a86b69713205c3d2880d1f92348a5c3c83d0fe64c1c2684b8583ee374a5bfc42b289a4d2c000919e96f31d3c0a54b6d8972043a5b5c02d16d300d402585a528752c9e28e849f21212b8621e880d201a0f5248dc5d10856078c1078a61000a000448d9294907f45343db802b006634823fec03f07be01aa3fcc46523b51fd609e938309523f1a3e5cb27270513c622281d91d0111160eb81db1b9a3aac22296051d211116215820527ee3ad4222965d26d911169fb8ff71d690f564068811179a20c428c95b2862f028c18b435d88e60f6218bc13304ee11840624287846a2a0a12fc411249a49ea03bc52f22e5004e03b80131c52076c0ee81d91b6a2e3c71c419b805a4644620407780ee38c20a0c0430b1e0f5203bc0131c5201dc3258e3680ef38c403b8db50026066c7144077828238bc7188077239e356a0e5c63929ea50ea03bc077002638a4718819b8c72191471d92211c7101de0a08e2f002638a46da819b1c7215a49088e2d005e01dc3d587a9102220bc718842522be56cc32684550a3238f4a478b888283050499581ca8283097c0098e29028238e212fcd5b002638c412f8db501360a1c1ed94e71c590a1e0098e29190a320455c88bf03f60a1c31c8e3b08764802143c137130e2a1212fd2210397072c71d42218a8a476a0e5c0131c5218e4718419b802638a40a0c6451c61033629390a48027066c71680131ab638c40668db5028238e40e58e370ade0f8449c95bd077638cc4c381e308aa32620e5c1411c7218f47184141833638b40098d5b1c6248440a0419b819a36d42c581f1019a36d4718804d0c62191c71d8e3d21f62da20a0d24716fe38da066c0131ab6023c42784211c66511c7168e31250a38e495f811703de06d40fc8e2b0dde149c41f8545220205dc05b91688027097c6da80131c5a4b9471880131c5a38dc0668e3b248e2e12066ce370c6238c204ec033105a3f24b234013833638e4718802d04be36d4019801326da1ed43db87db101e1e8c1d78c410a8a17b40ca81ef29c605c2009ce31033638e431e8e370066097c6da8c7f1906080c066854503de06dc5708171240e0544106820f041638ec128801326120fec20090b11c5e1fec95c401386ee09a463f802d190617b4019839d022e0cbc7158141278a072c3d18013188245ac22282b70139072e3fc8316828320543fe8316819b10ac019802d073a0ebc727880d102e20447e487a510620224620934506ba03340bd82b7050e1f2c0a085d309e2564a0cdce31005a097c6da8c7f1906108c0fb81cb006610ac5b68203041a083c1058e3b0bae47a498a92210a8a38dc1d78e4f2382205c40880890f4a20c409c80cd18824d140ca819b0b5e191c5b582510fea38f480a87790f0622641104b6d9c62097c6da80330396108c2f1802d044642ec9b687b50f6e47043ed880f0f4638dc9e283af188251bc34582b70b9e4c0c0e741cb84be36d40fb8e31005a2e1c71b81cb1c6600cc8e0936d041e38ec87d86471c79072e5c38e3704be36d42118e31005a0e74019842b23824db4101820f039638ec2eb8b79101a1ef424f864716d92e1e5c3825f1b6a00b42b48b8c971f57a47154b8d9c6207dc21191bd1c7610a45c4d33d1c652e1e12f8db516c707dc977425f84be38b45b1804c84bf2e1c71c8b631c6e159c8b0825e970f00ac89d825f007238b45b18e37170e45647174b87ac6e38c25b1ce3116c62e1631e8e3896c738c43188e3b16c6491c7164b639c6200ac5b180770c6238ec3d5881116f2107c12fc25f1c652d8e7188b6316ff18c471d4b639c622d8c0f181df1c7238ac5bec5d728c12dee2ba92ab20d52de6a3f83ae84bf097c7184b75a2f247844064b6d9c7a332471a4b6b8c8e181c3878e3c96d336d4017944d1c652d8e12f8e329677076c7ee91f88dab00bc08d84a51025097e21583b500564cf429390a5087e20bc3d49163259a2d8c5b48071023e) (ReplayFast.packedGroup 6 0x280218fc3a107463c2c2be8f12848f329c20783fd23ce103c1fe83d5260e47cc123860726420c7c1d293c9175a3682990c3a119e618bc67f4da1a60e0f548f982471b423926013902b20b205ba6d0c40f07fa0f5498391f3048e181c36b83a3074e164418f840d074200946d08d41291e4e4c53389eb0b463c3c7a682f905e639243088931139a04544d9837126414e4e3ab939313c609040e489aca91f296c3ab8a5ea7270e843ab860f12d616947a6424787460e9c2c883a11fba17ec3498c7d2726091ca36948f041e3d32a36c9ad0ec626ba981c76d140147ce983930323e54e4e20783fd0c0e08f463e5303881e0ff483a46c1881e0ff482b86c10d2618028fcca1b0b5e25728f9c3a107464c1c18f8ceb080a103c62191f323f22eb484b51f987fa47a28f9c3d5081e0ff43038c7d239b092c6304bad881e0ff41d38021080a2f843689040863f4c1c1ea840f074210145d68cf3063e27966218cfe863f0e841d18ce90d5a1aac15186af081a1014012857d14b6297c3a8875b0e5229744fe8cef063e0cdc4f290c0975b0e846758baca3634e4c275516d8056430c3d480ce8db71b6c74550db881e103416390db072941e683c8a450ec6291a882c92f0ec624aa83cc7670eda298a713ca0f0ece2872712c519214938863688d409b43265c3ab898e9a8335043af876f14cd35065048757140131f663d8a050ec6280263dc76f0ed2298a631c76f1489318646b876311b50f561d08e9523e63b2c1ea840f28da22261fe91b087ab0f548e688891ab200b471091f31c4a31f463d83a323f251b420783fd074a101430286070a8a4f24368909720f2389a444cec707aa3504739802f23f251b420783fd111218143038545075e205c3d887a526de44146028c6318c22e7a444c3d51a8239cc8f991f9111236c26a0d1f31d96329c763930307aa51b44be802f23f2103c1fe86050a8a0ebc40688191a8245b43188da0a6070e8c1ea967a9a83350498151f387423a54a658039239a374473981e928da0f548e691f2a60f103c1fe946ea3f30e8c75151f3813622b21eac3a307aa3a8a68ec4310aad0f56a3691cd07420e8ca6594e507aa347c68e91f31ce601348fc859b07c64c1a8f9d4e5299651b401281db12fa22b483e805f08aa23a406184952416263a1ead4cb29ca51b421283d51ce6076c4be88ad2b42017c47443d5884a5394a65802f267a0ed42068021080a01342c58cd11d720f5431883af1d9a15148f954e587423a52717c2c31c5d538e50d848b141953864788497143522761d283a311ae125c245889d2732231aa65d1cd1ba1523e2cd83a70742532c4b485ab0b5e2934a478a5aa9970e9c1d085a30b4a16744b5948f12cd527e2d185a512d5523e3498fdca8ff061c2cc547d91a6183c46f546d83ae3abc8e683a107463744751945d90f63a528e6d1cd1d5d4f8e4dc82f713a14cc64b385af14a147361d08e95266239cc9f1928503ee103c1fe8d79005a47341eac3a31d461034202904f07aa3b02a21c13126115076a0e82ed05e2264aa0ec97905f62812a06d40d12f20bcc4dc540d85da0bac4b95405a80a25dc18689e6a80b0bcc17b8992a7c73b2ca02820f1d9a0e8474a83a31d464cc4739840f07fa009c202863d0ff63b1c40693e2a80b0e8c75183a11d2a4cc473983fd004e3f4431e87b51d8e203c9f1c84f036e07bc0b8808f0a8a582c6bc53c5940223bc24789f2a09b1abc14e82a10d5a4132998d3310c724ef632593a0a77708cc4bc53a3881e0ff42b49634a7433b1c9108ecca73f22d417588b8a6ab1fec41653318c8a3b2a6a0c40f080a3502996c81f0f762202482c17b120a1f3c0ce530792fa4c0e0ef8bad1d092fd65fa933883971a2c0cb881903952eb620783fd03ea2eb2966c3a10746011c9664d419886350297ac3a107464b361f288c0a58b0e8c1d083e2a5830e84a4e52b9940a272c17589e6a55b283c2428493254f2834a0188f0a52b123424588fea4f7288c5159279874a0e8c24b848b11e64e6451052618d3215e206bc0d7119149469268a37091223fa926c487092a23d2921c753140915c620d8570a45b023cb1f521381da46ea8fcce0f0b163cea845c16100512e0e147908a84e300fc1384b8197060bac1818b80a3c301c425995f2a3971994a8051b384ce49428cfc4e1017a139a8c8c0c72a9202fa8b9c5691b9544be01690a8a2172e1c417426784ce02a49e450dd8c8e39ca84bc18f2052186a848c6af0d562f1a844c43d0c3541e68d983aea0a31e0c5ab5031896a4f22601c4b727912ffe8188aa695632ac4601875717fd41161028edca06316bc57d4a7394e62bc2602ce8503ca39ca558c75d0eda3012550cab1154140363ba9057051608727fbc2990b2a411a2cbc5950b2e14fc3a1843d0c413f760f885789fab03d42d48a189f8f00fc0c885949f8b08546644fb5886a127c8ab46b787b6465a141c53b10b2197414186b69c531b4434887750e39249e26f91ac8be31d9c71445518be21a142d688cf10fa21dc41c88270aa219644934f53a08a356a7a7cdd103c63b2a768c365048a435a727c6d70e4538f675486451d8538ee73485271ccd11162228e6e9c73078c7554e37935e1d944d64e35a212008c8a44e3383c636fa15fc1b900da588c15f816e9c6353840d240a580e200ec0524bbb8572))) (q (ReplayFast.packedGroup 6 0x43bc0e1816e870b340412383d5074e0e9401280c5168e0e142348cd30ec61d4c6248a6699a70f541d383a514c61d5c5358c4986d240749cd81ed06910e16123832d07aa340401280c5168e44141d08987179e0e1417391cd06910cb61fe808104960212123c3d5004a0e5c62493fb065a0cd4123840f074210141b283690c4241144d98753135d31260d283d5081e0e9c1d08405074631241cc829906ca0da431090450b3226cc4d4860f1dba190c7a84c49872e266c01393ec9743264c5cfc763131d268e28387ee933706941ea83a1133618ec3208f3493373d2c3238f3690a73c440f18c488ab3268c998421d874e0e84013857904f205ba0d2c3a129ca08740d283d50c9a3cd2171c3a100360e8ca48949c848f44b41cc421d881e0ff410e85690c01087610e81951d9e0b8ca18824705c60cd47fe821d032a17eca7285e307aa0e9c20283a30b8e15642cc92bb06ca549c67282a71336214c52c875714a1214e346855310a61e6c12d499b93921d5c4e64559843a06542fd92dd05c60cd4123840f07fa0e9c0108405004a0da43688ce507260a241628be1235a030a171c1a50ab208740ca83d507420b8c6698ba1207a35043568c7d045a18dc5cf85fb1336550c67e503d8d560b8c1d095c10ab22e841ea840f07fa36843004ba185c653941d08cf319e22e7c5d04cd3834a15649dd821c85c708740ca82e319a63b3e013942e99a715640d282e312f253941d081d91e1d0b8e171816d081e334c9d14e47808e0f92669c2e3034a156410e94e50bc60f541d383a30bf627ec11686371336154c425885510a227f47d994ca85c708740ca8027207a08740ca83d5081e0ff4171907518f90a0673c82d31c8d069620783fd1d9e334c300419f834a0a040cf4cd39d9e0e841238cd519a608740ca83d5081e0ff41d38027004210145f08b9f25b205cc81c86d12997482c6a052d98742091c6698cd52ad93b3e1d0824729ca15a476c4da193de16f463e4559a9ca091c1ea83a106ee15646d08ed91d9e4b629c9c5bd14394b662ac94ca9d9f31f42de87691439368611b821c9113009406145598ab20f544448377074233ac5cf86ad1a81222610e82470742222411b8ece9113091c1ea83a12b6d1b062438a3085c7009c2b48172843b0b8c10e85598d221aac20783fd074e0e841d28021080a00947ed920b21320a245f094e8843b3684171821d0d8253942f183d5081e0ff41d383a30ab222247d986050b8e0ca40b3876f14a2296c4f189c90a760aa4175868d2a9522261ea88891a81156644483d51a820b8c36083a1074a1ab43688ceb0ab13686444895905c60f546d092d91a81368644482e312b208741ea83732626368496c8a009b430e841d2876d13ee140c4f9848713e22c5634d8b1485c7222436083d52b422224ab283d4843b22241ea821d12b2557c1ea8247111208744ac82e30d56254c1d086910ebe08bc4b78cd327250b8e4ac876f12d5087644486c107aa0b8cac8899b043a55d46d0421d87aa1d7c4d986ad081e10145cf8293043a187c3b785b9135956461718889048e0f5420783a1080a5644af38d410d562e7c3108cd3040e33f2af3c3a10d5a57066758b9eab231b0412383a12b224112ad0cc7d2aeb103c1fe85bf0c0141161079044a8f3193473c52d985963f6a171c6c1048e56842b482e3037a103c1fe8601218e098c1ea88490dae0a7486c86912ae90b8e20783fd004e07f404292d902ea0b8ca3c55a18d8206f4444824707fa56840fe8099010556860de8569081e0ff430281672b4156de1bc8e62ab430e8404a88bd116222e445a822f05d63b3aac9c5692997103c9d1c3fd0c0122263608247081e10341fe83a529960b0c444959307260a74149836906c64e8aac9c889174307ec5d05591881e0ff4202861f0b6a18029d1c6e30ab21802444d4cb05861b0412393a307260cd42078888a747091c1b493a3037a50c41ea9575812a235c3ab88dea99755d44b794cb07aa1d5ca18896aaaeb55d4a6582470d5a0da41c98b9f066a56a2abad4cb048e0a44144956d973e0e5aa65c24729960f52a99c48f11cd532e4b687630ea625ac4b782c708251b061ea86c12a66532c16382c32a9355244b654cb87aa31f4a65956592b2557e3b4896caa671b04a9994e5048e0e8476c8cf119e60f5420783fd074e0084202802517c22e7c78783790c6e3d3430d86d1207246b4aaf89590592030aaafc025058a030aaa5c54f10a61e6c13546c1aa661b041ea94e5048e0e8476c8cf119e62e7c7878379080a0ff41d3840f00422f8482b954b140218dc6a0876d1e9a1b444fb94fd0e9246b428189f1090e27caaa5d4e50742091c76c83d5081e1014a93861f0c6e3d32360d4e5048e0e8476c83d5081e0ff436086070c0231f4aaf81692a95557e1238398aa970d941028952aa670e9c1d1905f0b2a0a34a99896d07aa1b04aa4c76312d554ce2bd94e5048e0e8476c8cf119e60f545cf95491e1e0de4a995549874e0e8c3578595173e3ff61468ffcaa670e9c1d189fd20be2562a8ac50308f5540652d85a9149953f620783a7080a0e8c7fb54e587aa091c1d086490c8e3b52a65c2cb0d81523e35693938da243625a5c2a916954c860e489e2a60f131449251f387420e8c8f3c06107cd38de1d083a319d215f467f4da19c6e266a5d6ca63060e) (q (ReplayFast.packedGroup 6 0x165452d441383821f441ea43f58382235c1ea81c1054e51b4374832d122a103c1fe824b173e181c2f7841307ea4c82153c1c1122a0a9c12288d6854f07041ea82a70fa3011c04c8c60854f070448a83d50dd20cb41b48399057a272434483a3074e3ecc52d82c32a9205f4a4f82a7072e0ba49184747838224541ea86e9065a0da41cc82bd13920b1447f82c32a920a9c1cb82e9045a05ec0d187d10fca0ab21fac3690dba0b9c18e83f48827431c74082fb13c50cb63b18a668383245416386ab0dd20e9c1d181c121b60e54149829906d20d8c5d090d9241627344f585990cf61a4c17b8a1f17a2104a0e0c915065a2f440e0441392de297c52c89cd0bd60aac59f432d8dd2287c48a82c708261d1c097832c8e8f24543a382c70826210449280931181249600d806b00d238b4905824b0d2605da420c24d11811d1e1ea8e27122a0b1c1ea86e91082104c65383690d56103c20683a5080a0e8c49286c7273241dc2db866109ca1d1c287861f01aa5672492c915058e2a8c1ea86e910820da41ca8025124a266c19780c093371d9c4e0492584d2222248ac9250b2624544dc868907aa27bc9628bd10b7a166c2db895913f627f4155817d0bd614ec97c863729e925e609e8012922b482c49248418ece2922392c17f11611ba61ea86e90e491d8624a89008a87103c206829d06c6150a392c7570ea6298a374c3d50dd21c9426d8841241624544e5868f0d8e53ec3b08a1c922b1d4c1ea476197a216dc3b048418ea628b23b0c3d50ea629544e5896d14ba0aac30788511c56215a392c7530eba291a374c59324860f522c9c37707aa164c63e4629a03a279a2c9c8410b2628742de92c48b2721041ea8a550b26136c516868b143a4b145e8859b0b6e25b452e82b1046e05f429d819d25f218a43e744db804a2d1c551909f034b0e841d284db0ec104b649086e882230694088812d022e00940628b47017d164e3b48773148d0696905811187aa04440d28c7c87eb103401281131346043a0d2c1a507ea04441ea82610d3a523c6a043f5825a045c08883d5004a0e8c06280bf28ca0fd426c876f13e6122c4fb43f5825a045c01280c5064b1a6c1d083a508d90696096811702220f540128a0112f20fd426c80c5025a044450081a50b261a7436b83250e39164e1d089e305de09dc73a43f587420e945d581a507aa04b40888a0112f2045c0128d4120ca4c92096c12d07aa1dbc392812d0b260fd41ea891509ba25e63b98a44922b1c9448a492598fa0f523a8c3a707425142392c751025a164c1fa81a507aa1c9426e8e2912431dcc3af8a488e4b04b439283d48ea304b41ea87510e4b1da43924915922a0f52482c77318c51d463558593074e0e9438282891fb50e1624a88ee825b0fd4013812d070a1d4419e833f02e90e161c28751822204b41ea8c7d0ea2482c4904751804e4ea21c2c59307ea04440d283d509ba27dc3ae876d141238a4500412d8b260fd408881a507aa04b41c284dd0d321c744fb86d10dd31d745044385822206941ea83a7074231f43498750825b0fd4096833f03da04440d283d50742368476f412d87ea164c0968111034a0f541d383a112f20e1437482790ea336842bc46e9940a0f54013834302de416450087511f7628221c2c135074e0e849bf833d070a08f22c9c3f5022206941ea80270b261ba45028721067a0cfc0b781750d32416448246e987aa1b940888c7d07aa06941d086e90dca482c08881a50742009c4908edf03da39240ba492187aa009c6d089ef0b8605ca2c9c8410b2524560888c7c921f0e941d1951490831da41ea459387ea04440d283d5004e164c4208721067a0cfc0ba8699120b388438d48418b2631ec1ea45938b261c92314c8550c5221423b0c69508d91c960d283a707421c9434993930af11c96013920b02e62f4450e459387ea0694390833d067e009c3488175074e0e842bc85bf28ed0fd608881a507aa24541fa859312561c943b58761125e24c434886d10e351c962c9892b0e4a482c4874725924a009413480bf0b2624ac088891507aa51a43b4892e8b270fd4088891507aa1dc429c892487eb044448a83d507ea1dbc49543f5822224541ea83f50ee624921fac111122a0fd4a3488e309b2247420683fd074a0e8c9f3828f2196122449043f587aa10341fe8025125e13a43b2892b168e58aa123c2b7120908f62c983f51db5070601382c7095504460888247133606941ea83a10e4a2e844c481c1058e08f41ca41c182220f540d283a10e4a2e844c482471336070411ec335070907061ea81a507421c945d08405081e310c6758111048e266c00d83a3072a4e6c14781c11892092c11e80650c421b4438e869907ca2102624c99b048e0f540d283a10e4a2e84088838513130cc47f74111834a0f541d08111057a1c945d0827707290e160db947682230f541c28247239a091c4cd898902212e86207840508870d942214989804e07040b74111834a0e8412383d50e4a0e145d08405081e04444c4946d0c4207241b48395063a278c3b189e6931309146304385870a0b1c012962c8e4b1c9432086291e711c9679b86351ea10e165a382c7022210341fe838509c204cc1ca94130e4911a62f58988870b06941ea853907421b6c98d8a4682230e1468082c5081a044401281130636043c123899b004e) (ReplayFast.packedGroup 6 0xf54653948f0f1d236e0f384f089ef1acc3b684f6892323dc93d940309211b06084869d0d221a6c01280c324f6500c2488a45090a28da248c4910d81228606b88bc89ef035c63189f689bf19fc2cf86a4850b035c3b988bc81af042406b88c50d36137c45084f707fa02041d383a1074a0a1465388db19a60e6414e86790e0a2f3a669c33506620b0ca3b48db8212009c00d802511b50a161d383a5072e3924148867905120a12148c291053a0e4227bc3fd09be020406b8109081e10341d38027074a006c202802519a61de43c2838d194e231446488df11421a6c1138e490cf21abc62190b909ed392620680250dae1bf4089898699a704246538e490d36523c6694f8d8eba1d5c5224b1587420e9458a4f8b8d56235a724c0d71189389e34d948e89bf042406b83a1074a231434d84df08d934de1d383a518fa156435788c70d32408a524c7570eda2922463c3a7074641d42c840d782120e9c01383a50036009406b83d51a6e1ab436888c71192329c3b686790d22235a463c1091a6e401c46386d10d5a0e9c1d28ca70cf21a4424388d69a6f035c669c3d50212237c3ab943111ad035e0848027003600943c2878301ad13dea3e8d36844f089c27b48db8f0a1e0c72448518c26334a403c2a1052a2e9a2d3c5a71de23e347c545a7a9865314782428585260e420d1c2b902fa169c40381a2844f13b42798fbb118d042608482848363215430788508213089ca0a81090362389c46d428582120a12840c3a1074a1a8c2364e218bd628b2452ca511466288c24380bb144d0b8e20783fd0c0205b43034109836222a411381b120a23884084823306ca34c4456422791b607043a788a505c6166c46b88b5029642040d8905102120d9445a88db1c42103c20282e905ee22e48638226a1032294142c1b111520a1446d421d86660872171c1b105c5087620783fd0c0e08725eecbdd12d931f6a4f89690b5e296a460cc7d257122960d888a511821a4c00d806900ca16f45e448c1914a4b042de88c0a0f317ac4b648a58362009c0b944f789ee229283ac40f0042006c2028025074641960c78cb30c35414645482371179412e82f873ca07f168c4c74edd874e0e9413095d898fb31f49f14e2d8d561ab43c541b1836206f497a41b18362060c710821729fa086a511ca5111f6123c519473daa021cde2ce85a314a116fe36784a7894e4a420d8c405081e06c43108e2b11b6237c45888d30ea6202444a88592086259446884c511ae168c948816b116913162df8e2c836306c41b485930e7a13143bd88db144622f2262c6ad03620a4c1d383a506d2164c39b86790e76236c26288b08363236c0e081b10efe1df47674e2b874e0e8ca3f4a23916208bc1a881c10e9e103c1d384050746235c33e82b51446187c0c385950b3616ec2da86a526c238aa511c2b50cfa07043a7874d11720bc437c837b11a220147d7904311a6168c35241b1994e236c0e08a2303622302262c8bd045e0704710840d07fa009c00d80250f222324153869511a613844628611098a3bf2511c8b1117a08bc7108e6b1cce0e8cb0e8e6483631ab41d0801b004a0e8c1f183e5144606c403185070a0603925d5c1870b761652511c3a107461e442e183e294430a3c14f81c691ef49ec47b84950926291247bc8f7175623fa47aca2111ea3b744794a2194423b742468a22944328c42498a20a07b3fbc76fd03d1dbe28c424b8a36a07b23dc47f848b11e93fbe20683a5080a0e8c23d90cb01c2144a7ddc3a5074603842414f3985760acc5004f118d1219f44e44edf891e12345224edd8912121447b4ecf804e006c0128e49913a23222c9c59303822812374c1c10dd229aa716c40f07fa0e9c1d0869302d2181c2bc44699c5211a44c94e298bde17b452a4e219c4238a40e192f49c57166c0e0874f074e0e8c46885c50bd6166430686509c534b040da8e21844622a446d8e29050b235c0e985af10ea423c14292cd19090a160e0874f074e0e8c142817b02fa388445888d311be3ec4306931e9c53088c1718e27a5ea166c454801b008e01a42de85b711a2234c34285eb25f6067a710c3a7074605ec0be88b11f66234a6d0c1c10e9e286c4e989bb05ee052a642c2b91909334e3088a5e9353183c4d4486990d22194821908f03a626b44048a6698fb0c0c17889b698970ac46258805189231f44f18c85834640fc0e94c498562312263ec2b1050a05f46fa82f113bd31ee50089fd18c30ae40e9817d2095312e82187d303a6068c0be8a5a98930d3c1788df49323166c0e0874f074e0e8c7d885b10c1a284c4c883c6980f0d3c178837a97bb2554181895897a3371c3778dbe86bf0d7cb3347d1852e1f422a1c3690a8504b628c812c9757124493c4ba1813e484a5cfc5db19092e360ec95468d1f1a3c1354b478b5e2e3259fd5ff166d0f2635683c8954700fc5ee49c1860e301a4dcc75f1895221601783ae85930b24442421f8486087a4d1c41b25b5266e34890508a1311342844141887605020e0c6e50381033e01580ce842300ac108492588624fa248ac43b2b2921061ff92a88fa30a3cac74747ab5e4472209c3e12c950fd62979080865b1aaca7942a7874e0e8cb3541c187aa070483c83d50ec624541ea86e903820cb41b482a728da0fd41cc828d05861f4420987468fa30e9c1d1859b293e)))) (q (q (ReplayFast.packedGroup 6 0x286c2538777143a1dfc4f7867d056a1d3c2cd86a510ee1f9426d887f206a172c4be8307046a09fa2e5c16d263a26ea26dca1b0cfa0ad42cd86a510fa21ac26d455186be286c0d884a70efe27bc15a8777143a19f43a785511416172c2cd86a510fa21ac35984db942617ac26d46b386be286c0d884a70eee287433e877f13de0ad43a7859b0d4a21fc81a83a7074a1a7c80e89d3180e08d44be816d1b41172e50e867d081e0ff41d383a10746417c50b85a30d4a21f441c85cb142640240b486068b970e8c1d3905f142e17ac7d6455191e2125450d44db874e0e8c2cd85c51f6638ac4cf860d045e1942253c0d707aa1dbc4f7824d058640ca1afc35f143e1dec0e084a714390d7e0d882cb06be28743c08fda86bf06c41538a170c1e1b940e08753098a1e1c50989ef0bd61a141aa931f112620947d641b192ba06c450d84db143a07043a787870ef627bc50f82b1046e0d541af88c7142e183c2d2817d16ce4c7a1afc1b11436136c50e81c10f0e27bc3bd8a1f06aa1b2c4ae823705621d3c1af8df51002423c40483c7133e183c4c88a1686bf257426d8a1d0362286c0e0878713de1dec50f86cb06aa15444dd859b046e1d3c28c80d7081e009c00d8405004a0e8c183830905c625f420a816d00fa284c2e485eb132218844cf861306be388caab8f788aa30ac43448303204e37d226dc1b114360094a34878109b6179406141b192ba009c35985cb0b9a284c2a88a1d03620f543b7875713de287c1b4898902e506c63a78777119e287c46388750362285a2a8ca130b5e103c1fe86e503821d8c0e985eb0c0221fc81a87e70efe27bc37b8551189226ec4be89d30642431a3f3ca1f118e41d450b860f1f41172e2e583d503821d5c50e8a1f0cab1a64653948e8b972574359874f0caa27bc3c2877f143a287c33e81d30d9621d443b908f104e20242e5899e8e4b0d8427d94228b970d9406b8245143a009c00d80250e4a1bcc2f185ef012e25f403e85cb082a1a7c9918a0a8b970e9c1d085790b96085c2c4821a8e4b035c00d82e921ae01ac04c46558e9e257415c85af074e0e9411b8ca70caa287434c8777143e0d54347887f206a0dec3f38ba70cf21bf417486990e4a26ec0b68e4f12fa0bb44e947e7881e10143578c432b5e34f43078a168e4b0ba434c82eb05fe274c4be85fb1c9d1a3e3528681162a282a32ac37705721acc1d383a50dca074c716878b10ee21fc3f290351892274c36e901d1dba1a7c4dd8a0b06061a3a26fc2ed1cc108ee1d083a50d3e2c92100c487092a4a9a084c59b074e0e8c3338699209634da06bc20107aa035c08488bd04761dbc46b84a78d22523c144940087030e9c1d18baa847708041ea80d7117a1d7c46f42018402035c084840f074e0e94202874f0f021ddc450823b0af6186c44c82b5094e098434e87250fce237ca3e83550caa0dec44e86790d921b5c1e388b9112a0bb482188ad09be0e0244eccdf1a7a06dc8c4816d0b8d1f9e2bd949f02d61cf232ac801211e201482188a106aa226415a823b0e9e1a9432a860f078d1c9625388a101ae3b3a253c20102121ddc46f8899047615ec450820102121ddc3a783550e4a334c48286cf116a51f42d184a68e4b226411d874f0fce22d439288952086168c948472591420d5444c82b5047615ec10081090eee1d3ca3e88b90b460f1c94896590cb221d417f8855115a160419487248fcf228444c874f116a0bac42688050fce51aa44cc20102121e0446b423b840204243c0823b11ad16fe130869d0cf108ee44e889911a6231411d88a1040204243bb874f11be22d4454835525220c8c43e82ff273e1f544568329168e22c211dc8c50b7e1abc450820102121ddc3a7840f074e0e942028e2b0b6a188465386ff047622d446888ad05fe36d211dc8a102120ca411d939f1cc116fe450820102121ddc3a780d720a2334c715890511be22d4306834f0b7d3b3e828816719a5231610081090eee2284357869d074e0e9413086790dae1b04364874f0746231443a908f11be22bc1e396691161248605e80bb11c5231608486af0d3a0e9c1d282610cf21bf445082b50e9e0e843528681179e231244cc20102121ddc44c489d840204243bb859b1133231c469433f85fe25da142c6d10d224722113cfef064a23d2100c201044e009c012801b1192035c45e83fd010602043b983d52af60a1445a80b702ce019497a428581ae22f43b983d502120ff40418081067e226444e86910509226608483fd0106020419f890505d62482142c0d7117a04241d383a5194e398433c82eb0dae22e2100c201044f0a14113438182da2342142c1b7036a4b02113c3a502123b3c348828507aa1aac1d38223194e1dd446f80d7117a19e43648355004e009400d88c9044e1cb444c903511520ac41c04f8b874e0e8c45783c7133218343078fb1138d318e73c8c6304fd3926175884d1cf2318e74088010c564212490ce790c8a3a041da8ba6920b042445c83292c0d23364f582ed132d1b061aa834f13d513de482930313ed08061008285850a2332096c12d124227da100c0d702120e9c1d283d5040255ec65386fe840313dc3608109074e0e9410082630dae3e2c33c4201994e08044508c6319a708d44564c639cc222b417688b88403035c1ea957b02122e9c10044f78d82035c08486b309ee) (q (ReplayFast.packedGroup 6 0xe161d1882f105a20f440c947b10c90cd696e8cbc865b21342f282d50ea2035c1ea83351a810b5601282d502121f9c58a80c085ab213408487e7017a50b43c28781070a50b43c087850e9e213434e80bd09ba035c19e81090fce1d441d083a5074622841968e4f0e461b0436483e307ca14cc2cd804700c213b416a87f721960a6c14f821711523984466872d112a410c3e9819f12d6257c15a845d0d491fde276859b004e1d3c05e833d04c205c45d7821b0fee22a611a91108fef1b0473088cd0e5a22a444a42d589da011c36080d7081a0e8c111808f026e528c0799677115222543fb872d13d6233416a48a98fa6067c4b5924d12bd2286130840f07fa2e9c302856902d634dc65e484d909a137408487e7004a0c94061489d91e628ac4f8895f1e7208dc718438593e20e14500489981ae0e841d183e307ca01842e3486b8d561a4486c4335866a4e3a19fd40d13a20cfc4db486589d637e2426c109100b0094401c7e7017d1d4608483a107461d447138297051241fc3f394010cee136476f4801874626523f3c0d70ee70e841d187528ea3042406b83a107461d443a9c05f07c91d4635686d1063622223a3d2c502111bde20684050e6a1432367c96312c213d449a46b3940a08dc4b646938ad22e7a347c689169619669b186f28c2b448c73c45f18ea251da2e5c2d312ed16fe14985428aa310341d28405074654ea114c22914c513de7c68a4914cd129e27b878f07a91056206840507073fbc286437b8b9a38ac2e2435fa0f2259a1a8c3990b250c6e1d383a50b7d09fe1d083a52a4108a62f7898e843f19f415a92870d4906c633e82b51ea61a920cdc699291d04260cd89ef0362283c06b840f080a1dcc1ea81090f1a287c3c78355045208dc117823512ba267c4be82a70c2a0ca40b3861b13a626ec10f86cf06f60aa44a08f87078d08a60d88a0f033627bc3b983d502121e343c78691143e0d54abd83a7004e0e9400d8025194e2e9c37f86790d921b5c37e89d31c9226ec63182ef082a02dc1134109833606c450789ef0ee60f54abd840f07fa0e9c01383a5003600940848a1d0f22329c114827f0bc61804262869312ba407433c82b113a61b241788c071006209c37985f107061a2450584c9137602f420a427f8452066c0d88a0f13de1dcc1ea81090f2228741d383a1074a09fc26286930af2257480e859b0b620ac44e98a17180e05f4a05880484ff08a4084819b0362283c4f7877307aa1e4450e83a7004e0e941d18a130bd61a1413f895d05620c6c50b8fb3133e0d4437c89d3203a1a5c0b9431b942625742d5853b02fa4be213fc109143a17ac1148ca7033606c450789ef0ee60f543c8957b01ae0a9c50b859d04fe090c4cf89650c222154432865084ff0e9c1d283a31de63c1477486b90cf2587439a8f0084530424653819b0362283c4f7877307aa1e44abd83a7074a088c11b822f12ba267c1b990ed0e6619e434a92ad14150426653819b13de06c4507877307aa1dd450d957b074e0e94a478ba70dfe1a7408489bb094e4a4443f903505d62a6c426419b8362283c13f835f03360da43bc831b05120e620cdca1f06be09fc0d88a0f0eba0f543c18a1b0b96066c14990d7092e23c20cdc27f143e06c4507875d07aa1e0c50d840f080a066c2a8899f0c42184c116822912ba25f426d8e2b02ce285c4dd817f252221d442a908f0b021964457455184fe0d7c0d88a0f0eba0f542e587830aa1172e06b83fd066e0cd40428096833709fc50f81b1141e0d7c0cd85cb0c2b0e9c1d1860d0c1e3ec450b45cb8eba0f543c1840f074e0e9420285510dfe310c66f455181ae3b44a70419b84fe287c0d88a0f0eba0f543c1840506be103c1d383a5133e18843098cdf1dea2e9c37f8f09298a15440ca8e2b0b8a15140cd81bd1b0915461d18747044b0a34112435f84fe035c122824b133e25f4aaa81c913a50c6e3bc948f07aa1a443b68a1a84ff035c50e831b04fe09142a8427f943a070418d877d0362283ca70827f143a070418d877d14360da406c835f00a247e45bc89ba8aa3267c0e080d704960e344be81c9094f431c4e9427f943a070418d877d036209fa1afc0d7049a2e5a18dc1b1081a10147f7850d141a0c6c50b8a1f141e13cc20784050c36183c75f431b943e283c7f78a0d09e61034202850d143a103c1fe827f118e16c450986010bd63af213fd4e3141d09267f794e2836306c41af8a1b049209fc15a82bb055e27bc47889bb0176014450580d9090e283213fca1b143e1d5c1ea84db01ae09fc4f7824d0f0a0b0c50e867d0d961a9443a8877211e209c404899f06ca0e4417486f30bde25f4698831b1b4109fe50d8a1f0eae0f5426d83a7074a0ddc3c5868f10ea21dc43f88550fca40d413f82e906f6274c13186d7094e26ec34e8679053a2122253c37b13a61b5c1748a1f081e009c00d8405004a0c0417f841512fa13741948de90c42267c5098e2b0c2a285a1bdc2eb05da26ec0b3897c84ff0d543ab837b046a25f40b39433137509260d8835f1436136c253874f0eee1dfc50e89ef0cfa0ad4352887f206a09fc06b82230492090c4be899f060e356a26dc3a70746166c2d1905f142d09fe0d8835f1436129c3bf89ef01ae103c1d384050746154402e827f20be401450b81830b46187c4cf822f0c223c1a13fc1b106be) (ReplayFast.packedGroup 6 0x25da1b7c36f04c6103c013801b080a009430f8193203e1d322b6c0250212122e3f380c28633016409688c08383103c1fe86070be10306863811280b304b402c81090182009418c880307fa103c09680c103821a7c30080590632009c0ba833381ae092c19993a4838304b40608059091607042b687890d5a10341fe83a1074a0e8c23684e70172329c86c873508f63b7a2b6c48b03820164060812d081e10341fe83a1074a1aac34a877d0b7e11b42738133024e329c87490d889170164060812d004e122c5318695058e042450886c50632125e2de8172891704b402c8a47074a0e8c2458a392732125a245c059025a122c5234497892e24022a8c3a50746142c23d4319881a0ff4156c0bd09ce420202cc0c1025a0e941d18b5502121f9c156908100b2298c480848f1472243c23d852f0dd101660608b5502120ab484084c1025a1a8c2df83a10746035c1f183e500c2166c1d281c10efe14bc23d805914ce25ac51b83191126225441388590aa2195c3428a510b66296c307817d0b0115460e0877f14ce1b2c3a782610aa21bc40b68228863307043a7856d01ad01660608109074a0e8c1569081038214bc23d83a101ae0f9403087e700b20686a99896080b319f40608b5502120e941d182ad21020704297847b0efe1d3c26086a304c204b41d080d707c60f9402380610b361f9c15c81d310ea21f443b908f0faa209c2a885b30342123c490890311fa01643928d2311da239411183192219068651a817d03410ab609680c116aa04241d083a301ae0f9403087e70b320704788874f0efe0ab44e688eb12aa27243658b77091e21d44df908f2c5e3e2c1b0893a855b04b40608b5502120e841d180d707c60f9402380610b3207043bf859b055a0c343288223048a092c4b8898f12a205ec64242ad83821d3c78887e70d2e299c47f86cb055a1e6c44686f30dea17ac260827f14a11a5e0e0874f07420e8c1f1859b0295194609680c116aa04241d083a307c616640e0874f1e22166c187830d0ca20abc9c8465181ae24acaf1898e8b330e841d180d707c60f94030859b0fce2d541d28a631202272c5dd848f0d0628e448790cb08f61ba4535828f053613b43a7872f135e09140a582e9072115b64048725135a252c1228149012e34c441145518b7e0af4374874f01ae103c20692dd21b21b2437186f1063211a412583908a8728e4531848f12010e167108a2686a317ac47d40c186a2030409684cb0a860e140e044cb8fce04221a8c0c1025a035c012877d03820d44122824b135e264c265920b018a0c740e489e686a31df4163836906a1150e3b08a6289970da4163877d07290e163bf88f68707060c30f4225844a28b449784c7148d08962659307123904ae06b840f07fa092c30340c187420e8c08483e30d2e035c09686e90f0e04243f380c10f86025c095822500fa1c8a112c7e70dd21e1c426412b82121f0c3f3812b06ca04d601280c30e12438a095c12d0dd21a5c3c3810901ae1f0c04c8061012e03042cd874f025601f44838931125e24341c28650825704b434b810901ae1d443e1809900c2025c3f3812b0a661c242a88027070504ae1fe80850dd2103c20286211a321f9c3c383a7074a0e8c29781350256443423d8291044a3a042cc889910ca15b42a14865804a006c072900f247e501447589bd091226fa3e1c7510b361a5c06b812d0dd21e1c08487e707420e8c122824b109a1f0c29783e5011e01347058dff2c3a386a426c2290ec217bc3fbc981092a23a23b0c76114591f0e08483a10746035c20784050c423b249d6859b074601347098e0b1bfe1dce9ef94168ca321a43098650818304243f38025022e03022a8c29b06ce15423a8c0d7025a04243f3840f07fa009430086070aca092c2df8d3101851cf640081088d2f042406b87730d2d1c8e49588e3092a247234bc8f7025a009434b80c28d8316f430046978d56103c20682610d2e436437183190d811c2601287c28d830b1c06b8027004a536c061869705c613dc2a18391049a092c0b845e5874e0e8c39e905f0ab112461d283a3092249ec47b8a45090a4e6451b43d5874e0e849304335846e0dfa196c9f7046e258a16ac5bd0211089e030824d038d04b63a882d5066a089c09683d4844f0b543a8810901ae200402f832d0e1a089a196c1090ea20b5419a84a701ae2004030869109ee537c43586fd065913de1d383a10b7a15e219dc2630dae21aa19ac33501ae0424030824d01310cd619a833701ae0b543a88109004e0cec1cb8783012e026403e85e507070e4415e816e86770b543a8833b07aa50c427b433b81ae329c08483a107464eb4202875105aa10341c1878301ae555419a82d502121034012809300be0cec08a8fbb1dbd0cee06b805f0f060cdc09b86fd0e120cec86c45e581ae017c253840d074a10141d1829b06ce144c2418ede870b241c116890c866b042401283350fce0e1435580bf06361bf4905438585aa04243f3875120790cee3588ede866b042406b83a107461d4c16a8751044d0cb602f822685ab042401287e7162a030406b8109109a179416a807d09ba0cec08b832d0f0a059c58a869d04c21b94206816d0ab20cd45d38e4f294614cc2ac80d7012e4b142e3857b0e9e1f9c28c83a1074614141f2804d008e0e149a28e051c16229422c854d1139))) (q (ReplayFast.packedGroup 6 0x1014236919f27de0c6474040d181a20b543a3812d00b2164c11786b907fa103c0d0860107420e9420283a30a321dec09d845508da14bc08485b70c3610cc755843f105e20b44078fc926860eb209dc4cb025a01642c9822f0ef604ec3a3840f0342101409f88f11202240c47d88f30b6e1b2c34384570c3616fc47e413f825a01642c9822f0ef6146409d80d105aa1d1c2cd83fd081e0684300874f080a0e8c09f8a2d0b3227c451786cb06aa04242db861b1452183c32992c31ef104fe244813e827703441d18935027659dc4b081a512be04243f3848911cd069609680590b2608bc09d877b12de25b40d089670d0a256416a84cb034a239c48382b306120df209dc12d12da06844b3868501a224d402c895905aa1d1c2c9822f0d720ff420786010e9e10341d383a1074a04243c685b7203a15444b4895712c21aa429d825d0d9a0bc474089c311161974220895f2c1a11b2068c2d50e8e04b402c8593045e1ae41fe840f03421804716840d074e0e841d28021080a0e8c09c813b05061e3480e836108f60ac4068896d12ae1b3c4af82f11a6a11b49f78e80856313ec141805913ee132c24688ee81a313ec1b0828302760b543a3812d00b2164c11786b907fa103c0d08601081a0e841d280d104621664196907d08da13d427381311c35034615884fb01a20d841d3812d00b2164c3a3822f0d720e94141878d203a04242db82d51c5a1d3c65390d90d92150c12e862905e20d4c6038685286d0d4e1a981a1025a01642c9874f06fe2932314c353025a01642c9874f06fe29722a1c35301a20ff420781a1025a180402c85930e9e27644ef84f51a660dfa27dc747025a01642c9822f074a0e8c1b0847b074e1ae4141878d203a06844f98a3912c228cc4eb823706a6117615886f886c30164096859305061e3409c8747045e1ae4716840d074a10141d1850f066b1cd4865829721b10a0e09d82d50e8e04b402c8593045e1ae42cd83fd081e06843008e2d0e9e0e841d283a30ef604242db88011a32011c86c83350d920d84141847b09da14bc396846d112a257c2cc89f114521f4c1588d22850704b402c8593045e1dec3a3845d021216dc4008047066a0d842cd874f13e625841418a3488bb04b402c8593045e1dec2068405027211bc28b851905aa1d1c1fe840f034218041d18109100216dc023861b066a13ec7b68f9d1f0a184c98695b2866b1d1c2cd812d00b2164c3a78a0912de297c1a98283846e05f499a413b8a8604ec09fc12d00b2164c117877b0a320b541fe840f034218041d283a308b204fc23d852f1eca3dfc8d395b2827f117422b845905aa08bc3a3859b034204b402c85930e9e28e45198a3b0d4e1b2c08486f10b6e222c51a860f050504ee2a1845502720b543a3812d00b2164c11786b907fa103c0d086011c5a1d3c20683a7074a00941d181090f1a13842db901d022a11646938d251cba436439a847b1f1e27cc4b08a35027604fc19a454388b2110422a813905aa1d1c09680590b2608bc35c83fd081e06843008e2d080a150c3bd81090b6e1f9c30d8d1921b21b24244845d11ce23f448188fb0b7f183c6638c468a8711bc16a812d07fa103c0d08601081a10141d184e10a1e3d942388f8e85ab132c2df81a1025a11a43a380590b2608bc35c859b1c5a035c207840d07420e9420283a305aa11ec8658297053e038486c873521921b8c2368109100216dc023861b0432150c01c808f1b8e18a422c8e208c53068409680590b261d3c4fd8b21134d150e06b81a1025a11a41d283a30e8e01642c9822f05aa432c35c8e2d052e436423d8735080a042440083a101c24324236809700fa534a10cc23f04310b5616a8543034201642f589fa8a870b542df812d00b2164c3a3822f0d7206841d383a50a860d541a785eb14b240744ee45bf834204b41af454383420b541a882370e8e04b402c8593045e1ae42cd8e2d03421d3c20783a1074a10141d18ca721b21b242f58a33091a12240848a3f144e0eac2db877b08da2044526861b14b214bc4188653086610fa16ac12d00b2164c3a3822f0d72166c3a78a0512da1acc16a89e9074e0e941aa834f0c5229aa16ac12d12da08bc3a3817d14ba16dc084422f834204b402c859302121e443c587e7121e288c16a85eb0e8e06842e3857b0a8608bc2df8109025a01642c987910f16243c3f39251236a13aa2dfc7470a8608bc0d085c70af6042409680590b261e443c5890f0fce14641fe840f0c02035c1d0802707460004017869707ca15b4705808f178605c47798be31d0115b621295b3259609b2117c109025a01642c987910f16243c3f3851907fa103c0d0860101ae0e8c7ad8d9908564d14417882d101e3f2434b9251075a42ac0008dff0116023c1178ee88a870e8c08483a11c8d0b5609680590b261e2c0848791121e1f9c2a141a1874e15b434f83a505aa40741d087470b3604b402c8593074604243f383e50b8216f42d980470f22243c2df86970ca206844b5469780b24f12328c237189516fe096854285ab1d1c09680590b260b543c54599846e27c22b6c56d02da15b413b83a7025a01642c98747021216f43c583a50ada1a8480e8599081e0ff43038e2d1dba1cd41d1873308661e4448787e70a32151473c8e81087e08a4417880f249a0eaa2ccc059025a50744e889e7060e) (q (ReplayFast.packedGroup 6 0x15ec02c811101ae103c1d08027003610140d081a30f121e44356838d048a092c30f8193131e264c4a889712006074c15c817d0c22431c064887519f625dc1ab879c834703441d083a31c8e03443f3819d0446527c114857b00b204443a780d7038205b411f824b0f1638b4167890f06de068c4b5896d17ba25640d88952834715ec02c81110e9e0acc53189cb0d06068a159c65118f50706100898f132631844a8419da93e08a4100857b01a2016408883a10566263c4c981c112a256a40e9817d057221f43ea819d0c5a09745d7968a8567034402c8111081e0e84202816d03425a2c6218baf0566187a114c57b04510b5634e948f094d0aee06891f301ad0ace068805901ae0e848f98f3528ee191411f8ed88277016408883a1074a1a6c09d846c856319dc248425d80b2103c1d0840513c908a644c80d0840315ec0eb820117b21cdc1148e29049301641d08f4b0b8e075c0138175036e0e8402c8edb03b209dc740422984021cdc0eb8bd90af6016408883a707420e9410f85c7045233dc67c86ff1d0206dc1f9422983ba075c01394a702ea06dc11781e11cc1087e0eb80d100b204441d383a1004e0e941d18cf319e23d2c37f8f0f03ce3b64a1483e68403075c20783fd0402181c100821f032a075c02c811107420e9437d949f2b5215a467993c88403087c0ca81d7004e08a49e88200845f075c02c811107fa0e9c1d083a50dfe0cf467c808503c631b2114c22f03ae087c0ca95a90af60164088840f074e0e841d284050452066c30d8a670c1e33fc37f8f1284530654013822927a23a02117c1d7043e0654ad485f101a2016408880d707420ba41008233045e2eb41148cf91db62ebc1228f510c2226b2117c1d705d2080410f81952b5215ec02c840f074210140cd861b14ce183c0f08f508403075c10f819528ee56a4100817d00b204443a782b9045e1f3c3eb885510fe1a9432b86810cfa1604124819b04ba183c517425d81762c5481e424983ae01641d08a2d21024bbc429422f8466067210fc1d701a201641d08249043e33c42e095a8843f034406b821f0b8247ca10fc22f049225ac158896d0bde09747408059074233e40eb85f101a204443a780d707fa51dc5d78edd1ea21b24308821f12a62564122832f010a08f212ec05907420ac44b685ef19f2075c2f880d102220e9c1d2830d05f625544ab86a1203a2ebc12e896e8563075c2bd80d100b2044420783a707420e9420283d50b8256a40cd861b12de183c67f8f510dfe0a9e0f08f12845f09240eb80d100b2044420783fd0742181c11785c119e233cc5d3422f881e0ff40eb86072b5215ec02c8111081e0e84202819b174e186c117896e85070164088870f074233846718ba68493075c10082278b360164088840f07fa0e9c1d083a5080a527c30386990e1e05ac1138c4320ea2e9c3bc901d067e3382113c05902221c3c403859b01a2035c71b831f174e098c1448227067d08062cd81d701a2035c1d085f100c20fb20d2c851135226ca068c0d1141608040688a0b255a0164088874f081e10143c3877b0f0227bc50f8a1d06aa0924808895d046e0a0c50b861b0c1e169498f8897034a0ce2141c5b1118d092602c81110f0228743bd8a1f0d961e1c4f78355081e0ff41d084050c02284c2f582491e960a0c153895d046e26444cf86210c263d42141ca1f00b2103c1d08405142e186c12ec60f1ea109262cd859d118e285a100c201143504ee37e90d8825b016408883a5080a0e8c23d90cb01c21cd4864410986a22402068c0d10d3e1a5408440d181a209240d080590222103c1d083a50746436412e873508f6283409d91db025a3cac2388f46827703441d383a504ba40744e98059022209240d090d90dfa28743a7840d07fa04ec3be84c50ef627bc4ae919f046e26ec34495ee84bb09240d090d904ba231c2cd82830b6204ea141c0d100b2044437e8a1d0d920924260874f142604b434286f111161ffc2a9425d81a2287c12480590222103c1d08405142e186c307825d23b604b47a8425d8c1e016408880d10492068486c86fd143a0e8409d84c512ba16947a681a50ad23d420d2c05901ae0e842f7968b12fa092c0f6816d13de3c4c18189ba8277092406881a121b204ec0d2424980b2103c1d084050d5e1ab46218a17143e08be3078cfe834b286c260805902221d3c36486fd143a19f4378888b2086074c4ae84db0d4a4a4415d89bb017623c209dc0d1034204ec26c8e270492283a09dca1b07420e9c2f190090b361a7c068805902221d3c50e813b0bde08ec4be891902da26ec187814a834301641d08cea82770164088840d07fa0e9c1d28a1d0f12467c80e8da08213034402c83a1021204ec2f28cf3025904ee08480d10b8a1abc096c05902220e8450985eb143a1a6c37e8ceb21b1042606880590222103c8ed83a1074a0e8c7958a1b142616a47a5837b07ea11eca8f8f4681a30164088874f081e0ff41d083a5064a09fc23690810c021a5450e8a1b142626ec2d4814b061e0c0c186891913de0ccc4be405980b2035c39e8061021101662658059025a164c068878d05aa1d1c11786b907fa103c0d086011c5a0e941d18d1921b21cd423d813b11e904fe28e92c282770e9c09680590b261d1c11786b9074a03443c6901d05aa0ff420781a10c0238b420683a10042) (ReplayFast.packedGroup 6 0xff41d081550b7a1ae4300812d026a009c09d8f4701920094010848d090a042405d8e2100f504ee02c83a1074604ec2388e8682770164088801b02aa1ae435580d10b7a04b409d90d90d9216dc2cd80250e9e28e45188a33146a146c2f5853b0de2153c3ff888a827704aca6f4135825a006c355805902221bdc0d090d8825b006c355805902220e941d1847b066a3fba095c01b01a2035c1d083a300c2170c1f44027803603440138496819328e42f58a3280f728fc2428a26804b006c068805902221e0c34880250c16537c00d80d100b204443c087751fde1aac06b83a1074604ec3a988f4804b006c348833b0d56034402c811109ee1bec14185fb06360cfa010ca470bd628fa00dc0d1081e0ff41d083a30192008400d86010b660f8a00dc02100360164088879100f603443f388fd14b6006c010805902221e2c487848f1469008600d80c900f60a0c01089fd004a098413189c705d6277a012c07b0042009452080c900b20444383840d074210145d3948f0d6242e452f8a3509e633ba012c07b0042296c064805902220e8458a8ceb14522e9c358848714690086064805902220e843578ceb174d006e06480590222006c3c2870d004a1abc010402580b2044400d877901921c343c280d7004a09140d2822904ba2e9a012c0590222006c064870f0e1a1e14148802184522e9a00dc0c9081e0ff430386010346006c0b48c7c803704b41fe840f01920164088860105c6066c1b486ad025603441d38021003600941d183810b2232cc399829521b2064c09a819c834704b41fe840f01920164088860105c6066c1b4877f0d5a04ac068840d074e0e841d18cf103460e042c8873321b2064c2708f3d044a04d610e90d70269068e064812d05c60da4095807b074e0e9452e89c703460ba417b90d713be40740c98134834701ec52d805902221d3c06482e3138e4a4443b87e5055e297433e826a833703242f1807b01a20164088874f074e0e942cd85650b66407452d8a5d138e277c36682f72cf904b606887e701920b8c06480590222103c1fe8025111218043c4823b017d032603d80d1025a03242cd819b0b820e044c58a4d0bda09220cdc0c9025a01ec068805901ae0e8401381b10b6656a44b4898b046607042f78a5d033605bc11781d303460d947688245026a335409d41a3825a06c4ad4807b019203442d9898b038217bc52e802702de296c0d187e7162a23f424a8a2883a7103c202861b00b20e840d282a68383034402c811107420e8c67c8f2b175e3d449eb84ea836304b40138170819304b402c8111074e0e841d182bb0be2156406481b119e651dc2348591118e1ccc18d41b180f604b44c585e50192087c714412d81a20e841d183e50362075c02c80d7074204b403e8dc1022e034406b805f00f21e9c3d48819105e070403d842507824a5421f412d81a2035c02f8d01025a06c602c83a11d11068e130805902220b543c8412d825a05b406880d707420e8c44c83e50d5e06c4047807b034614640e984252361074e02c83a10746191476941b18362070602c83a107463a1a0d8c1d700f610940d8826d103a20c421f8519034506c6000842500b20e841d181a30a3242948dc41a384c210341fe849102760ab2096c3a100b23a42064c059074217947a5407b80b20e842bd80c900f604b40d88f4b044e08040d18993131e19f409681b100b20e84064807b0af6034479b889900b20e847a58cf904c20344088874f0b822ebc4a88f5102fa2ddc31c968e825b04b40d1c07b04c215ec02c8111074207040d18ba719e615a40e98bd8838301ec130869d291e0324100857b00b2103c1d084050362186c7a58f510382089e0b681d382ce171a0e0c60f132d01ee064820100b2044406b83a707420e940ce81c103a633dc67c807b0dfe01f40918e811c9640542e541d38382089c2bd80590222035c20783a1080a1c34383870f04522e9ca478c4319fe55ec0e981a484530e84158422781a2009458a848a83a7091414841c181ae06740e0807d00f604b60d180590742564c747407b833a045c06482010af6034402c80d70742009467b8cf9036237c47a581d30b8e01ec6c7805f01861a7c11d827f21b204b476f407b8af603241d0805903623d2c100819d022e074c2e38cf519f233dc35480d1022201ec5d782111ea1074e1d083a300b23cac06880d7032a01846c780350056412403d41c184020164088874f131e25cc0d8929110ee1f949e341b184021cdca4f8169207d068e39b822702d2527a0cec80501a1064e20783fd0d361a7c300415587420e8c1f180d0819308a406880d707420e8c06485c123cd0326114857b00b2103c1d08405033a032432a861b2d150326114819d0402034406b80c9048a08fc4c795a90336129c58a87e70fed03261118229033a1a64a4f857b00b204443a780d7081e0e84202861f019205b412581ed03de068c0c9895512b2254c948814b0c2205fc43a82eb060237cc42a8fd302aa16020d1c40f0af6101430f8059074228044e489ad0c2209747898cfd21b20bac36b89e2832705f402c81110e9e55dc3e787d710aa21fcb048b771332195c30885808193009c00d857b032608a40ce820100b204443a7898f12a256a44b88251057205f40cd8611168e0e1c1c7899704ba1f3c15280c90cb506760ce82010d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19142128dcd09e23ad401580cc84d7006c0d881cb04d610740378425073e0ed41718c8d1cd239bc5e18e610dde18ac73885d30c7a39b42b78e3b28ce59e4410845508c639ac96f90e7087a49da171c1b103960b8a17dd27300250b8e01a84250c8a3ad465c934a84d709ac21282e325e6398a171c26b05c600b417ac6451d210b8e2128645267a3a4215cc64529b109ae75a86451cd1072e0d8826b0572072c6de82bb8056109471d934b1a2e4294418916303ae1e8c08b811f1ede39820e5c1b104d6072c15c82bb0382175c20d83b50ace1804171802b21e231ac34d914f08c619e45cf864d1ba10b8e4d181d7084a033400d85d70836159c30086e5134610941da8c6b20d607ec22a869b1b7e149c9a5882f105a20f440c84d5222e118c8898fe31b910b7eab88dce85ab18e415342bb85aa00ac15d42d5884a0aec0ed80cc8573371c734802b03b6561a0e5c1b10bc609ac0e582b90362178c13581cb036210949a582b3006a109441788310f521e8c025823321864cf46e041cb806a3a2c6e38e692836076c90792030f4e47fc0e5907c857718e46e742b99b7a513c73142b3805600b46e042b18c723a4a148c739211109ae148826b008e58ea148c26b03624884148802d1cc60ab63258e8e8523488414882ad2a22398a156c64b2a223a3a148ce690c963aca135c26b0846011c14895d2854f39c414bc64b1d890a462b39467076a07f48d586030bb6176434d82910c7232348ba4291876a33348ba4283901e4bfc90b427f8c623a3a135c24b04d6000c0168e931cc648ecaf481231cea4494009426b84c606c4a88824a84c73a4c12ec6391cc5092e75b82478c7239a2117c11f226908a60918012844b192c74e41b183623a1c01682251b8608a401c8e9f045e3a7412385d70496077c73b946123a1092e83e955d08b2191c74d8e99049301dc7514247845e3a743188ea084772f540c393d0845f08a40d88e87044a333c6e14229844a370c0d88e871cca076ca73422583623a1c11281ef005a51349778e98844b087c10cc2251d3a488410c8ea0844f191c75142258c963992110c033085620b44188fc90f46022c0448c41048e45aa10fce9f0c8a399210cc6391cc906c60d88e65043a08646e181b11cca076c86187a9105e1eb43ee804720d6475c22a86391d42175c1f592691d321f84293934b0dca542210cc1b11cca086410ec6451d3d08660d88e65008e58ec100c6391d410706023959e8363011c0d892e51d3a10741dc85750c7a3a7a0d8c0471b86024c0e08ea10362074e0f8841b0aea0ee40db90b4838300cc215802b0446328464e92471d3e078c2e98a61216647fc106820b01d203ac31e8fd68363246c74f41a58c563a7a0d1c0ed00a106860498a7a833b05c40bb81590d4619e20cdc01b111d061e0c385b52051064e386841f0626075cab18c51082208820c8c5d9243259b20c5c44d089e48e49b5417d8d3e441a0aac13125de01bc2598134827711541dd413580360284939810f2512053406a80df05be02fa096cf550a363d5a095c7550eb62c5a088c6310099042617b82f51525035e169801281a33a14a3c8e608193006c0c58191005101ee2d8902880b34d6c8148bc6804f0e7c24f9142804b1694275402186061a3a00dc02501ae008433d80d10036009c2f184f700b204443a7840f081a0ff41d083a5080a0324508835f08da042452a8a6b00f61524160919f187a1e1c30d8a5d2d1228140be835513d10426010867b01a2006c01385e309ee032423480d70d560164207840d0742101434286890dda29644e282610582436461e86e30c362934190860f1e25035e010867b01a2006c01385e309ee0164088840d07fa0e841d2877b0eea0324236919f00f61a1434489c4819300840648a550d1628b2064c0210d0e032203dc02114aa1a344e5402780b2044400d807b0ef6009c01280210cf61aac068840f07fa0e9c1d080d719da3d1c86c86010c0e1ccc2de8fdd1e923d143198ed681af008433d813480f7009c01280210cf6006c35580d100b204441fe83a1074a0e8c03d8ceb07c643642de8b9f1e8e14bc2368f3f08b628b4064c685144d01ee0138025004219ec00d80d100b2044420783fd07421e3420a82c71e8e1b043624027804219ec00d86ab0742016467590d909da034408883fd0746009c23883e31e5616f45cf40278042006c06883a1074a0e8c012847b07c628e42de86851465008600d80d100b2044420783fd07420e9420283a3004a00843bd83e30b7a16dc300861b00f613b423d80271e563d442388a350c1e28ea013c07b00b2044400d8021081e1dec20280d107420e8c1f185b70c36009c23895191e5901ee02c811100360084207877b080a03441d083a307c616dc30d86b9074a032403d846d0a5e3d243158f3280f701ec00d80d107420e8c1f185bd004a1f9c064810909120e12064c0590222006c010840f0ef6101406883a107460f8c2db861b07fa00942de86010a323cac7a88f37085e2144986843e80f7016400d840f01a20e841d183e307fa00942de86011d22009e02c811100360084207877b080a03441d083a301ae0f8c2db861b0d7216f401286ab081a0e94234802721960a5c14f90d90dc608640d28e92804f006c06883a107460f8c2de80250191008609580250036034402c8111081e) (q (ReplayFast.packedGroup 6 0x7ccb02432dac3a3ac218cc6af2b190ace1f288be84d353046e341cb83e6469421081311ff6458449f8467047e15ac2ad85b30c3a072c89584e90da21ddc38e41cb89c64bdc8a08b23225506c69478ec8810b072c0d88085056618f48f78dca839702141598269039606c40238319227a3734761920f03ae4b2408b842503be3a04196843f0c8e1464765952b0e220e34a0a834a865b077c74081d7022e57344184319810a0acc13481cb03621094023832d0632491c6e68eb500560cbc9a54319808e09a41598319065b567c76143198c62567c76441c19d6618c475b408584d20acc0e581b1006a0e7c02383b5083a07bc04281c1063218f465e85d3065a3acc411801326220ccc75d432d883a10941cf81171786048caea431984d2072c0e0924706320cb475a433387d64b4a197c82d106220643d18b68865b09a40e581c1248e0acc76186471d9607bc20e8085022e06c401a8425008e0ed41dc8bc3024615dc2b180132ce20cb43da881b105e3f448f1943b267e10fc1018ebd0af611bc28c861d0792459a196c4a5073e1f043f980fd0b9e04f44928ebc864b496c28b41c185660cb415981c104d10ace13481cb0362011c159832f248e024c19983250c82473c0f58f4f2b4e38ca192d247066658746e486411ba21ce4192882d24d2505c6e34333808e024c0db859b044610946e68cc3197e00ac8b6822103ae077c9e1825919263a02197c1cb04d20acc0d8804701260cbc0e9862b008e024c2cd82231b9a330c65f916d03be18d474095a71d950cbe2cd82231b9e331c665832f22da078c764432f999a15bc0db83b503e246ac83585db08c60672192c0351f9220649b6882928750ace13492e503950a0e3dd8a0284d3072c0d88425008e0a0c13483e705663a3c6e092c9241e045c0eb86311d26078c0ef8e911cea175ca308e8b02363dbc009879f0f4652bca40881910624ffca1d843f0c8e168c2648e950e1e30ea159c2690506072c159858b063f373418dc63d1b950ace1348283039606c41598631009a372a159c1f10566011c18d841f063e47a42a283af01262e2218fc4251d8a373c3238fdf1d9a10fc28c8192863700d418d831f064a01342d2859d2042451c4424325806a50ec2b6881b103e1ea440787a522c622141d6917f098e3aca18fc5d7084a371c6e586471fbe374421f892529810c6e0f884251d8a3adc6e792c90c8e3f7c08d9353022e526476680131d7e0e34387827701424f645b643158e72425a134c283056606c418a8dc104d23a4468b913a84d30a0c18a81cb0362594418d82690e1a18d474a431b9b82325c64d859b008e3a2c18d8e930c6a024c74a82112b4e458c08f8e748637006c0f88569238e06dcb2895690bae46f4201809304a644546478b5b0eea550a18ac28303960c5418d858b2b950c6e14183150636072c0db82b30362109418f80391b9e19046e88325087e0cbc212880b15c204e41d6849321790cbe2908dc8863f166c0268dcc8637072c15981b1084a0c6c01c831e862b166c14182b3039606c4b28832f0e1a09a431a804d1ba109a62b481cb083e47a4b2895e1198209a437282b31b9e3a0c18a8d3900250cbe2cd8425009a0c7e99e8dc685070a0c18cd5fb03950a0e14181b1084a0e7c18c8e8b1d220c7c417882d253a3f2424e84a5254a5914009431f9d1610949a543198362072c1418319063e0cb6a86832e863f00b41118425073e0c7c31e86411d6632ec65b8ec7044210fc9a98519065a3aec40d89252cb64cfa197cec9064318f47624319805a06c41418425063218acae443198362072c141802d084a0c6418f8641267a0c82196c80f25fe4a72192c02d008e20bc416880f10320ebcadc943a8643166c0168223006a10946568cb11d72088421f851917ee10f44928ae108220eb45e684930f3e4dc218fc02d06371094ae44319805a1094171d33d1d6d0a0e0e581f725de108c0e581f7036210941cf8047247609ac08b83e7050618c432382e31d163a4c74a85d7124a3a34184c49f26a6147488542e3836200b41718545075e203440b88190f4a2daa171c1b1084a3f7c21f8519006a00b48e091bd25fa180c8e38eb7165a4d4c4c692a51d7e4034968428384463acc7478cbb196e00b41718ec5005a1094141928e85c746f42a283af15c2413c75d428384421ed4141843e84d7108c0fb946f036e488462741cb86120b8c6de826b1cde072c0d883191cc61064315863d0c8239c47368e730ade43c4a1c83f51cd50c660158e6f1916321c31e80cf159a45b2184c26b0362191427882e3239e3732180c4ad25e10b8e0e580472cbd0b560ee84f084d7072c0d8826b05aa477c73142d5ac7236f4171920f0c62191c0eb82d485c758e46de802b084a39b42b482e31ce218d473995850326075c71242e39cda15a46458c87083e46f40eb916c85ab39c487d8e72857707f42b492212b0a31fc738426b8362072c13582bb083e011c1da86390c9a15d483591d7077a117c1f582d50bae453c8ed860119a247da16acccd0ff23b3215dc64b05760b546e58e8f0bae076c901864d0a8a476c76342bb8566107c21285690c9a0a9c2eb91bd23b6075ca2e8dd0854f193431c82b11b9e3b340c981db1c4909ae0e5864b0c7219349d0870d03fa43ec8db82a6839706c40e5826b05c636f415d8e6885c7) (ReplayFast.packedGroup 6 0x20bc416813900261fec05083fb080e043c19cc117170d0aee0028dbd0c720aea196c7db171a2ce4a9280128613192c6e542f588b20eaa16ac6350a32064c73942bb9b9e0ce42eb8425074e10f46e887fb09fd0a9e74683a71d2909ae2eb83a7087a37443fd852b105a56ca125c43d1d19087e21282a68433513c6de41cd930e44a203ec205001900160028ffb00f9013e3778527009d03fe31e8eb280fb001407f944700f90306322951681070ae4737407d800a03fca6a800500fa03fc041842b03de3a649418e9f1cee3a1c1ce94c70181020e00280ff29aa020a0d2c2d124e5020e03e80ff0432001403e80ff034a07340418013094a0e7c215929d0f6a3f4410181b503de094a041c21925063a041cf842b00262a7c252813f070a3af476589250b9e1004b38882b0106075c3e341cda5063ad442783fb080219043fd91151d7220b439c8bf72b650696002807d01fe07347508005250606920e6d4d525060734748862b1d2507360e6821983de48b20e6d283039a0e7c2158013043218aca638e828433004c2528a9f0403116441941cd9d6e18ac75a40ff81fe087c10c81cd040210ca10cc0ff043e073407f82011cd239847378219002610bc2074219873e10aca63420181fe0dfa0e6c3a301ff08640029435039a080407f840d06f6004a07fc201039a0014a1a832d01fe004a100c1cd074a39a20e6c0050bc60cec1f9824a818348b4009407d800a02146b58d6f00fa35dc1008d6529aa359c06081cd1ae908063228d7500fa35dc32592211ae501f631c8d652506573a002c0052bf601f20e5c93f03960faa03ec085000a023c6b5807d03e60804b028d68840308046bb95e91aea09ac141c63d1ae509ae0db8101025e0896abc91372b7d0806af495ce80fb001404780851ade35ac6b3807d1aea18ac6bb85d3073e10ac3208d79282e20bc416929d26a23f2440c849d1ae24a949c2843d0e7254e2060cd67073e10ac3158d77298e004c09180a126120fec1ff84010182445203ec005011e02146b78d6b073e10ac62a806f076a07dc211807d0a2a045c1008d77237a30ac1848d70840318c46b9856723464a3c2938455050501f6002808f010a35bc6b581cd00fa35da0e6cb93170a004c08b84a5027e0e146b883a71af10406570904f1ae101f6002808f010a18c41358d72800b001416a81011cde0014732842505aa10843158e710c8239cc977807d039a56cc28c961d1cd612b41fa84e2839b0e7c417882d253a3f2440c92a5270a04e427c880b1cd504062f180732cfe01f40808e71244243ec86e8e6c820318c415d8e6c800b0b549fb8099000a040410e92110449040616a8099000a0404862809907aa484400d806f195e192c75d8153aade221a080c2d50132001415c9211167e32f47f48ccc800b0b5400281531cee087400d81d9040a01bc6578e9b080a003616984a9027a48d43da87c10fb6003408041538402001616a83c108820bd416a83c108820fe400284b30c8a193476588870f6e3f2440e882d22ba4e14ad992e31d79001646d860d0c8a192c1fe9671040a221c3da87b70fb620740e684eb000a054c1d694f7075d110630681fd21f619349de440582aa004a1e0d63905710b5616a83c11cca1014219d5e91cde10cc00986411ce6497c1fd84010ff6249441685a12b6510ceaf48e6f1cd210941cf84a5253a20bc207ce3b2b651016af483a087830b54af4840486ff0fcc1e042d586fe0b542068e6f1cca1094a75840f085f20b47e48819254a3f442758139040615eca5490c70c391056925961d1cd5103600d84231cca00dc20685d72496168496195b30ada04e4416857b1f923f44a5492e70406431c985440d9cca1094206840f9c7610fa206ce7127be39921bfc37f080b0f0432283f31d3d0ff6570904f1d790fe63228e8086ff0b541bf832d8036108c925832d1cee3a6c74c842b26a620bc41687db1f92048c050820503b222049b4800b027234bc0e6432d8036108c925832d0bae10ac1fc935314ca10fa1fcc82d1f921fec95284072c890dfe1bf820107e7221c1f4cfc9105a505a1eac64b1c790f267d3882c87033b1cb0e83a71d750b561c0801305aa39947348e61073e1094252811d027e39ac1c28e73074e0fe473743a78bae24921c2c6eb0a56013e027934486f7175c09f8e6b244239b432389251ce50b561d383c105aa3a7c009842b06f639da16ac013094a109401b82d522ae08144439671070a3a021e0c6451d690e9e1c083a7244208921d3c013074a03fe10288870f6a1f043ed864b244239fc0ec82d301fd04fe09e813e874b192c9108eb287030e041d1c2b9074339c43158e6e8703004c04c83a10702484414b42078baa081c0ec9125094a0044aa242978c720a5a1d0d4951cca39c4734839f0baa4a3c25292b6870352541c08ea11d0e39dc74c8b8d0baa0e74252918a87030dfc1c081d905a6081444383858f6a1f043ed80ff81fe003600681cc870318e474140fd8f7203f21bfc6391d6d0df63228e6286f707741b042e58dc20b921b7c49f0a3a13421b0c011298d0d7e22c852710250d4e1a986391cde48441abc6311cd90d4e7388ec924220a5a1a8d50b1ac90cfe22893c8867b48ac64c433ba00239ba19cd61d1b910cd63888c2483973fec8b092ef127e16cc11f958d03950cceb0e8e8c865f))) (q (ReplayFast.packedGroup 6 0x11ac2c1886e843b0014003891b1b85074e0038e99010a35ac74e80051b864844a278e868363001c732864b000e10ac0028dc31cca074c0038e9d036210ac0028dc31cca076c0428d6b24223a1caae90a71d3614b412441b1800e399432580071cca02146b58e9d03623a1c908821c83a7155c74f41b1800e3a640038005289e370a0cec1b5033904feb13885c81ef07b4ad64007836204fc07b800503a606d416f80070c7a03dc09f80050362074c16f81b5000e0e6c923832508321094b0e8ebd087a12b42329345278614647658bcd184a0fd449287a70e224bdc740811708e3077c03c4465a48e0c94b0e8ebd095a10f44168bcd0a5e10463238eca864b18f475a961d282e3af4416843d1f9220649529385027211bc3858411064a24da1cdc007076a18c4666839b033a55621cdc6311d6e505c416881909d615ec1cd84711d910e6e931906b0aea505413b80bd29320e6a003c4252c3a3aec23292471d8611c475980070f6a20bc95293c30272202c7634465997a0ed476287730382067448d8ec2833b10640f8906b0aea117c23286090e020672242c1ed03a10b7e6e582df248e18f46e6438183ea1c0c98a41d3836202146b981d30c7a35d42eb961d1ae2191c4928d78836304fc0d880f707020f840e195af0ade4d5c1dd85cd07f6100434a914f084a0ed423186792c3a1fec88a882d0e661cfc9e18ec08703021407b813f0362491c6ba83810ade11c48b08d6e870306c407b8005010a35141f0856f12724d5c6e383fb08024d54a0b435187c2070c2b783bb017605ca0d8c0f703a60f841a881b112720e04238c4250a4e122c21f41b187c2484449c8eb507d206c21c0c91b1d6d0d4607b81d324220014ae58dce83a702140028d451aee024c0e9891b1ae9074e09f81d301ed04fe1a8813f070239b424284708917001c41744859cda587473583a721b90e0609f80851aca001404b82bb01ed04fe09f800506a203dc0428381012e122c68e8484891748444d181fb1ace475408f921b1add121615d8d7487030f54325864d070111c631e8e6e88d3246c738401b8036422a052c01b0149116e00d85f488af006c8d0444580362a22220c01b168110ce00d8b42885f006c5ad44178036324220ac01b255d034e00d80d2881f006c9ce440d8036492a202c01b195d0ff600d9266815f006c05743f980361b4a1f9c01b261d062600d81888787006c93843c180364ad21d2c01b24650e1600d8fb886ff006c20b437d80363f021a9c01b1f4900a600d802886a30d44a75864506a303dc042835306a10cce1ab8e708627046c00942bb87c215bc0de82a728a60eec05d925c855b1ce4299413f800a36f4322813e854f0f847e7413f800a0aec6e6410183f62ea430440f997fa018455f40f7884a040407c813f007203da136c63d1d1d04fe08080f906fa078c43d40f792363a4c3208e95000e00dc21287b5103620bc9528fd104da0f0c21f84f5040615ec7df8e8c800f03dc003801281f3040400280851a8a04fc07c8219036a07b4212839f0c8237440e882031fa21ed43db8fc9253a2074416849d270a56cc237851909de459c6e440f9800a040418d80050202370410c859b0c8237440028dbf03c2183401b961d1b922b84492840108220a9c405852f07ea04e4a9b84e3254a004c08b80f90f690a9e6df81e10ba631946348425073e371c5e884592696149c96f83ab105e15b425184a10a8e15343ed9182843318ac6e7413f8c8a36f2080c13f055a04042c58e9082030ab410c810105623a4c2eb94610bae00dc21282a7087e20b47e487fb254a101c21e81392b623a3416ad1e300250a9e74586db0a3a0a9a158c631191e3a3a080c13f055a086408081b5009a166c0fa93d12af215042a285732482045c71a83e314ed040601781f5010a0dfc0808bf5022e4b52156c13f043210941568e6f1d221114945941a855b086409f82ad0e320b547318c6705610b5621282d503ae41f48538c5108aa1464ac442d59aba20bcad9851906250ab616a8e63055a193474a870f061307ec8db42d5a89e0b54734413f843200140428d451b9a0c2409f81f5083e1c6498a8dcf0c6250fc6e5413f827e0c260028dbd010a351413b87170611092e31c8dbc8433001404282191b8235a47488e75066607c41c28e93049650fc87d8e8f0c8e3a52125ce7503be175c745811f00f21e9c3d4882f0ff64d4c12543858c623a3ca1f8e8b023e077c8e9928e8667006c6e08e6304ba3a4c8ea855d023e01c47458caf06650dee3d487db16750866002837b0432162c1c2804d03e20e9420f90fb23d2151444288170c8e1ec474281df26dd0e962eb804d005e59049b781df006e39ec5368e7d0a3a413c2b6859d11090e8e40d880f11090e1600d804d17ea0e1420f811703e218c43238e831d9a046438694a10026526c0509070870b18c4a4c437f810a087e0888d768433086473784f110f5086610f82190036107c16a8e6117ea046420a80128433086416ac1db10f5087e1bf802f043e398473881df005e109416a90a486ff0dfc31c8219843239a21bfd44f1d6d0dee0028dcd000a02146a282bb027e0ceea1f8dcb03e218c46e790fb04d7191c6e8413f800a04fa0d1c1b503e215a466094a50346463209fcdc703e210941cf87731b9e175c13582691b9256cc961849f027e) (q (ReplayFast.packedGroup 6 0x8e425380cb02a63a9a065c197098a032c0398097094e0efc74485d7083e0fcc835857507ea156432e855c819708e40cb84c5083e01cc25383bf0bae0ea411483e3012e22fc1f9941b01963a9a114c02f0472065c262841f00e6129c2eb80970ad206f42798559237a19741cb81d7154a08b49144197894e399c25381970ace08a42a491fb1b19065e2b38229094e17dc0cb857b1d5117de039809b0ace08a425383bf0c9e0fac49f85f68c9f107c2eb85e30c1a166c2b4860123b61c6432e839715d222ec2a983f3104a14dc4338ae70c9e1db43ae8aeb15de3f6c34cc28b262515ee253886323da1e840eb81e51aba1c6473c4197806a107c25385d70bc618342cd8b8f1cf207940cb4567a8aa129c9028c5d18b61aa46c643b9877243c2262c239001a08a425391d5023e15a42ce8e78878b4dbc7444229801a129c11492211c0908a62538eed094e08a46cf803708623444687800d0bae47ec4408f310f6e159c3f087a3103a4efc88b91330af63dec0ca85c7087a040414291148453129c00692110451065e9b791e5240641f43d387ab032e1a2c40c87a329ea0f14a1e43b987f24baa189c425000d08eeab791e2801b129c752823b001a491c11c407580ea004a11dc3b9047617dc2eb84a7062639e408f933924821e9c2a287fb07f647a2189c5d703ea13147e487fb254a101c8e381390a8a56c41899240898b00bc3d3880d00ea457caee801281fb04f407e43b9877e0ee41f3823b094e1a9c03784232bd207dc5c991bd262a1a6426281491d4e004c73c901517651a9e2538dc4877308ec25392851b890e9e0268f348477003411cc4a71ccd03e62a0823a801b129c0068f7d094e00dc21888810f6e20745258f7b074e1a9a006c00d044603e43598239077e0ee2359c4a71a263454354d1d5023e040473c4591813250d207cc00d077e0ee411184a70472164400691d7077e0fac111823920d615d420d84a7127a07ecb07921d03b604042468d1f0d6a03e2006c4a71d52088c006823923f617da2c8c5911cf117de2538e88845347ec798402597224152006c5f72476129c01283a72c2239e425382051d4e003411445f7894e0094b0885f6804b088caf480248d4f19247c146a583f609dc9d34025894e39e432e81d900491a8e2d891ad20d51a8681486768d3f028c05084be8d2f59d41bf469580e204dc5c54687914e08dc45d4685826e1a06038819a8cab1ddc9894239894e38246ec84a7006e10c444087b7103a457470383a70ca9009601b8431110208e43db881d004919deb19861e8cbb39e4a918e668cb7030cae184c68caf05cc2a089a08cab19247074653968a16a45a44651955616a455746298bae46aa309c1d91da918461448295038e56a2307c02d1f460eba305c2992052411a2fbc1d91cf1061631e81848beb246c6d645f1923636122f5c0710bd517b61de8ca70aea44f42a381f1036e57148d445eb8142329c0f682770b6a554c2b1932e8bd307b40db809304a517963158d828bb718c43238db2874716ac1d145d98c563d022e7c7050cf20a9416c83488b97119c2b245c383da4d022e0c6311e0916fe08f8e608acb07b42b2453d826614f22dec1df0b6516d616d92eb290116cea128078820341ac2358463244a106c2ba81008b63175c0fd91aa8b3b06f424645998ad212322c9c64b21b9164608f91d48b07477c711458181ce115486f456d8c5637ca2b5c719190115969e8813304ee540a2aec3971175102638c813303f609dc1a4834b06c60b9a06fc5d7083e01c42598127288a02841bf9289029a037c06a9487295e006c1fe9249081115660fd90668aa318f4709454f877a4e1ca8792d6899b1474266454d894a54ba2a4c3bf2b75151e22f906a892f176c24b4543819232ca27fd2a3161913ee2eb90fb28c23a1227cc2130d7a51c227bd33d1c2913d637d878a89e7175c8ed44ef80562d82275c5d719911286a0b882f10621ea43d190c3046640821fbc3f70941139e3a1862087930f249a944e387ce2a9a26dc1311ff6134621092a0899704c45c28c57166e35ea1dcc41d247640040fe857523ae41ac1dc8061238513263228f92898f54f495942f58a960bd218ac43d062913161d384250e3d129e1df8004894710f421281b10e3e160c94d44a18a4e11642f441c3884a15bc8a781c2884b10f42124497896e0dfa248c097057512360fd945e89171ab40509573218e4074a4084492b6111961ba92ba844b190470b418d803200ec0c6816e825f04bc1124425896e177c1bf44138c5638521e1d289054908960db8224873707ec9db43258846107479f42df85460a740a390c084bf10f425690b9084201bc1f985df0262325497b4081811e0202124c5f704bd08fe32294bc844f085c30e421d81424a241e141d3887a423485c41c3a8ce59e48ba41b1887a0fe4003c43d18863fac1bf4005800e074c00380051d32070c04281b103e243ec1134005800e00140e9ce9f0c7a0212002c0070362070c0028dc30856491ca088e868387001c7508631010b001c0428d6b1d3a070c0e990f91d0d074e00380051b8606c42c581b1000e3a740428d6b000a370c908804d1d0d070e00381d31d3e3a740428d6b036200146e1858b1d0e1904751821d1d42070c65183b50ade0aec124823f2202104a124c3e126ae0eec2e483fb08c6) (ReplayFast.packedGroup 6 0x449c0d043a783e2329c21d85d718861e7c0908e79248e47a49a394a50806449c929877f149e00a40a4814701aa119426387d1290e30f40ae8653074e38223ebc3cd163d1f4e5e787cf82fa09aa3e1d49701c91f06b29826a8f7f17e482083f90f73007c0b747a18d36525a3cec21525761cec81b46538ca616bc2d58ba28ec353fc3b0479b8876186c1e585168f0f11940da83ec8243048421d8255201e04dc4c385d71886329c0f892470f0e1e7c3ce87a10f3600fc0da8e3517421dfc3b9959d003e452a3d0c1f1194e10ec2eb8c4304aa1e7c499961b24a60a7c23c87d101aa521c2328b3307fa30f4494891f091e23823cec1490f391e7e00b8023013e3f340b78273054a56748a5479d994e1e6c71a877f17ee14cc491479b994e024c44f877f061a09cc89682588f0f10ec12a8121026e261c2eb8c43194e07c492391e9294a180c97e84030f0e293c3bf82a502720524a3880d5166611545e791ad09d6459c10185190f361e746e38a030f764da23cec79d106a4d123cec7b108e11e6e4c38dbf210639d23c3c09f28311dfe527877284ab07c412a8751036a024a3b9c2a524a603741e994c907d91d8605f932f02ee03140da901304d70fb41e9412182421d84038843b0bae310c65380a1149e1d6c39a8ca70876175c621807102421d840508a4f0eb60c34970924703e212e43b68117081a17e42b9854502de00643b9875d179e02e437e80652ae604e40a18787048a400c5af877f0f3609ac8b9479ba4823a2c74a86db0dd6300460b82f318211e1e3bf837786ee2fc44e08c0d05e6304a3bfc77f1bce2dfc6f1477fa48239d23b9c0a1194e024c12c82530ee64e6c06183ed0eef525c8a84773897210ec39c9003169e050c8dd476d81421cdc8d98bcf01891d6e05081f1294a1d6a3b0c215028a0fd23adcd3b01951d4e6108a9513721d8c611430d8366494c1c241a183e2024c0d0825514fe0c341798a9310922a02090c43b0bae310c65381f125c20484299875b0ea61cda3adc43b03e206d43a8803f0d0201c40508a4f0bae310c653875b0eb91d4610a87508eb7491c0da92e1194e10ec2eb8c4303e205dc2b991f50e8e045c2a2875a8ebb44849e690d28eb72fdc22a83ab8eb6109c593843f105e203c1d58e8a86ef0ddc6048bf08eb737249208e8c8e8f0284b2780c4824301c40508a4f024210ec2eb8c43194e07c4923809304aa1d6c21d81f10126095492387468eb709cc92983fd01960fb4232474787da1a0a39ecad5157a0c341798b0f10922b72341cab915a60c341798afd10922b6a090c1211ace39f43418ca70e7a045c29987470ea701c40508a4f007e329c0f8843b0bae09cc05b80bd07fa505492c87310796411ca3880ca8e8f00fc34080710142293c0da84270876175c62181f1248e05dc2a2843f105e203c3a3845522424f34077959d054a1d4695d836904a11d1e59383ab1e191cf603880a1149e10ec2eb8c4303e24b8439b80c5017e404c6b3843b007e06d471a80ed07a6017ca1346df87da2a12090c43b03e2011c0498255248e39f434180710bae310c65392e10142048408b873d01961b7c39ad58107f9095610a92bb06d2095236fc0710142293c34184270876175c62180cb0a8a10fc39a882f01ce1ea48b186df1bc51cf62138139087e20b47e48fc28d07147473d44658876175c62182af042a1192157d47124a64542090c0a11cfa03cc39b80c5017e14cc9ff83ed150a2bd45698afb0a3a1a0c15781208e6f0284038827d04e647d4944924924a60ff43014735884e10fc85180a1017e196c08b8455164e458c6f3472d994e1cb2397cbb7177a0bfc5dc472d80de108c91c843b080a175c0fb9315188643ec5f0858d2a251c9638a86088e4700cc2158cb926a5152621185d700de10f41bf842503ee310c2a444cd899a4d4a38ec1f70df11c5e3268e848e230f9464f470b813214cc5fb8af48dfb431ca1082e08a93152437e470987da454237ec6052082526a37cc1231ba51bde61b90c28deb47d491c46f395662ad41758ab68773106c1dc86008de300b48e046ed87da22fa374c4ad0cf211cc8a8845308be0fb2371c64b1cc11b5e01992030b5647fa369c02b28991b3e04d853515511b066e487391ba100260048fca8d6b3b4c7858e4500fa3c9a359c64b1ce51aa671f8eff02364ec499d46a784ae0a92327c495160117de99e882d000245da2bdcdf7009a3c8a11dc11d0475159e739864b1eed15769ba8f70899f40a430e435f836a0634acc423b894a1164293835f0476133a266c82f107a13322a4c5d7087a21041bf44c588ae0a921f9d139014e00a21e2c1fb28e50a067f6836e81bf17fc1fc90388197180c97e9226801b032c06f81f724424bbc00640df8d4e032c2eb80df28c200340db81f1236e330419882510ad2471c4a4920b2a86445206fc4a71cf2032c0f892470bae037c1e2800d083e0fcc8f49377081a151480a912724820a044ba43c5894e032c9238ccf1d11037e2538e790196491c2eb84c5078a037c00643c5894e51bc20f83c50f5620442a444c5894e131489387b50f524ce474443c583be0f122a4c4a71d4a45ec74444c5a54a25e42538ea687eb10f425c92bb218e40ea065c0cb244258e400640cb81961a9a11dc83b00061efa11cc11d1b7108a601b823a832f101c5a986208197)))) (q (q (ReplayFast.packedGroup 6 0x55cc16e86fc81ab032c06a8b9102e6008c11c80c725c210ec08793970185043e09b85d706ea310c087862106d6142eab994a30d364d92087c5d70e76431c3a094a3124e4d9206ac0cb0472031c21d85d718864b8408780d504e602c4929813704fa01c4ab9801b2609141e146815702f605ca1fac6510b5e16ac58943a59cf239840a7c64b0d15043e0658239074a031c21d85d7188603541399253021e09aca38814f0a16063a087c2390876175c621827301620e940388a4f021d08e614a8238879b063c10b8620859b041c06841799cfa3a142928af482431c5c73c410795a2245c1788303159d03c63c8873323b90356063843b01964b8409b80710142293c11c80d5074a085c07892bb07ea030c24590050cca49741f68fab22a103c609b80a100e2293c970843b042e4aec863848b29461a6c9b340d58196031c09b80a100e2293c04d843b0bae041c90c92390242401486b80d502ee0fb407885ff059a4d6c5698afb15c64c0457e41218876175c063813700e2041c90c80cb0142293c11c8c430cb605e409042398512071ca6f417990f249743e041218876031c09b80cb014201c452782172576175c33b81791442053439f85070e72142c09087d706a505e609b80cb042e01c4083843b0bae4864621817702f24fec275910c82f30b3c087c3ed055d031e21d85d71886032c97080c704c209f40bc904706ea08e408780a1014602b433c8741079919a63348e5b1c86046c78e43cd807e025c4c383cd24b2059c1e5860325fa145c37d853310b5043e06382610876175c6218239007e05e41ba904704fa032c970810f0a020f32345c68b21063d145938f3c8d1738645938e108cdb3be46ee86a91db10f364c383cc8a0305740b38029080618121e6c097282a00fc0348065079602ec9ca43b995e22bcc2438afa8473032c0bc8b910bae10ec1ba9047018e09f41308c4325c2026c11c80a10146261c33c8a8d14f21d042d5862106ca2d747364239813609840878987113e29e411c801b079a2a1211cc987151a16ac30190152cc505e606382610876175c62180cb074a08e41dc817889bf068473c43b984e60984929827d02ba53440b380ed29a61814201809f08ae1f0a0bcc0c7019609841d2809702f10e9621d85d718864b8420d906b0772180423186df07071fb431042a9854a0fb40a042398bae10ec06580c704c209cc0bd8c4325c2026c0bc8bdb077105ee5108383038d05e6063827304c210ec2eb8c4301964b842f1860d02f6027c05080b5054a261c54381790b1e2a34547868b270253d20bdc273072209849298109003e05843bf86030e6e0734917898715022a0c5ae84de82131a040148987113d031e15485d70876032c11c82930eb6140401f8e79012e05ec063806322a2042405091271509042606287a10c02180c2018352818f39e42eb80c7074a46445e791270d361bf453f81091501140621d8b910a010aa621d85d718860aa48ec8509035206e4870866d01bb00fc06e4509a9be05cc0118157017e452492a42a9847210ec06582a929be1d6c28042a98196447c154450182ee49740b981d72a060fb422a87c126b6382483e8f34847310ec11c828b05320a6c06583b50eb6142401f809702f6140430181750046540c05f87a100c62a8a280c43b0196178c1da875b04720a6c14c828b0a1200fc2eb809702f6056c34089870d1a018c8a88787112214043a18ff9165218843a7869106ca0dac347ca7f15022a4c5418b810d9a1a3a3c3c89f0051140621d85d7003a22443a1862106ca0dac280932723e257b474245018a7214043c585ff24711a3621d85d7208e031c8c8919b20161a6c1e5860107fe067c2998bf7172a2e6c2478b1c833f10ec1ba87430f3505ee2eb8375008e05cc032950327fe2f3c37e8a53130e194c53c8a7f151a0aac346825b167a1fa40bd87d514fa067c1b28b5c86eb0dd41b886208a13071c0b980232bd508e606583b50eb610ec2eb8c430a1205d40118157268e08e23adc43b0bae310c970841b20d651041dc860108c6007c4a186df02e6063c80243839f7a0e0a3a2c0cb01291c5e3c887171cc11b7e34d90228a130ed421d85d71886032c9708509083651041dc809b17b514261da843b0bae310c2848dbb055200fca6880dd813e0374076948701c90aa606585e301360aa44c389a5014202fc5279004855329fc5468a830d1a0aa412d87e90fca20e443b8fad151e163c43c8a910ede1d12284c3b50876175c62180cb24ba05cc01181572a062f3c37e823914a62d4408983ed0a12454211cc9870dbe08e43b946dfa90e0a9411cd14901361b7a0d0d59704723812090c603124e4e9a065c43b0bae310c65381f125c209540d0813700e202845278121017a02dc13e827323ea494c1fe860301961d6ca3892090cf21bec81585350e6104860d081170242491c3c385450fcf3a243edd2411b891e1e0d0813700e202845278255194e07c492394a502ee1e1c0654255887609521d3c09304b1043e8fa810e834310ec12a81211cf210ec2eb8c43194e07c492392e10f3e0e9c0d0873704e6449c807925307fa503c488890905da244c4c48779212a11960c78772834307c4653843b0bae310c3cf80bf034238d49e79254834307c4653843b0bae310c3cf80c5074e15cc0908e79248e2f3c23686fd17d2) (q (ReplayFast.packedGroup 6 0xaba020c0ab00824004afc842300de07f43f89315087600fc280923907f203449e48165050e113402f915085e30a2c36242eb80661bc49c140418156400404c82eb0ae602ac211806f25c210ec2eb9377194e310c1fc86792082028c020827307fa1e74929404180de15cc211843b26ee0fe465392e10bae310c33c9239089a15d4135843b0bae310c0fe9001003201040b78fcd04861cec95d42eb8fe202aa090cbf317ce0bac5f64109979200fc808806481a310ec01f85012be200a419f923881972fdc73c40c5887600fc280806b22a2057c21994d08157034439b80ab019610ec01f85d7088602b61c890d7290502ae068803f015603140b581650e6e019405b80ad0211031606880ab007e031439b8121279e15cc97085d7026e10ec01f850100e21a0405095f102be08e403280b90eb90a1e01f85730aea028c0618449292e116c1e9801f00c205ba090c1630d090316055857501a210ec01f80cb050e025c7f9853905e204842fc904107f22f3c00e80c48243175ca4d87470ece2d3409042f18bae05a40b185fb0d021d9c344428781a202ac2b9857501964b8421d85d70e6e46445e482ad0bf617e412d8767130e2d341438e60855b1e44156878a84b710ec01f850100e257c437a41b1a96e065e06283ed017e0504802816f00321dda072c47701c9034606580d10bae10ec22190d705e202ac3088659032e096c0b78019003e06c20cbc19705e2175c21d80cb01a2184432c80b10886310c055931508061cd40cb82f10bae10ec06580d10c221964058844321ae310c055857525c20be2058c0b1296d0be60b780c300321f4a177d0c7079903463a2819701a209cc05b80bd015615cc2ba86c50ca1040e1198aa681a3034417880cb0c22040c0cb4105917608d44554103a5c202ac2b9843b0bae310c2fc82ee81a30bc40688377262a100ca4d80cb032e175c082813681a30bc498a84032936032c0cb843b0bae03440818767262a100ca4d85d7020b0284082877e820739e408b843b0bae310c05585730aea032ca51813706ea040c52782f9074a14cc22a87171792196a17cd06f09d506c621d85d7188615cc2ba92e10bf2116c0d883f90d3e1f3c06142f1832e10ec2eb8c43015615cc2ba854525c2075c2fe87e505df1bd409b42ab916e22cc17b88d8850f0a1c53d419781960bfc0cb825b84e6175c21d84430721065e05582ff02d6065c065861104b61d14178906905561a3c177830505f22b62177cab505de2ada347ca8114f60bb454142f181560bfc0b581970196184412d87450876175c3b382ab173a2a0454182f115250aae73c8e6105562d72334c98715022d745418a9305e2398217fc1970196184421d85d7188602ac2ba92e105fe19640b780190fa6540a32ccb91058605ea17fc0ab032e032c30887450876175c621857505fe17e418593c90df60fe436887bf283e1cf2185c0a3018a0fb422488bf08b50bfe0cb80cb0e8a1964068830b0fae2a0c17f8a7e8cb3032c0cb87450156184412d843b0bae178c3a78767169a196212dc43b0bae310c2b9857525c247d43b641978e8a4b8405585730876175c62185fd0a8a15d40eb87e50dea05a412d868f16ae065c453889f11aa16bc334419784b602ac2b9868f01963ff497085d70bfa15142ba81d70fca48e41899613032d1a3e12d87450bae10ec97080ab0ae6310c2fe85450aea075c3f286f50ece17ec0b680cb05991a264c3875884b71d142eb843b25c202ac2b98c430bfa178c2a2857503ae1f9437a87670bf605b40b4874f04b519663478e791cc20aae325866884b7261c53f8a9314f22a04155868904b60bdc36686588deb01c437a47e5876a33ac638920318b51a36346876f0ebe2c623ebcab71a5a2b023eacadd15ce0bc458742dd8dfa1b7416e818f20491d665ae87591cc11f065468a83152229fc54085a9128d1bce28586f2855f050415747a18f1a1e4439d90ea8f0f175c62187070df647d437e954c8eff10ec5278115218e1bf431082dd042d1d9e8639421201d1d6e3ad8c450ede30723adc7690ece1d8c60d475997022dbc5b982f116e11cf67ff88ab20c21cf21e7c3cf163d04ae58d812b2c022baa24ac8d51186125444d47578eb22f5c5e9473d9ce6076474246d59cb23e0c36a8e0e8d9f12dca8245018d62524a13dc43b209905e629a809b0d9e2b9c1188abc821f05e473c40d581ea16a446a40c789ea47743c540ab8876175c13d9047018e035439b80ab07960a4c1ba92e1026e028411c810f0cc21bf4a5194ad07fe14cc30086910e0e580a055c43b0bae0a4c1ba803f25c2019c0348137015601c411c83530cc24bf437e94a284f7035401f80c70bae032c13d80b1016e140430946a98b522782285c50b05e64e22285cacf05fe2b6213dc0d5007e031c21d85d7188604dc03880a10d0257c4527875d04f6142a309c09700c9142e09b80712be202848ec843b0bae310c9708bcf0dfa142a13dc0c701aa04dc03895f10876175c62180a1149e00fc340875d017211548ec8117019609ec39b8065037253441e094ab028614cc35486e30e7a2fdc37986130e83420c6e246a98d161aa473c81d91de11cde06580968dc71b8c73c46a98d163cd470494851ef9035606380cb012a035405e80b720d65054328468d95d61d5c577465187da29ca11cc3751886) (ReplayFast.packedGroup 6 0x108c21d850103f6175c061826b04ee03b49e78343054a1fbca10426b804a00fc30940c3808200940e3803f1f12108c201843b0a0207ec12c825104aa567406180d901a6017c55140c383f600fc7c485f9087614048ec8277296a52bc3cf95410185071e2998025008217e40fd826f06860a2c146828f007e3e2421d8501038e09aa167c7db1da909ae012804104de06e47f9826781de0b3a0e3c78d0f421b74a5782e68297306c6058bbf01b716bc0a540ab8bae310c301871516c90096020802507360e92012c0ab004a010406d8591038e02542ba843b07da0f4445f82a924710416189810511760c9c46a40db8876175c62180410156071c2fc83ff0aea036c012845104ce116c929826a88b70dd43a1851684cf10ec2eb8c430aea140c23982670c424f241b586ce88a302ac21d8025074a1ce414585d707990e9629c80da867f29bc55f848f15750c765728aeb091e29c213dc27b0ed21dbc58b427b95d61d8c57640db808207ec2eb80db0c0a010406d80ab004a16440e3827b061b15cc0fd92e10876175c32c860706260cc43dc427b808207ec06d960f015600940e392e1012a09ea154c4b5180509ee2b985d7062618440828e7283630b0c1e240db815601040fd80db038e009485f83ff25c210ec2eb86030e2a1c0c33c84730a1e0dd40d8817b091906c6012843b217e010405581c701b607ec301871525c21c0c33c8473083606c2133c479055109968158ff902ed06c6137932f04d5036e02080ab038e009485f841b07fe100c0fd843b0bae15cc2fc80db088619640d882570a1e14340bc873f296e4f2422983ed28ea1dda0d8c5d70876010405581c7088615cc0128479292e11cc1f693c902821b3c812831d058a131a06dc4230156026c2fc8041038e009485f841b07fe100c0fd843b0bae036c12b850f0a1a0dd439f95ab02f309bc0b284c481b7175c23983ed27921b3c36e878d1fe6307c7398ae3046a2ae2055c02500824b8421d85d7248e329c62180ab070247a49e4857308e60c4c00a826a8157009465380db015601040bc839b0a7105e62018025194e036c055804102f20e3429c417984aa10ec2eb8c43194e07ec3cf845a81b710ec2eb8c4300de108c91c8425206247a2055c041004a10ec2eb8c43194e491c97080ab070247a49e4857308e60c4c00a8708815701040128ca704aa10ec2eb8c43248e07ec97080ab0c06523438a870324a619e42398708815701040128ca704aa100c21d85d7188607ec970857301560e2404980db02f21cfc33c826708e60c34690861904a505e6621818f1a7624b206dc041248e0fb40d840ab994e09541ff84030876175c62181fb074e116c0af8fcd01b610cc287402582f2009402081fb0156583c21d85d7038e09ec304870306621394132817684f701040bc81c7004a07ec055960f25c210ec2eb85750ae609ec381833109ca310c32c816f0c3619e400c801f031609aa185c1fb2629099616183a482f3009402081fb0156583c970843b0bae491c1c091e926ee329c62184e50ae60cdc19886790c4209141854025808207ec055960f0a62147c02081fb0156583c132833f0876175c012827b0e0612fca8984510892163c2c88e7304ee030c802894f02f109ee02081fb01564c52012c04103f602acb07851f1ce6175c8a2801f00de025445d88ab27a200948314265808207ec97085d700e248e413d84bb097a071c8fa93c90e49071e0fd826505120a540e393d0867f01040fd80ab0bae0cfc3024625a21e566c9a6877116310cfe28f804103f602acb07843b0bae189430892392a2615d40fd85d70b220cfc82b828b0ca34d7c1e6433f812a1a34989861917220be4336833f032d18962ba851f008257a404d83ed15fa2bd43b58ae28c23507c521451f808257a421d85d71886329c05591e900820e049e480a30876175c6218ca7248e07ec12a83a708b63f3400a84770e11116e21d85d71886329c0fd8255061a0e9a1e7c6470d15053e0a786d51e750e965c88a21038e3ef40c18624867f0cfc28f852b1ddd0cfe77b85251dd90bfe399873b2792494c01480a7089e1a9a17cc7df04662a82143cae70ebe2c420cbcb0d0b5e2aa2055c04104ee106c0fd92e10876175c62180ab0e2a1c0c2fc848d294e4cbc33c8709088e2cbc35240ab88360fb402081fb0c0610ec2eb8c4307fe106c0558277028206c43088197088619649e8801907a60a1c89082c501b20a92143c43b008207ec2eb83ff083602ac30181b10c22065c32c93d100320f4c2b99496832f01041ff841b015607ec30181b1028209dc21d8343032e288443c9005050e005c05191c4850f100c21d85d7070a14cc3c887ef079e186a0cbc04104ee07ec1a1819707fe106c05586030362050421d85d701624f4400c83d3050e4ccc2998791055f1fbc1a28620850f15cc20d8423292e2cca0d8c1410ae610ec2eb8c430836108c20181fb04aa329c3cf830d27a200641e983a707120abc15280d90f862cca0cbc04103f609dc0cb834908060ffc20d80ab25c210ec2eb8603036215cc0c78a4f014640720cbc04104ee106c0fd843b0e2a17e451287610046065a0d8c43b0bae310c020827703f6522c301834b0ae60a1c32c81b0850f01040fd827706960d241b1948b08760e240a48772815710ec09295b125120fb4a4483d11866))) (q (ReplayFast.packedGroup 6 0x416011804100c6019e2eb8ac5072d018e20f843b0bae07c45be91e91886110c87d8573072a06cc0334041994e041401191e125c210ec2eb804109e643ec3868e2d013215cc0fd816902da1d9c895810700c657ca020c1050046478420f92e10876175c0958041021e2f840378119a16e025c80a88a3116e004c4fc813d1479043e01191e10256010408292e10bae052c5d2809b023244ac17283bd0a6e0fb4087827d020d04668f095f3216e236445d88a3002641b44fc81190606227c459902b016e02f424a414ba3c201049708573225657cc03790b7012e228c46c88bb13f20c0c18388b302da22aa095c10500464b842eb85590e324fdc2ba8573013604ac89586ed2be504ae35586ad0256347c3598d3e820b008c8f0841f25c210ec2eb81f116fa1cb48f49377194e310c3b390fb04aa15cc3808be101261d2435f906104b222ac27d816b0a1503662729614818701040fe802325c244ac35f95f3012a235445386c31175019e9708289057a44ac3dc95f280c71a1c73040418876175c621402598ce008e21d85d7008207ec01280230736019c1328063036212340da814a80c70e6c29c81fb294e10ec01f850125c2018c3a18105018619e423993f0818707ec13c871506860db40c04063818650d41cd8539091a06e40da81fb294e0c4421d803f0a02476497082a508f20f4c03186030e2a1c0c33c84b5014e49ac22a82772322045c27f80d91ce60c7411a833e81b31b6c29687408187036424640678082008c1cd802503f614d44a680670362030c24681b51c5e0e645658363157a072456e40c38bae010401180670186009492b848c818748ec19b8ba480cf0104011839b129a14d4012818b00ce0a6c0cb80d9161a053c03192a308fa111c061414f8082008c1cd894d0a6a00940cb8af501b307ec030805d007e175c302842324b1019e0c5804100460e6c4a68535004a07eca538311087600fc28091d925c2178c3068197036a53440cf943500ce0f4c03186030e2a1c0c9af8679014e039485b845702ba4bf42298455183e52bc8c88e73022e053a033c03f01b2019c1e5821716162c345848acb02fe167c33f94f4833f07eca53843b007e1404a6892e100c2454423b80aa832f0104011848c831701040fd802307360992082c5d70e060b6436740c3961a193c53a406595ce1dbc58640238876009401f8501008207ec011960f00ca3fcc29c80c3036a06e4082839905260da41b382a90a2504160fd960f0ae610ec01f850125c2175c65382a9228a01bc068c097020901960128023008207ecb07843b0bae019406881b50372052e221839881a3019421d85d70886034206ec9791d19034602081fb004a56a4011960f0ae601945ab8535087600fc28091d901a22e0c1cc93f9058a007c91c80dd27921134224873081bb19c45e7937881a301040fd80232c1e0094ad4857300ca4b8412d843b007e14048ec85d707120e049bb814909ca0cdc2324065808207ec011960f0a6a009401f8065036a05ac0af905901ba052c068801d00de025c46488bb11aa1dc44a7414b8e060b641a140dd836a057c21d85d706161c0c9af838301a1019602081fb0046583c29a92e1004a15cc12d843b007e14048ec82e90bae56a47f9894d00ca1d4406e87032792411c0a58a43183e48e40c5837308920f4c398805f2bd20be40cb866c829710ec01f85012b524f247f98e73029627d411a898282974b8491c80d1031611240b28b2b046e052a06ec04103f6008c98a4065a5c215cc12d80dd03f656a421d803f0a02175c032870326be4f240c782a508ee0f4c1e680a7007e09640a4805f01c903761378266818707ec2eb95a90552451400f93d0813f07ec2eb86510c0d0196970857304b609dc0fd816f0686007c17386e12471008e2b9843b004a00fc28080410bae100c1ff85f91f12008c0328b5f0a721ce40c780c30d8a0ab4221838d169e0314837879a80cb009401185f90ae6010421d85d701861b1404f844300ca281c1cc40658bae10ec02080250046030c04f844309da00fc7c4842307fe100c2a2850123b207ec0da838d00ca091430f92bb0b1e1cfc15293c908f2029c28783fd0272037408b819f1d2a4904360419f884615140e387e70c8e108c8b9842b26924d1204fc03f1f1217e421183ff080610ec28081fb0bae08cc135806502d60e141a180a3013e4f2416c94d080cb10ec01f850100d201940cf945708f24eba135c423012d08ce21d803f0a0206d412882552b3a11e4aa887d081870104012803f1f1217e4211843b0a0247640fd828d051606e49fc826f01860e241628612838f14b43ed86da81870d0c1a5875d024a5502011c5330ae6071c01286c50bae10ec0618443007e3e242fc842307fe100c2a2850123b208cc1cc878905fe1ccc011815702ca4f24152847708a6115406e811704d62fdc3f3426b87561f9a119c1c70bae10ec0618443004a00fc7c485730a02476402081fb036a09dc3cf93d1279e0a943ae80ed0f8652bc0a441c7818617e42118545004a476402081fb03724fe41378389058e0e2c1628535129a52bcac59121022e11545e784e5038e053c73941c795621d5c1e78233059d030e2998573038e010401286c50bf210ec0fd85d70f22030c0da816b03520abc1a140c38ae6071c02080250d8a17e43c8803f1f12) (q (ReplayFast.packedGroup 6 0x25c1f1806d15fa2b4c86b82f706c62b6a010c00d0046052c0fe81f103f615d4078816d0bc6025c08390c707c600820bdc35b08a5026e0a581fb03e207f40288023001a175c14481691722059c30083fb0cb205ec07882cb0f16431c04d81068513052c0f881fd03ae175c14486010836008c1f3800d012a2a9c57b810f0b563d646fe94e71b2d0a26011814b03f607c40fe800d0a8a15d40b680f107ce02545538afd15a6043c187924104f243446fe426787ce08de04a8af715c62a9c2d582371dcd05769e7815c8297014430193150806175ca318c430046182c09587332792099c0a5827d8372057c1f994d08297175c01191ab07c6099c0a585d728c6310c3018023262a182c211809700d301a415f913884f3375c9208ed284cf0034011814b00a2180c2a290fb0bae46ac06d83e7262a04ac211946304ce1df432c809b17fd099e2eb91ab00460f9c0a593150846003404d8ae3157208d4732414b80a2175ca318c430c06008c98a812b0e664f2430584030296099c1c780e52272187c135c0a30a85099e01180510c064c540958267218e175ca318c4302961ccc9e4860b0846100c2a291ab21f600340208377014609cc135426f8582028c135d13907f9099e02885d7029606d43018023262a04ac21191ab21f600340e8861904ce0e3415642678ef625fc1f18bc1025b2fdc096425b85ce52d20a5c0510bae518c621860300464c5409587332792182c2118403293646ac87d800d0296431c12d83a70efa09861f3806701262ffa12dc15f1f9a05ac22b80a701a6528c05f414b8bae518c62193150846100c3018545293646ac87d8023001a0e341d3815f1f9a05ac21980a70696114c08b845502963a1a12bcee10a4a3b92118cf5f1c0639cc10286730ab90146006802300a208c212ad02b07c63fe45e59118846701f46db423180c604f40ecc6490c9a3d620e4cdd70b7e3b8a0e3cee11bae537476941b3823e067e3258f54832f37ac08f8f2482ff05fc73081db1bc9062e1f1818082bb40a40ae4181a6ba01ac15e90fe82ff07640ef8dd682bb175c1fd8676829f584c30e414b87621f6c6fd8b271bf104f677085931dcd027e227809e8257175c1fd9096823337f47b18f6b1e52435478c410f9b163ca40cc8ed28213379483e8f0a820b39e46f28f171e161b4c6c4402195fa2b4c57f8ae30d961d5401040f18dc63c62012cc6f19d2340c68280251a0d036e7ac8d971ec63dac8978f28815b025457e8afb0ec6018e2b38f5e80a3008c00685d7248e07c49bb94630c06108c20f8c430a8a15842b990970fde036c0da8535129a018c05680e50c3e15042ca8fc702de0a7c1f1805124b103960f89247004609141af40ad8eb63d7c7b48e031e5e00947b84063a0562d5c03180ac81b707c4a3180230bae180c84b860b0e9219c49bb841f248e0f9c2988ff3179e253423d8c271862121c61440c38d060102056c3430081027e219848280cf37f40268f2880c740ac5ab8376808339e46f28f171cfa3c2c012c02f2151008e2eb843b0046161c82380250082098414a8cc117d5010621d858719321b442eb9047188615a497080410fa21ce489885c724161a4492e835d0cf1010621d85d70b0e411c64c8c430ad2483497093130caa2d643bc954301e206ec89884771a41009601185d70ad248849da83090c02107c01283b519d631c487a8d0e804b008c2eb85690c02100c21d85871932411c62192e1004a1f4439c873f2262171c905938b24ba0f642398a4f0d75009601185d70ad21804201843b0b0e594433b82571122293a011cca700460094202804100c610ec3808713003a12b401f850125c219e4230926a80c7008c01291e100c6202c180908709d5018e0118025080a107c9bb806f012e23642eb8067283e22ec46a87650cfa0ad473980630cba164c76340638982178c17481fb0ab21f8c45588b3046205ac4534025994e00940318041007e008c21d85d700ce43ec22181fd03f6025c056406780ce008a012c06300464784012809f00de046404f806f004a018c020802323c210ec2eb80c309e643ec3b3857302d205b485b80971146042445d810711aa229c45988b706b20c8a061c023083e175c3008573013e0094031802323c210ec2eb86bf018605b43b389ff1ce63a144da8e5f0c96440a061c023083e4c5204fc43b008200fc2808023083e4b842eb8be1228a12c425793c90c01018e21d8041007e140401191e1083e4b842eb81f1036a2c0c8f4937700c609440a485730e022f8433c801d013e567407680e4813f007c8844041994e030c0118041080a036c21d80150a02007497085d7013e041481786cf0dd215cc2798396820b107c2eb830d0ab1030e0118041194e027c8b780230082101406d806f012a030c1de86ec8187036c0828023008210140378095194e027c21d80150a02007c00e91e125c2175c37486cf201e2e4437680c321f904160118041080a036c03780950bae15642ba86ec813f10ec0118041080a0054280801d25c21c4c04f40db8876008c0208405002a140400e841f25c247a49bb8ca70ae6027e38086e88083008c2eb804100c6027c1448293158a0e4204fc0230082018c8f0841f25c210ec2eb81050e9e13cc87d870d1886110c32c8099013e15cc0b6912b201e0e44af982c711aa229c15580db1165) (ReplayFast.packedGroup 6 0x26e0fd85d701be026a0c8c5d720ae26c414583c5050a0f3209ecae315f6406c0c840f980ba003401181f101f206d4a1481770a8240ac4d0806681f3008c1f381f100ba00344ed802100ce04ac4d8898d20be198c33780f90e3d04ae0bb902b26b5027e2eb805d02da003401189db0042027c4d8805d0bae04ac923906b23ae04f489e87010e32135c26c806102fe08c431286ad0a9e185c5219328827b04ac8eb906b248e003401189db0042027c4d8813d03f646b4368959f00c60184346413d8c5204ae02e813d083e47a4006802302560174911813d813e003401189db004204f429889b1129a0aa20bad1c70bae05d42a08676827b008c04f81b507ce017400689db004226c40338531129a30c42d48c2c813f175c02e816d027a027c02e800d0046276c01085d70b6246ac0eb816d046241ac90e869b22c2071e38f85310da2307a0d3d06b08aa025489e83f503173d8c7ac84cd1ed505b62119634827b027c02e8023001a099c068812b83ae018c0ec81c681a3175c8e38605240e440420183110a8619da04fc05d001a008c4ed80210bae07c48f48251238e481c8808403042a4c4c832405d801a008c4ed80210bae15842ba85730bf2017421e831302da027c4d881870c3e060c33b81b507ce286456b8066813f175c006802313b600842fc85610ae60174189801f02da17ec0b7902b01a2003401189db004217ec2b0857300ba05b42ba825104260f8c14a405d801a008c4ed80210bf615d42a2812b031604f44d8815f02d6061c15a81a700de400491d805300c201741c28255013e137458f41a7812e069c3f782ae856b008c09e8187001a276c01089b1031604ac38c8535129a0954030943505530aa403142af8de603c2090c17f024203c2155c5d7262609f4205909684fb09f49e4413d804600344ed8021025617ec2b985d7027a0aac15782b50c16102c97782ab0bf615cc2ba8545012e069c21782f902fe39cc0e3c257038d0ad6006802313b600842b985fb025604f415582af0aea151498992ef034f025c3468f2f1d0a39cc0d38e02855f1c7c29a86d1183e018a155c7190a6a253403195e90553025c03241e5a052089a0d3c1e50f2d062e011800d13b60084095818b1722061c98990550c39062e2ba802307ce00344ed8021025604f404c8bff1d3904f682b902d051a0a2c98982268257003401189db004217ec2ba812b036a094410983e3036a4a142ba82948257008c0068e9d001a008c4ed80210aea0f9c0c589b1030e095438081a70bae04ac14d829d0c1601149e4840b0279095629a894d183230bc61885a303231dbc7bb418b8aea008c1f3800d13b600842fd85d7074e094410a8213262640a484b84070316212474e80592056415ca5b80511866045473e8d891e160bac720418b801a008c4ed80210bf22df492f8535129a05245e096251769059605193c88257008c0c393130c3a090c056cafb0b462be2028c1210e5e169460a82f3181d008601185d7004210f402880ad0e72110c84b82a9079902b62eb80ad025618020aecde51c82046c78b412b815a0144010843d00464ddc2eb860703f63ff435040ad8046008421e8051080602b415485d70886180c67281fb1baa026a056c41b080602b40288021004604ac2fe86ad0e861cfc9e4819102ba09f40b28441031506462018021004604ac3a186ad015a1cfc9e4827d00a217f42b0841b084610f42eb80e50c3e15047e3816f08820f8c92c40ad8bae0644300819126ee02b20c8c2550552008c1f580510d8e008421e800d03220aaa154c1f10c0509560118021087a01440c8842307d6475c363800d04c202b60118051004200342b085750ae60f9c5ab816d015906462eb865903e209040d392150c050146010843d0046175c02887390f1a1e2c84b818f0c3614bca0a93670c021654201866303222f24594938c80d302d49c54051801a008c2eb80690c02106c30181f1004210f40288c4308060aa43a183e303720954155d35b04b50aa630181f10bae18041ff843d0046063c30d83cd0b2a0a6c22d8675219501a6011857507c615cc2b08051004210f401185d71886425c305873f279205b4034816904fa100c98a416d8bae01bc211831280d3008421e80230bae182c84b8c4300a20aa404b806903f605b486382cc8553008c2ba800d03e2094410982959fe601640334293800a3a5a12dcf7702970764773413d81460e12028c02307d601440118021087a00342eb813d174a180c0f88167172202b42838878827b008421e85d718860144011800d0ac215cc0b4815f20b205ac0c390970c164c5430f873f0806108c0568fcd0486115c09e848b04b504f6863837704f63a12028c023001a175c0288ba50c0607c411b40518ae615840108023001a175c02881fd03e217f409e80950d0e0c4a028cff3262a108c8eb8023001a02b4033825104260162010c5d70042180420d802307c6014204dd25d271605cc2a181570ced014602885d70296008430083fb0886310c201809b037207ec0f88d3121ae4462144c1570eb901460068023029607c40fd80510bae0084300841b01e20fec279809b07c60a2439d95da851307c40fe80970bae310c0fd82ef020e059c62941b9837244e41e0406d85320da41b284ce804315d4011814b03e207ec04d816d02d200340fe80f10042))))) (q (q (q (ReplayFast.packedGroup 6 0x5b402c870f0e1a1b9407880c907c64d6a02cc025001a008c4ed802100ba1dd40288707282a1b140b9828d051615041134053839206cc0cf811d1b6d010600680230bae00940b6805107d608da012c051001a008c4ed802100ba1bec012806f2002010402c965700a605941c2405980c63422020c02500de008c02e800d13b600842ba80510df6595c020805907c6026a031ccdb0c96340a02cc00d00463a72020c57500460f8c011805d001a276c01086fb0d564f2403785fb0e0e0bc4355826f02de1b1400c90a0804b008c02c818702d6175c02e8315001a276c01085fb0aea151402886fb0e1e1c3401280412022018c0d48067081609f439d861d06d6025c37940678bae19da031c575012a02b202cc0230aea0f8c006802313b60084372805d0e1a15d42eb83150a8a1c3c02080c90df6016434a809a80b3003401189db00421b9402e870d0aea175c18a80510a8a1c3c02080c90df600949e480590bf61dd484b840b00c60a64814817f176e16945fd40638bf6276c1378849024101662eb802300ba0c5400689db004217ec2ba854500a21c3c38683e7012a043c0208ae302060c1413c4051801a008c4ed802100ba1bec2eb924700b201bc0b6928507ce3a74031809b13360142031d2470046016494283e7200200344ed802100ba1c3438785490bae05b4037815f030e090cab383190c3a3f34142865501a50146006802300b24a1492389db00420174386870f0a92175c0b68e9d07ce48ec03781f10df6094404d9091042a084c3c0877500f64f2442490971782101c0658051017a0b0405184532b3a038c1fe405983e2003401189db004201742eb80590ef2018c8e3861b25761504120817080c7017402c800d0046276c01087791336491c37d85d7212e037c205809f19460174006802313b600843bc85d7212e102c1c783870df64f24072913904d6187202cc05d0bae07c402c91c723d2100c923800d0046276c010870701b613ac39c861b0a8250a41f3806700c6090c594901a81b701740f88059238e491c006802313b60084387870d0dca036c0da94290a82326414289a101923c6206dc05d0bae07c402c91c71886003401189db004247a4201924707ce019c03180db131a406c2a082430c421cec32a8fcd01a7034c2198b1e81b7175c006802313b6008402e870f0df61bf40f8870d0f021dd495d824315722b6c5718af505da39f473c851d1e2d018e90391010a86042a02cc05d0046175c18a800d0046276c010854503e2491c02e86fb0e1e1c343728063036a094410a82131092009402093c901920f8c814869500b209bc02840c99eb23dac7948dfd1ec6127c017851d0187047c4214063801a008c4ed80210a8a07c4923805d0e1e1c341f3806302d6061cab380930185018e0f883a680bb003401189db004201744cd80630846400491d8337072e491c94291e9049a0f9c03683951d3a0a3402c406380c615d48b0800d0046018c02e89db0042491c35185b10cde1b447fe8595029d018e006802313b600840318719083e01744cd80c901f21014006802313b6008438c85fb07c6036c4bd806702fd043e1f3809515710326006802313b60084031871900ba107c06480f9a3d20e5a064c00d0046276c01080630e020174272871900da03247fe81e48193003401189db0042018c380805d09ca175c84b840b1336037c095809f93b60f9c033809ba12201645e393c901460322031c05d001a008c4ed8021013e043c031811901f2046421e85d708860344672809b003e05ca08cc43d0bae17ec036909702321cfc00f904127f20e62031c00d0046043c04f843d13b6008402e899b0bae0f9c04a806315f622fc08c8af7027a1964553413d8b5a052a08cc5d70ac215cc2fc8312821f027c21e805d001a008c4ed80210bae07c42218c43021e06d407289890c3e15040b7410f813e003401189db004201744cd83e700ce036c9ad824d2035036e2eb85610ae617e41898a190b5e168c4ad81871429027e006802313b6008402e809f01b6043c08c80f983520b0c09e81fb2c4237541b480f90c3904f62eb8175238e0cc422183928233043c006802313b6008402e809f01b6018c4cd80d103ae07ec7fe81191342195c2ca866f2071043e006802313b6008402e809f01b615140368025021e0b0c15587030725043e006802313b6008402e806d013e151401285fb01b60f8c7ec818081b7266c4ed83e7012a2bec0568af701b6138c1618a2117223ef457c859f04b5036e08785ad1eb2365c6fe86d31ec502b61f3854501b602b40c38bfe813f0174006802313b600842eb81f1013e06d409591c702ee110c4c4412b836a07c402e800d0046276c010806d262626240b785410c3a328c072409f83e20174006802313b600842eb83e700ce027c8e3812b08860904ac1409f80ba003401189db004201b4989809f01bf061c120861c813f008c00689db004201744cd826080bb027c02e87f0813f037c04f841b081a41ac90e805d001a008c4ed8021027a1c6420284d9202a03d45218f771ca23a1416986a8827b037c04f843d001a008c4ed8021248e175c351866f0da23fdc1e640df813e0174006802301be107c20291e900c6507c1f189ed0ede286207cd05f0cc619bc38f40df80460f8c02e802301f200344ed8021013e10f40c880970279) (q (ReplayFast.packedGroup 6 0x6f491085d7004a0104142860107f6482c92e817302ae19dc2db805b812e3f3a020c01b003a00842b4804100af1a440de920b20ee4264146828b2232085c2db861c80ab37ec1198dd68083006c00e8021037a15a42eb860107f632641e685b705160104b1184aa8083006c9108021012d00962b481fb00a60c22010c00d0046006c910859b010a15ea00ec01b2442008c0108095003a00941598404804b006c00e804100460f942b485cd037610f40128021001a48842eb817f00b601ec0314041803a10f42eb801b00821ce40c784eb188600949108021012a0034011914f13b61af435c83cd00b641bc02a86fb0f02015c33c4055887a006c39c8c990b7215a4910936729464a240304041804a007400d800d004648840108095087a010402e80670e7e015413d903902fe431c388806280cf32642dc868c8083009400d92210042025401185690082395c02ac01b244200340118055050a075c863920b020e018e6f28f0b290a3c5a020c025003648840108095001a008c020868d00bb3d7c7018f2f1b3a3014a734041803a10f400d85d70042008c2b483cd0516010447c40458d0e39ca020c28b053610f41ff845b08fe41da00ec01b2442008404a800d004615a42eb805d0082107c27991bd0c02075c033868d26260a6c14c80450036453c006802313b615a42eb841f0c021c4c38086ad0cf246f4031815b09e64c4c14d83e50902171430b9201003a290c26c817a80cf3d7c7018f2f1b3a39cc215936f006658c2020c025003648840068023020a0104033807b803600849108095004601ec0b3871080f7006c0d5800d00460094910802102fe02542b485d7238e19dc2dd8ab880db0a7410b831880a3444c09b8b5d0b422a2a020c04100a20174012801b001a008c8a7856913b6019c0d586fb0bae212486386fd202a0a6c14e80c70816471c054804506a5019e02e8063803615a40118e5680a30034011801b2442008402e809500a101060068023003648840108025020a017404a8569236e09ec020878b218e041c0b38e5680c304dc334405d803600842b485d700ba06ec0d585b90cee0fec300923700c501760068023003648840108095004a1aac8a7856913b60f942e4858900c21a4403184f30e0244ac91b920b0cf20a3c145938b09024c4c424821708a6136402e87111d09018e0308691001a008c00d92210042025401286ab229e276c142810500c61bec3c0867900ce01b438880a300f607148fa8113017a482203dd113029204dc582406d90920a6c1b684810cd5019e1f2870b1ead018e04a894d008214c41434061803615a4011800d2442008404a80250bae18041fd841f020a018435e805b0a6604b43ea4061812a482c4a680410a62041c3f7828680bb0a1c4ea825706f21f7c1168ac680b70bbc3b3829b05b9015600d85692442008c00691b7237a471c20f8285193216dc0bf8ab8804b006c010800d0046453c2b489db0bae07ec184855907361c5438192fd238e310c05583e5004a014c5cc81bb035609dc29c80550682016c898837510d9016e23a805901722c7a02ac32b00aa4644439916480b3029c937405585ce0d142734053a4163f6c0dd8176804b006c2b4839b0bae15649108021012a0034011802500a30104298894d00c901067af8f691c063cbc3698d9c804b006c1848569073607ec8e380410b720092020c5d7067900962cc801a8043006c91081f1036e0e9a00dc04123ae175c02e857520d61154006802313b6008438691ab004a1de402886e52c2a102c21e805300aa006c0c540558bae0094006802313b6008402e804100a21de4b0a843d20d6014c311840b23ae46ac3c2905d00c20c640dc83670cd600147ab401b9336195c1fa80b500aa006a029c5d7004a003401189db0042017402080510ef2585421e857502da266c37281a7058628845c8905d1f7a1872020c051001a008c4ed802100ba1c3c38685d7008205b40298f291dce3d8c78c96291bf9014e006802313b60084028802513360f8c02085d702da025c80d4041801a008c1f1805d13b6008401287791336014437d870f0e1a1b942eb831500da425c205911f01363d647948f631ed611642664025801a008c4ed802100ba1c3c012804100b2018c2eb816d00a21bec386874f00ce106c83591d72356018402d816700a610f42068987026e1bf43e0405388aa1b940c5815b01aa0d4c0cd80b30dc6014c54885a91519019e00680230bae0174012816d00a2018c4ed80210e0e1c34033843d0e720f347fb8097053619d4865846d07c60ee2033c00d0046276c010805d0e1a14cc006802313b6008402e870d00a2175c012816d0e1e05fc37280f10192018c02c80412af61e3c39d94d107c63f544c68bf90a82417c30b85ff014a1a5a031c041001a008c4ed802100ba1c1c5944059801a008c4ed802100ba014402080590bae00940b6959f012a0f9c571901b1eb23ca47738dfd1b2e08d4a734059972228843ba82cb10f23ef40c1861c808301642eb805d004a05b4028800d0046276c010870f0e1a1b94020806700c641ac8eb8455031626841fa86570a82015434080bd0ca607240ae864b0341019e006802313b60084028805d004a010406885ff00b2175c0b6870f0e1a10344c38137012e194c5ae8ee680c7003401189db0042014402e80250bae) (ReplayFast.packedGroup 6 0x28c2b7918081470f6c2c3843b187e1ada04fc0330941026e7358ebd0c8a3a9a011c54d24fe134a00ec41d01324f9200dc01b000e3afc31a8ea68037008c0038ead003a008c744801b16c61d3c00d80071d5a1ca429b8523000e3ab4317874f1d5237140038ead0136075c3c9409b883e001c36c8b11287e024a00dc0071d5a006c00ec6371ccd006e3a7894d003a4a146b680071d5a006c5c98012803b3a9424f874f129a3714017801d000e3ab43178c8f1d51008e326809b0046001c31a8e71000e18d45b18dce8137008c00386351d2639c431a8525073a109c6e78eb7084607dc24f843f105e0ce491d406d83be3a0a022c3df2c7901060038e92804b07d403640238c6a001c7498bef1ce1008672a84a91ca5007673c86eb0185006e9c188470985003632386351c3e01347a640078036175c00e87e1248e007c8358023001a276c8a780070df64baa003c01d248e001c2d88396803b001c00d85690bae007420f856b23b651bc1cb401d8036175c010843d000e0074b0a8739072e1ce42eb843d088615a40d883988043007400d92210ad2001c0108041004600340bf85d72aaa026c3bc961513b6007c383914f0df619e401284070152011204dc021000e007400d856900820e5a042d4c529ad01ee581819c80db46fc29e40679fe60992032c93d0201018e358817c80c310e43e8405f896a49aa02ec4210649016614c8596807b00f4222405787661b9a02ac071082901462938a688083175c0fd839b0e06471c06c4021803a001c00d85692442003401185d7061246dc30081d707f60ffcb0a909b218e00840de85c70b120094020938b008b443408a404182c202945564021800e175c00d91b70ad218041fd8309088636ec010402580aa1ad2010c01b003a008c2b480070612175c30083fb2c2a426c72b401d800e006c2b481f12ca233048e383310f3a262400d8569036e4b740f89651238e003401189db0ef21e0c95d85cd048a068c1f240078036453c006802313b6175c003924720d61f8434d801d08be1c0433c801f854201b200ec01b0bae001c3f0906b0d3648849089247012a003401185b108360ea48a785690b36178c4ed860d003a13b421e840d0946310c80a80f5117622dc2a9846325d60d3c42586df0d92423c39588dc803b006c003906b244248449238095001a008c20d914f13b60074349801f035601b4975401f801a008c00d906b08360074349914f0ad2276c96e92ea803b006c2eb87e1075215a42cd85e30c1a1a8c4a685310d921b445738b1116120a1c1aa83c70aa61ffc44a40078036453c2b49221001a008c4ed85d7003a06f496e8007083e50fc27985590c0205fc3898701225619e4010843d080a493c37e801f02e6482c2e38589004a1d0c020804520fa04247018dd71b6e0de416989ce808b115402c8f5c80833c8c7698f2f1bd610ac10286732785009600d8569003a001c010840509e606f400f817324164884a1f80970d1a0112010c00d0046006c00e9221000e50fc2eb856909e606f496e914f13b600842e3804100e2480430b80248083276c20f86010e261c0433c912b0ab205fc35a805d20fa115402087490049010614d84812411009604b868d1d45008600d85690bae107c30084f3287e015c34c9236800f006c2b4801d037a4b748a79221001a008c4ed85d7004200941cd817f00a210f439c84eb031e0f34837834500be1e2c27a80c7012e1c1c25a8041039a528c4c385ff113e001a02fc34d09d610f400d856907364b748a7800d0046276c2eb86b900c21b3c02f80410cf101863c086fb1fd65a0202fc01b0ad20e6c9108097130e04dc53c8a8d15062a045ae845d1525014600680230036007491080210ad200941cd817f037a4b748a789db0bae01442e380610e66431c30b80650dca1c1c031867900aa01c40e291f50f0e02a41bf84530bfe470a02ac05f02fe015402e94851eaa14847b0405d82fe0172032c02500a20ab2030c051004a14cc3c7405f885610d47ab405582fe01749b790a70f4e3d5c72684df1f4d014600d8569003a06f4012802125ba453c006802313b6175c35e86b900a216dc02a873b0e661dd433c860107f6100c02f861e80ab006c35c86bd001a008c9108569073605fc0de92dd229e276c2eb8c990c3a0fec203840b238e180434983290dca19e4031805f05360dc424080a3241255cc22a907d00aa042202fc21722720a7c051818880a3009400d86b90d7a15a400e81bd0736008496e914f2442003401189db00c20a6c39d848100be1bec33c805123ea02a42299249017202f488c4051801a008c00d9221003a06f40108569004a0e6c4ed92dd0d7a018439d829b0902017c3c08097130e014409b81490a21018e7918f251bd63c2c7938197050201e2030d13900b5017eaed802480bb01546f24041815208e2012c00d0046006c91080210ad200740de92dd229e276c01285cd0b8e1624020817f00ba0184031905300be1b7c368874320721d740b9405fa0a610f4011801b0ad206f42e685d7079a1a3414d805f2196116c25b91ad20724e32031c00d0046006c9108021004a01040bf8061012e09ea030cf691c065214797405d929a14c402e8065183e1d6c02f86d12626071c8d6829b0cca4de202ecf5f1c061f347974041803615a42ce801c804b008400d8569003a))) (q (ReplayFast.packedGroup 6 0x242c30d90470e7e06bc89f85c8809f0f6c0df80d0808307ac0654017802e13040498041085600cc0278dcf0056149ca0b8795214a20bc41880e703ae1ea43d191630096045ca4c81952b15013e019842b0982001c6e6802b0a4e505c3ca90a5105e20b441880e703ae1ea47e487a322c601d487b80890096045c83d80a1040604e40ca80bf049e0432020c017085601046e78ccd0056149ca0b90a5105e07ac3d48e830bd601d2020c005002e0104215802b03c60332020cca718d618f46e581bf0c82374200cc0cb07de429200bc06f194e01042528017000a00647648ccd03ee374c08b88330792115475f946724da03c200cc005094a03cc20e806f0982001c662832f153e0f2441980191d79005e02084a5194e013c19780171d05013e00280430a4e505c417883d0a9a18f41978e7e80870f6c7db855b2766107403786b7014610940314041a52e004a00cc455084a5a1a007cd690212003c6b44017823a013a007c0dd194e01040078e930032001400b80430b0e12e421e805524e61004863861a8087178c0f784b900de0284091916524e64a24527814305c2198433790250af2529200bc1ef0bc601bc094925f00fe010c200843d036e161c8a790b11886005a021c4b922ca010ca574017802e411c30d83d900c21cfc239959d04ea19e2021c2c90b850066002842b0032004c0828e74803300cc215826d282e20b45e18fc9232a42c200bc4b9002e0064021910116da044c0b7836d02f1003e00780dd9d26001c748400f801e037474685d30a3a130473a81ef03c214cca0b89852a390376094925f07fe0292007c4c11d1a109c009800f160e00cc07e96731ce9003e00981f30ba63a3428e814901ba13040199311001e25143e587f50a6a045c168838d269d04160f08360808304140208dc08217080c7df40418082361c08f85bc80830104084c3e9229901060208853284a430a083c63d1bdd04166e081051d26246c1588e90820b10ac6b4802b000e3a442e981e30c7a298474782030bd1040e13b81fb290204940818b512cda47d416b87150691040e13b8746814b0294ad841018246593a07dc4b9266d03e62538df881eb129c79240f1887215c2072c72105b61c6a071c64b0991037e32586451ee5002631c864b1ee9000e08d80fb0006002206dc419233a4e1a011c6ef073e129496387bd103620ec01140c98c66169a061c6390c96387a059c6391e59026e3188ef880b7082421b85d503b60dec53087b500b501f60058e6f0166026c005807d1cce597c93e80c880fb002c04d807d000a168429980c301322bd431e83db1cd9026e04d800b0166036c73385211cc639a41ce8427268a20bc0aa952d0025036e04d800b1cce54c473140d38c7a3602063d17f0be502ce0058dbd013601f400580c70a42109c0598d64818f002c063807c8193129c87c80a8818f0014061d517016b4caca7540b380565a0a054c63d1dcd01f60058e6680631abc1eb400b8062002c03e8e9080434eac3d390ce801702a400580991ff6008403e809b084e13c4aad8dcc815b192c6d540a9804202a4002932b057102a61ea802080fb1914010ceab004202640058ffb00fa026a052d28928b652ba03ec4350aae3712010c09b0016008406393f71cf2055403e8012811b08a41494035837a1ff2010c435012e00d404b8127086a008401ac14912f200d40de93e1152e08b404687b7103a02b48ae8df6804300d4af284b3037a405c6199289029a0a8cad2400b8062026c00580211e6e3cfc05287231b1d029679b84a71e56192c7a5932b27e5008600580211d69016e0008fe68043026c01084270bee4d4a010ceab0017191405280310016363479896610135002e00580a5013610d46cf803300b6455c7f2849d034a0082005c09b073a10d424f85d303ba08148c7800b1f6902960188e89014a18fc754932b29e102967528293013610b401b80270bce00dc216915d004e487c598405b8c8a016c04d80c903d2029402d809b26de1e9c40c80b51906029602d8031013637b4791842d0aad016e32280a5007e02a41ef805a8153026c05694ec814b026c05680c31a9900c60188005014a034c037841d20b60f745ef803f015214540b18169015e5952054c03f016602e405440d3814a4ac404d803101a61484213864b1b564fd421f40a5814a49f4052915901bd0296052919307aa00c2052c0310c72037c06980db01c6029471140e38062034c04d842701c613bc6d340e38c72027c0528dae81bf036c01880d30136109c3258e1d09de36aa06dc0310a42026a06cd2452889035628e8d6e81a7191401840d192162452014c03f0896111c5518028806300c475540c38066030a065c11f279608ba064cdf7006e030e7da8e04806300c401ac63f1d5100c604d80c9006200d41ed80c301324a4c0a489791531030e1ed93b3014614cc7c0851b0132461c06840358192026cadd80cb0186032c2168035265a445a065c1531b25030eb308f548063032c04d80c300624564702403198e631c41ed849f0a3618b47069197087621142c3890b08de00c4856861b086a080c39384fc81970324065809a81a305244bc8a9c819735b46e282932126454a064d0c50921031e0eb81e726f639e2061c0ad013502d68ae8f54815b10d42ab40aba1ce30d2054c3852ca9029e2158556814b) (q (ReplayFast.packedGroup 6 0x340078055009a162c03b802d0dae075c0498b89005a0ebc2a286d703ae166c1d483ed00ce406a02ac0550116373c0038dcc802f10ac96787b3002e455202ac00f007218f46e58005194e003c00680390c56373c2c386411ba214bc405873906023efc02a81d301c2084ca66405590160c047df956709f10036007802d289a00340078007005a015475a863d195a32c41108bf7268901560038eb5085618f40028eb30b0e015432082031f7e3ae2006c00f2bfa003475b842b17ee027421f400d801a070465380bf036e07bc75a8423247633042b4965128de4b7434e9207244a02f402f8004817f18ac75b400d801e0034003858b001e02fcafe800d000e003c0168c7718ea384c31e8269019b08849a240bf817e57f400740bf801a001c00780f91c2610ac31e8e110b0e01541018fbf044902a62ea84a5023a0b4c0ea8a568137191c7cf400d801e022c04d95fd009a166c2c583a900661b5c3788ce70406077c78f809307e200347cd409b8116003c016842b09ed022e0078429041e0156019808b25da00cc01690bb0116005e24994f90f69003e02a8017001e35fc6bd84a71afa329c054801700aa026c0078d7f194e02fc2658d82817f005c02a951a8137005c02a8d7b001e35fc65384a71afa026c054c007002a034c6c1409b802e01546a38d7b001e35fc04d91df1b05026e02a80170be1015602a80171cc5015600b80552cbe015400b800f0136001c77d84a71dc6329c02195348137005c0078efd094e3b8c02a841d2772026a02ac01700aa02fc0038e6f094e033493480a8819b329c00a94bb194e043400ac419108a1adc1ed80150d620edc87980a2817f005c02a84a7017e033406e91df1e1103768ef85c0819b0ef4653859b22b215bc66c8cdb19ae375c7758ee90a8e1614108817f218502fe93494c480ab005c04a800f00aa02fc003807c817f001c77d9535094e3b8c66e8ca700bb18342cd83db0d6e161c9dc856f229e11cc57c8af70a7615fc42b88250aaa19ec33c873f1f21015600780171bb6129c7718efd0c62246c77c93b51df5005e00b80551ad1005e02a800f194e017406680170396129c62c8b3f017e366a00bc00f00aa01740668017000e0344253926901b9005e007805500ba033400b85ed01a1005e00b84a71236352a068c4a71b3103362538d9480bb01540078ca7019a4a6402e40cd80aa329c066804f000e0342066cca700aa003c02e80cd22b2477cada8dae81b3049c06c40cda2b2033431e85f480bb01740038da7009e18f46d2405d80ba369c6d493b52b8d01763158da880ab003c02a805d01fe03d465380f1000e129c0e58f6481e3329c0e584a725ca03c207fc00f00aa017407f95fb1d1503fe07f9299000e3ad207fcca72532013c07f40fd884a0224055405d80ba001207ad5fb01e9017602a800f01fa042c02e94431d15042eafd85d881fb4a6495881c081e318f47b1405581e201540038e91000a015408780f1021a161c0f180fd085600ac85285211d1903f686187a70c823f2474a810b19cd03c60878055001e0014653804f0226024c08c8007087603f40ef8e81024203c43ca812588ce039c9be4121800e3314256841908ce4584044813309d2158c38240fd8056331421590b3214a1464078849308ce022425688c301f90466653804f021b18f4019842b005632dc65d810c822b082c1068fd68227001c07f8eb4821f01540078dc1194e043cadd8ca7009e001c18f410f81f2001c02785511c210426084878c80ab01540078e93021e09fc749410f82263a2c31a810f1d29044e3158e90821f1c34b2840fd883249941fc84e080ab0014007805501fa043c8ef8ec8821f45648ef95d681fb015465380fd1f3207c420d8d2b16f503f6215810f2b7a4ed407e410f8c623aca02ac05522b218ac190405580aa246c66381851a5200cc215802b0b3604360f191ff2166174c530820d04160adc0748fd680ab329c02a810d0825015602a858322b2477ca67405598f20154709410d8c5618f48ac8e1e80631ac401840fd81fa3a02084c74d0e961c3c1a340fd9f32384c079c02b203103c62908ebc803325e47e1400f8032003c0788d7b000e360c62b8ca7094e35f421d807d0c8218f47398d810e72161c485861a81e3003c00c8d850bca003c00c8d7b094e35f46c293b50c62360200cc0050032003c73140aba4ca45c423580ab25d501d608e80128033003c03a8019194e010c00395171cdd01d60078019083a03cc9dc8084803302540788dbd003210ac03a40198056001c2608e6f0c7a39b41ed86b701fa39ac25c8e3b00322bd473085052b6103f600384ed00f903c607880f308d239ba079d3b5066503c66f080f11bc218c49da8ddc81e318ac6ef400f801e001206ec63d1b2d004608d84a5002102fe3158d98802f129c6cd400f802e02fc00740118baa077c16980112c2d032e0828012817f329c05f80ca81a30a0c6ba40cb819635d431e8d77009e35ca066c63d1aa5032e0038d76817f02fc20e80cb277256d2065d3b52ba102fe05f95bd2ba102fe05f8d670852047c23887a71f92175410781df14c200049b640bfa97e4ed488d40178212005a03ac02b20e601d2044c46324d900660f58018802f005c0074055883607c45bd404f80aa10ec1ed83d1009d015621e83db0d6e161c1e8847908e6) (ReplayFast.packedGroup 6 0xbf203fc58d071a01fc0e8408b8c7a020c0048ca7001a06d40f6808b07ba00fc995843b22a200c4b2a909d24fa007c2c68577179219047cb838d090a01fe30c878f00fe0ab2045c4a70c7a020c04595bd1ec5022e00481b50b96020e31e805f00120034002932b000e3c840418e7f00120f7408f86ef00f21ebc3d685d310c21f742f985270a8a04ec26a40838c7a00340028009265649f4759407f8dfe11cc299405f8012512400680071b9a329c006805f009e001202fc00928920c6a02eccc91f8a56740d680ef2ca9003602e800c80ab49f4004400d894e0154006800900be43e493e8f7480bf01542538009001a49f4ab04055894e015402ed1df0019015e9e785ce80ab015c02a954e80af002487c800c80ab002493e800d801a001200dc63906ad003602b801b001a020a00dc009001a015400491d900360034aeb91930011015e8ec80088037006c004800d00ab4764764401b8036015c2148009001a476402a81d703da1754107907b26b1015e00483dd007e10e41e98473213a015c00683b500620174709401b8012015c00691d900aa075c0f6801b20f616ca00dc00907ba00fc92c91d908720f4c237800f0c6217541078e1d00360d4441b81512afd0176908841b0abe2f7c24b8ff5041e2672006c009001a18ac8c9832080af0f740478fb700ae4eca006c62b1d6e002401f800d0c8a178c02e8097054e021202ec05d0c5601540eb81ed293216ca02ec009001a086202ac00907ba00fc21c800d036a496400f856f27aa05bc05d840f0806416a00fc3dd2ad60eea00dc3dd037a15bca2580350b9a115424d400f8a4e371a006c3dd007e10e484e806f1f6e4ecc7d7806b017202bc0b18514801300240068645001d005e16987c68013005c00480d1094e001c00480170036366a004c009003e003425380172b763caa00fc00d001e129c00b800900aa3d92004c01f000e003400784a7002e006c796921b0011007e003800d094e005c1da801f00363cb4835857503fa001c2538d0d08464aaa00fc01f000e003400784a7002e006c7b38e01000e129c686906b08aa149c8f587b100ca280c08f8f1a803f005c006800f094e001c0594017803e005c006800f18be363c1da82230c9a36c400d8daf015a00962c3890b052201f200fc017000e009400b93b5003d0096006800f0c72192c6d6401f800e003400786391b21005e0128017083a01bc02f800d001e4ee41da82230016530c00f80fc802f017c012800d001e005c8ac842b11061ed43d491eb2971005e006800f0446025402f802500ba0034007864b002e387202ec3db27720fec1e8944b077e0ed403f805d014501fe111821b00fd017e02f91df004901fe1028ac880bf003400782232cae003400780250836001c9dc86390c96030c04f8f9480a302241ff84b701550096006802500a23a4202ac42b2c850146006800f0446595a012c00d001e088c0128df1047a2b0a012c00d001e001c31c8223208a37cc01991fd26d9006e0068639001d005e04f80e2801b022c0288017001a57dc00d400d801a35bc04580250856003403f805f087e20bc0288055073a4a7424e8d5f0252029203fc42b0a4e10fc417807f0856149c21f882f101e014402a812f002d022e322802480ff203c41e802500aa10ac006839d16fe0fdc17a8139258e4ba46b04025801a00946ba405580aa191400680251aaa513c6d3400b8446002a02fc0d52a0e368a012c05f2bd2009202fc0510446595c012c00d000e35dc31c801a801b4f04006401b80a2005c006800f003601546a28d1b00be3134012405f8e3207d46b884271aba20bc9b940558036014400b800d001e015403f8d4f1aa2541c02f407f801e003400b80510036346c02ac53300aa353c22c8d51000e355c0fa8635099a2c9c6ac86e5022e0e340844055805e001c6b7953f1aed006e00b800d001e006c03f8d45000e013403b85da80370034007801700a201fc003801b097256c409c8b7f00aa353a00dcd6f000e006c252820110e2351203ac4b3024e0872028c01700a257ec03a8017001a022c0074075801e00346b38d45191235da028c00d1ade0034007809d00a2001c6ba95311ae10146007807500a24ba409c8b7e813b014403a8017001a35dc38e95ce80a300346b78017001a003c028808b800e01fa02fc42700bd014600b800d001e014410f8d4880a3003c0068d45005e014203ac00d1ade003403a800f073a022c0038d67002635d421595288117003c006839d1aee359c009842b094a083c2ea918b015101fe2c58d4480eb35bc03a8d6680bf127c6aa839d281101560888da88037350c0888d62802f3594006c00d002e39cc00d86411cdd005e006801b00fa003c03f8055101604e400b4055801a0e8400dc00d2cae0034003808b00be01fc00783a91b7a015400d8e728117022c006965f00fd026e098824925dd022e003800d1ce201fc006800f1b7a01dc63f407f801a003cafe8e6880cf01bc09193eb00fe0ffc09a405f8852109c7814051823e014202ac70d0326146421f8c39214d003602a81ef00aa4bbc0064055801a003c02a805f0b1601342158093005a00cc36b86f103ae45545c48139075e1514ac28067288a0062033c0070c62026a02fc055001e017c6e5863d1b9a001c3188dce80bf166c0168dc90a42319463480cc80ab)))) (q (q (ReplayFast.packedGroup 6 0x446538437006a01b402f81b5073a00bc01d803f0baa083c002805308b20eb440a880d0f321ef4252801301621a04042815103be073a002c20f005e06d40f88ca7001e32240028084801f01b407680ef001e004c3ec808502660c5c20482770cc219bc02b403b8022017c01181f10b36183414983e3165a15f49ee83a3178900a602f808b0f25006e008809b004500460088023086e01b400d806700ca03cc042401b8022028c01140118046329c21b803500da06d400d802900a601ec04e95bd0ade512c042935700d2004420183ff002600ec05d80b92512142201dc06b223200f401d8273017a0f0a03dc097003706d4306921103e215d48ec9263008a2cb400d402980da43e403d80968047008c00580a9006610dc014805e8047329c011841b00ee07dc0368b7a8047019c2e8802300ee02a421b800b00be0e7405ad179101a3f243de849d094a004c94692e68047019c03b841d086e002c19780852612048c0654001810a13040098001004502a603b800b086e00d4942808f257e019c09194d50152004a04bc09700cd02be8a68c890f6a398438c80ae816720fc02640b180ca040a006d5f9001902b633380ac80c30a6c03040af8f521bda013c42d004d00a60149178815b197c33286612d0902a60828084814f0824052c1db1355028e0158f42813f32d402f409d87c2026e2c5805e812f189c022400f8d02511493a815727b5002e029800f00ee025cafd809f00120824306800b00c605540a4809c80170024653806d084201bc005809b0129027e1ef965e812f025c03b409d92f2086c5d84097852657ec004809703fe02147d4832d0f69025e00480958c5a019a000c0010c29022e0008e38810b000473c408380023ab2040c001194901f60008ca880ef00046e2406d800232aa033c0011d55018e0008ea680bf0004744405980023aba029c0011d4901160008ea8806b00046b640298f8a2032007c0011d4a00046e28ea91ff64bbc94f80010262108404086331ccd002e21c84ad06fd00260008e66800b04ccac540018012002c01480730002088c04b80450009002e02c8001801e001c000800b1ce200a401780010856003c00382e3005200bc000800f000e00d475f93752aba20bc407957d00d900d600481b500520004215800f000e01dc766852d28b2429c22a81df0aca3a0a005c00b001e001c0008e928053003c0298035247607f400481bd001e15a40bb80290009014e0298059801e001c14b40538002003c0038009006a4a1473840358002003c0038dce805302dc01a401ba82a2682000c001000a01cc0048029012e011400d4029805204440004029801609740028001001210ac007800b036a07c4014943f0ad2594466083df006a3a2c90385cd25fa02dc02989491cea492400880128053002c13f400180b2000402f80970052003c91d811703fa080425286f90025017e02f800180b20024215800f00164a146e0944d269600043e2882c80b301640318247001e58e404b406380b2017e007900104950166004800f250a0cec6e34029801e001c0058262801f003c0048029000a192c761932b1d9218e4014c02900b2162c02c800900c6017c04781f880c7002402c8029001e3a0402f92bf2502108475a81230476004a02fc00f1b9901660078e6e8053003c0058e90801f003c053800f00e600240028029012e0114a8b4029801e162c007800500120164995802880b3002c13640298016246c749400f801e01f401480590012023c59a800480b300a403180088053003c014831b00fa18f402c8009011e017a02ccebb084e002495f8117011e0e74033805880bf535473f4059a9de004a014c00f00be01f401480090016023c2158bf70a664afc0f78117157a10fc417883d1d1601642f7836e80b3002c746402980fa57d4004400f801e00a4322805880c70014995821880b3002405a800480530304007c00f0012023c42783ff07f64afc0f7806f245a06d465382df235e02c412c825306ca06348b4837d07fa02e4144401f842a0164ab3400f80c6007c18d8029001e0024002843904e200d4215846f01ce1262014c4a70051018e2538009001637ac02f932b0ad9017e0058106805300246fc932b0825007e00f80290c8a0024002932b2a2d00a600495f5003e0024002932b0635007e00f80290c8a18ac2538eeb010a108403784ad08720dfc00493f7006a0f7c13893d30a7e178433083f921ca14bc2818e73072e50ac3a94029847e007e00495f50431003621d909d0b1a00fc1ee9151265601bc20e8fb72766018c014842520264ff4062400b80120034005932b000e0f54006801f00be001c737400b80be00340038009003e129c00580971dd20aec06f407f88320cd2005c00d000e017c004801f094e10740378d0b1dd20ed400580df084a0f849ab964d2765017e004801f000a003499580c080ab045c9448986806301bc20e80fc803f002400283dd00be01cc01f9259036a003421d909d0062454499580550982020c65380071d86022c0f6801f0aee2f2403f841081170034003808300be01542608e8120f616f202ac00d0106001c00280551d69020e31e808300be0024653800d000e022c26081b503da00141ee803f265610ec8a880312caa427400f85450aee2f240f1807f0a7213040398ec7263214ac3f58c0101ca) (q (ReplayFast.packedGroup 5 0x14041800b026201bc210800d080a329c033825f0a5e4c2402c8643001100360058ffb0262003402384d0801b00640058155002600d4031800d0119006600c804709b6002a00cc019001600d4031804526560a4c01b915d103e1eec0aa82d48033007c005800700be019c0318ff1101a3f240aa8018803f002c01a800700ce57d400ac63f0011002e0028083001601dc00f8023006a0084653800700ce002401480451a3a00541494023803e01dc0058223004600d40158ca700fa0204003804500ce005489d82930f52033a011c007004601dc010801f005300ac25680670116174c89d87af10c2119c06d852f00ad008e00580348043007c03b800b006a008c009802b000e019c0318021086a25e404281252179008e00f800b0051007e03b800b007a10f4256805b05be007c048803b006a001c02f8067001200aca0d81db21661e9c3d5907d10321e8c249848918824e140ca82930b0e0184011864300b1007e00f804d00ed016e03b800b003e013401a805f0012076c83e858121650136026805e803f01dc2cd801e807b00ec2cd8077000e017c0338063009a10d42ab8008807701dc00fc00700be011401d8066801700f487c800b00ee00f4003806700b6018c00f80091a3a49f4149401f800e019c022927d003e015a02dc00b002600f493e808c801700f402d843d0015016e01e806324fa0a4c8ae881f0f76568a02bc63b00b100f603b800700be019c01e804526560a4c0268d1d001100f603380770077162c98b8008805f028403885b504ee52bc2b18159082e05ca014c0d92b75008e297880b1552051c1b88367159608ac573401f8832007a005c4190015007e180807f1016309407081472196007c8e540118022022420085df0155007620085df0bba4bac878401187ba00fc8a8847900b9003e050807109721094b0c400b8f9201d2002c005003a002c0078011013e0022008d1df00a5003e00e800b001e0014014803500120044029401d8046007421b80952bd202141038be50025008e00e805b00ed0076002800880374ba425c814502860284091810122921d1ca5882a52272055c2074011a1f21834064400f801e00440398b7500150046002801b0022003c6de801d015e39a200ecb75001d0046008801b801e10dc1049185014a002a008c00f073a001421b8e6f0ba2004403980b50015004600780051cde00b47a18dbc801f003c0198047000a10dc04c800b00ee002402f8633008a00441ed8293200200748c380670ba20002008d23d0129003e0028437014e0022002c023000a0044059805e800b0014008802300be011400d8c8f19120212002c01b0046) (ReplayFast.packedGroup 4 0x205440b88610f4a00340478035006600b43078049032a039ca59808503c23f82006c045000e019c029805f05ea205c2e99199022e535409180850026078425280168007002c029800d001e000c03b8009000e019c0368ca71a3a0a4c321802500b1000e007859b000600d40058053001a01dc0038ca70446013c149808100fa022c8b6400f800600d40198077000e019c022800f0012454c0cc8f14801f0114001803500ee00ac01980930016014c006800700ce01b404590c30ba61ebc3d587ad10c21e8c3ee804b032a003c04285eb01ee004c2948058801f00ac37780c6800701dc003806700060024007932b1a3a0a4a007c0030012001c033863f0089000e0058053001a000c03b800700ce01b4653808b0ba60044149839f0862003c00984a50236456c8be400f887a00bc042811f0dde01e456f84010bba0074056800f0a8a11bc09f85f2802310f41ee803f07a611e40a0800700ee022c029806700da329c02890a1054a0064009811b00f21eb43ee85290022016200cc02f0d02051407d80552bbd000e005805300ee14cc031851b086a127c0018093119600d40038067215e501a001c00b00a60034031849f086a146c03b800700ce01b46538041010a00bc00989790116000a006c00700ce017c22c8077007241f40ed80088017))) (q (ReplayFast.packedGroup 3 0x3c0048099040a43347da808700c604e40fc92e901ae0212007c00300be002c0298001006a45e440b87a5102a1e640168033000e019c2e9800d0b36020403e822303de06dc620804901ce03a407594b3010a0784377885f0a8a05c40a88115039d00060058053000e019c006800326560a4c21880370002023c00492bd22ae0b4424e84a505f500060058053001a4cac1498037000e019c2e9802700c610c4001806f00da329c0fc801b000100360038067008a00540068003083a002c029800700ce01b46539309065e048c0428013020a10c421a82930062018a006c00700ce174c02280030016014c02f82f50a96) (q (ReplayFast.packedGroup 1 0x1bc0058053000e019c0368ca70ba6000420e80430526431401a966f0386018a000c05f0016014c000803522f220347e488150f3200cc001800700ce) (ReplayFast.packedGroup 0 0x14041800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39952 : (runProg 6 (evenMask 217) (s39952,get4 s39952 0) p39952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s39952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1145 u85 85),Z4544,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1892 101),Z5492,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2800 u120 120),Z7007,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z295 u66 66),Z3866,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u27 Z1364 27),(R Z4756 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2221 u108 108),(R (R Z6234 u16 16) u80 80),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z7441 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4116,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1512,(R Z4869 u8 8),Z1512,Z1512⟩,⟨Z2409,(R Z6570 u104 104),Z2409,Z2409⟩,⟨Z3192,Z7679,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z964 91),Z4336,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1631 u16 16),Z5136,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2616,Z6825,Z2616,Z2616⟩,⟨Z3302,(R Z7806 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4592,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1940 101),Z5750,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2856 u120 120),Z7033,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z3980 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1391 91),(R Z4784 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),(R (R Z6315 u16 16) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),(R (R Z7459 u16 16) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4160,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1531,(R Z5014 u36 36),Z1531,Z1531⟩,⟨(R u44 Z2440 44),Z6657,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3208,Z7727,Z3208,Z3208⟩⟩,⟨⟨(R Z1013 u18 18),Z4388,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5178,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2651,(R Z6862 u104 104),Z2651,Z2651⟩,⟨Z3352,Z7849,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1232,Z4656,Z1232,Z1232⟩,⟨(R u57 Z2067 57),Z5799,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2873 56),Z7344,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z4012 u8 8) u36 36),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1424 91),(R Z4811 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,(R (R Z6338 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3100,(R (R Z7482 u16 16) u80 80),Z3100,Z3100⟩⟩,⟨⟨(R Z747 u16 16),(R Z4216 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1547,Z5079,Z1547,Z1547⟩,⟨(R u121 Z2529 121),Z6712,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3252,Z7757,Z3252,Z3252⟩⟩,⟨⟨Z1033,Z4444,Z1033,Z1033⟩,⟨(R Z1786 u36 36),(R Z5375 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2689,(R (R Z6936 u16 16) u80 80),Z2689,Z2689⟩,Z3443⟩⟩,⟨⟨⟨Z186,Z3816,Z186,Z186⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4722,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2150 74),Z6026,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2931 121),(R (R Z7423 u16 16) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4050,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1495 u85 85),(R Z4847 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2376,Z6494,Z2376,Z2376⟩,⟨(R u121 Z3150 121),(R Z7652 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u82 Z914 82),Z4284,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u27 Z1572 27),Z5103,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u82 Z2574 82),Z6775,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3274,Z7782,Z3274,Z3274⟩⟩,⟨⟨(R u21 Z1104 21),Z4502,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1860,Z5417,Z1860,Z1860⟩,⟨(R Z2748 u85 85),Z6980,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z1158 7),Z4552,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z1896 101),Z5596,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2804,(R Z7012 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3875,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u91 Z1378 91),(R Z4760 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2227 44),(R (R Z6302 u16 16) u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2953 57),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z656,Z4130,Z656,Z656⟩,⟨Z1516,(R Z4883 u8 8),Z1516,Z1516⟩,⟨Z2421,Z6588,Z2421,Z2421⟩,⟨Z3196,Z7685,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z973 91),Z4348,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,(R Z5154 u36 36),Z1643,Z1643⟩,⟨Z2627,Z6830,Z2627,Z2627⟩,⟨(R Z3311 u120 120),(R Z7811 u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3668,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u56 Z1205 56),Z4604,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1961 37),(R Z5761 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2861 56),(R (R Z7295 u16 16) u80 80),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3988 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),(R Z4792 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z705,Z4178,Z705,Z705⟩,⟨Z1535,Z5026,Z1535,Z1535⟩,⟨(R u44 Z2447 44),Z6667,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3219,Z7737,Z3219,Z3219⟩⟩,⟨⟨(R u82 Z1018 82),Z4404,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1712,Z5190,Z1712,Z1712⟩,⟨(R u56 Z2658 56),Z6872,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3763,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1239,Z4672,Z1239,Z1239⟩,⟨(R u121 Z2096 121),Z5854,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2877 56),Z7358,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z512,(R Z4022 u8 8),Z512,Z512⟩,⟨(R u91 Z1428 91),(R (R Z4816 u8 8) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,(R (R Z6342 u16 16) u80 80),Z2345,Z2345⟩,⟨Z3105,(R (R Z7486 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4242,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1551,Z5085,Z1551,Z1551⟩,⟨Z2552,Z6720,Z2552,Z2552⟩,⟨Z3260,Z7761,Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1044 21),Z4460,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1797,Z5382,Z1797,Z1797⟩,⟨(R Z2696 u120 120),(R (R Z6941 u16 16) u80 80),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3456⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3828,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨(R u74 Z2162 74),(R (R Z6043 u16 16) u80 80),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2935 121),(R (R Z7428 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 Z574 44),Z4064,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1500,(R Z4853 u8 8),Z1500,Z1500⟩,⟨Z2380,Z6536,Z2380,Z2380⟩,⟨Z3173,Z7657,Z3173,Z3173⟩⟩,⟨⟨(R u82 Z922 82),Z4296,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u91 Z1586 91),Z5109,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2580 82),(R (R Z6783 u16 16) u80 80),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨(R u56 Z3279 56),Z7786,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z1111,Z4510,Z1111,Z1111⟩,⟨(R Z1868 u108 108),Z5441,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2758,Z6988,Z2758,Z2758⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1167 7),(R Z4566 u36 36),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z1901 101),Z5636,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2813 56),Z7023,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z3881,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u91 Z1382 91),(R Z4765 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2235 44),(R (R Z6306 u16 16) u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2973 121),(R (R Z7450 u16 16) u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z668,Z4142,Z668,Z668⟩,⟨Z1520,(R Z4888 u8 8),Z1520,Z1520⟩,⟨Z2431,(R Z6608 u104 104),Z2431,Z2431⟩,⟨Z3200,Z7694,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z982 91),Z4362,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1653 u80 80),Z5162,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2641,Z6846,Z2641,Z2641⟩,⟨(R Z3316 u120 120),Z7836,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z1212,Z4624,Z1212,Z1212⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5771 u36 36),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u56 Z2865 56),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z491 74),(R Z3996 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1399 27),(R Z4799 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),(R (R Z6327 u16 16) u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7474 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4188,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1539,(R Z5063 u36 36),Z1539,Z1539⟩,⟨(R (R Z2482 u104 104) u108 108),Z6676,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3237,(R Z7742 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z1025,Z4418,Z1025,Z1025⟩,⟨(R Z1737 u38 38),(R Z5225 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2675,Z6882,Z2675,Z2675⟩,Z3380⟩⟩,⟨⟨⟨Z172,Z3780,Z172,Z172⟩,⟨(R Z1249 u120 120),Z4684,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2109 121),(R (R Z5970 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2881 56),Z7369,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4028 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1447,(R Z4827 u8 8),Z1447,Z1447⟩,⟨(R Z2353 u38 38),(R (R Z6348 u16 16) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),Z7640,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z830,Z4256,Z830,Z830⟩,⟨(R u27 Z1558 27),Z5091,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2563 u18 18),Z6726,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3265,Z7766,Z3265,Z3265⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4472,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1812,Z5394,Z1812,Z1812⟩,⟨(R u37 Z2703 37),(R (R Z6945 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3509⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3837,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u74 Z1345 74),(R Z4740 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2175 44),(R Z6070 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2940 121),(R (R Z7432 u16 16) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4084 u36 36),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1504,(R (R Z4859 u8 8) u36 36),Z1504,Z1504⟩,⟨Z2386,Z6554,Z2386,Z2386⟩,⟨Z3179,(R Z7663 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4316,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u91 Z1596 91),Z5116,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2584,(R (R Z6788 u16 16) u80 80),Z2584,Z2584⟩,⟨Z3283,Z7790,Z3283,Z3283⟩⟩,⟨⟨(R u82 Z1134 82),Z4520,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 Z1880 37),Z5452,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,Z6998,Z2771,Z2771⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1196 u85 85),(R Z4578 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1936 101),(R Z5710 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2850,Z7027,Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z3886,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1387 91),(R (R Z4774 u8 8) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6310 u16 16) u80 80),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2977 121),(R (R Z7455 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z679,(R Z4152 u36 36),Z679,Z679⟩,⟨Z1527,(R Z4902 u8 8),Z1527,Z1527⟩,⟨Z2435,(R Z6618 u104 104),Z2435,Z2435⟩,⟨Z3204,Z7701,Z3204,Z3204⟩⟩,⟨⟨Z1008,Z4372,Z1008,Z1008⟩,⟨(R Z1657 u80 80),Z5171,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2646,Z6853,Z2646,Z2646⟩,⟨Z3326,Z7840,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3727,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1222 u8 8),Z4644,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1995 101),(R Z5780 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2869 56),(R (R Z7304 u16 16) u80 80),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4004 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1403 27),(R (R Z4803 u8 8) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),(R (R Z6334 u16 16) u80 80),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3089,(R (R Z7478 u16 16) u80 80),Z3089,Z3089⟩⟩,⟨⟨Z724,Z4198,Z724,Z724⟩,⟨Z1543,Z5070,Z1543,Z1543⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6689,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3245,(R Z7746 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u82 Z1029 82),Z4428,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1761 u66 66),(R Z5342 u36 36),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2682,(R Z6924 u104 104),Z2682,Z2682⟩,Z3386⟩⟩,⟨⟨⟨Z176,Z3787,Z176,Z176⟩,⟨(R Z1253 u120 120),Z4692,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u44 Z2128 44),Z5996,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2923 57),(R Z7376 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4042 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1477,(R Z4838 u8 8),Z1477,Z1477⟩,⟨Z2367,Z6459,Z2367,Z2367⟩,⟨(R u121 Z3142 121),Z7648,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4272,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u27 Z1565 27),Z5097,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2568,Z6730,Z2568,Z2568⟩,⟨Z3270,(R Z7772 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u21 Z1097 21),Z4488,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1817,Z5403,Z1817,Z1817⟩,⟨(R u101 Z2732 101),(R Z6974 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3517⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3860,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1351 82),(R Z4752 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2214,Z6080,Z2214,Z2214⟩,⟨(R u121 Z2945 121),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4098,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1508,(R (R Z4863 u8 8) u36 36),Z1508,Z1508⟩,⟨Z2395,Z6560,Z2395,Z2395⟩,⟨Z3184,Z7674,Z3184,Z3184⟩⟩,⟨⟨Z936,Z4328,Z936,Z936⟩,⟨Z1621,Z5129,Z1621,Z1621⟩,⟨Z2588,(R (R Z6792 u16 16) u80 80),Z2588,Z2588⟩,⟨Z3294,Z7794,Z3294,Z3294⟩⟩,⟨⟨(R u82 Z1138 82),Z4530,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5467 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2796,Z7003,Z2796,Z2796⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1148,Z4546,Z1148,Z1148⟩,⟨(R u101 Z1893 101),Z5493,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2801 u120 120),Z7008,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z296 u66 66),Z3868,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u27 Z1368 27),(R Z4757 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2222,(R (R Z6235 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R (R Z7442 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z645,Z4120,Z645,Z645⟩,⟨Z1513,(R Z4874 u8 8),Z1513,Z1513⟩,⟨Z2414,(R Z6572 u104 104),Z2414,Z2414⟩,⟨Z3193,Z7680,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z967 91),Z4342,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1632 u16 16),Z5146,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2621,Z6826,Z2621,Z2621⟩,⟨Z3303,(R Z7807 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1201,Z4596,Z1201,Z1201⟩,⟨(R u101 Z1941 101),Z5751,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2857 u120 120),Z7034,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3982 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1392 91),(R Z4785 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),(R (R Z6316 u16 16) u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),(R (R Z7460 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4162,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1532,(R Z5018 u36 36),Z1532,Z1532⟩,⟨(R u44 Z2441 44),Z6659,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3209,(R Z7733 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z1014,Z4392,Z1014,Z1014⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5180,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 Z2652 56),Z6869,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3353,Z7852,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1233,Z4662,Z1233,Z1233⟩,⟨(R u57 Z2070 57),Z5820,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 Z2874 56),Z7349,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4014 u8 8),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1425 91),(R Z4813 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2330,(R (R Z6339 u16 16) u80 80),Z2330,Z2330⟩,⟨(R Z3101 u108 108),(R (R Z7483 u16 16) u80 80),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z763,Z4224,Z763,Z763⟩,⟨Z1548,Z5081,Z1548,Z1548⟩,⟨Z2537,Z6715,Z2537,Z2537⟩,⟨Z3257,Z7758,Z3257,Z3257⟩⟩,⟨⟨Z1034,Z4446,Z1034,Z1034⟩,⟨(R Z1787 u36 36),(R Z5376 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2693,(R (R Z6937 u16 16) u80 80),Z2693,Z2693⟩,Z3446⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4724,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2152 74),Z6028,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2932 121),(R (R Z7424 u16 16) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4052,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1496,(R (R Z4849 u8 8) u36 36),Z1496,Z1496⟩,⟨Z2377,Z6496,Z2377,Z2377⟩,⟨Z3155,Z7654,Z3155,Z3155⟩⟩,⟨⟨(R u82 Z916 82),Z4288,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u91 Z1580 91),(R Z5105 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u82 Z2577 82),Z6777,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨(R u56 Z3275 56),Z7783,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u21 Z1105 21),Z4504,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5431,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2753,Z6982,Z2753,Z2753⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4556 u36 36),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u101 Z1897 101),Z5601,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2805 u120 120),(R Z7013 u104 104),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3876,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u91 Z1379 91),(R Z4761 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2229 44),(R (R Z6303 u16 16) u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2954 57),(R (R Z7447 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z660,Z4132,Z660,Z660⟩,⟨Z1517,(R Z4884 u8 8),Z1517,Z1517⟩,⟨Z2427,Z6592,Z2427,Z2427⟩,⟨Z3197,Z7688,Z3197,Z3197⟩⟩,⟨⟨(R u91 Z977 91),Z4352,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,(R Z5155 u36 36),Z1645,Z1645⟩,⟨Z2630,Z6839,Z2630,Z2630⟩,⟨(R Z3312 u120 120),(R Z7812 u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1206,Z4612,Z1206,Z1206⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z5765 u36 36),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u56 Z2862 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u74 Z486 74),(R Z3990 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1396 27),(R Z4793 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2296 37),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z706,Z4180,Z706,Z706⟩,⟨Z1536,Z5029,Z1536,Z1536⟩,⟨Z2449,Z6668,Z2449,Z2449⟩,⟨Z3233,Z7738,Z3233,Z3233⟩⟩,⟨⟨(R u82 Z1019 82),Z4410,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5191,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2660 56),Z6878,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3775,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1241,Z4674,Z1241,Z1241⟩,⟨(R u121 Z2100 121),Z5872,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2878 56),Z7359,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4023 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1429 91),(R Z4819 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,(R (R Z6343 u16 16) u80 80),Z2348,Z2348⟩,⟨(R u57 Z3106 57),(R (R Z7487 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4244,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1552,Z5088,Z1552,Z1552⟩,⟨Z2553,Z6722,Z2553,Z2553⟩,⟨Z3262,Z7763,Z3262,Z3262⟩⟩,⟨⟨(R u21 Z1046 21),Z4464,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1799,Z5383,Z1799,Z1799⟩,⟨(R Z2698 u120 120),(R (R Z6942 u16 16) u80 80),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3463⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3829,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1330 u10 10),Z4732,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2163 74),(R (R Z6044 u16 16) u80 80),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2936 121),(R (R Z7429 u16 16) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u44 Z585 44),Z4072,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1501,(R Z4856 u8 8),Z1501,Z1501⟩,⟨Z2381,(R Z6538 u104 104),Z2381,Z2381⟩,⟨Z3174,Z7658,Z3174,Z3174⟩⟩,⟨⟨(R u82 Z924 82),Z4304,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1590 91),Z5112,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2581,(R (R Z6784 u16 16) u80 80),Z2581,Z2581⟩,⟨Z3280,Z7787,Z3280,Z3280⟩⟩,⟨⟨Z1115,Z4512,Z1115,Z1115⟩,⟨(R (R Z1869 u104 104) u108 108),Z5443,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 Z2764 56),Z6992,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3637,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1181,(R Z4568 u36 36),Z1181,Z1181⟩,⟨(R u101 Z1902 101),Z5661,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2815 56),Z7024,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z3882,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1383 91),(R Z4766 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2236 44),(R (R Z6307 u16 16) u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2974 121),(R (R Z7451 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z669,Z4146,Z669,Z669⟩,⟨Z1524,(R Z4891 u8 8),Z1524,Z1524⟩,⟨Z2432,(R Z6614 u104 104),Z2432,Z2432⟩,⟨Z3201,Z7695,Z3201,Z3201⟩⟩,⟨⟨Z985,Z4364,Z985,Z985⟩,⟨Z1654,Z5164,Z1654,Z1654⟩,⟨Z2642,(R Z6848 u104 104),Z2642,Z2642⟩,⟨Z3317,Z7837,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3692,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1214 56),Z4628,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u37 Z1972 37),(R Z5772 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2866 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z492 74),(R Z3998 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1400 27),(R Z4800 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),(R (R Z6328 u16 16) u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,(R (R Z7475 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z716 74),Z4190,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1540,Z5064,Z1540,Z1540⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6677,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3239,(R Z7743 u104 104),Z3239,Z3239⟩⟩,⟨⟨(R u82 Z1026 82),Z4420,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1752,(R Z5248 u36 36),Z1752,Z1752⟩,⟨Z2676,Z6883,Z2676,Z2676⟩,Z3382⟩⟩,⟨⟨⟨Z173,Z3783,Z173,Z173⟩,⟨(R Z1250 u120 120),Z4686,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2112,(R (R Z5971 u16 16) u80 80),Z2112,Z2112⟩,⟨(R u56 Z2884 56),(R Z7371 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4032 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1455 21),(R (R Z4828 u8 8) u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2354 u38 38),Z6454,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),Z7643,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4260,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1559 27),(R Z5092 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2564 u18 18),Z6727,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨(R u56 Z3266 56),Z7767,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4476 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1813,Z5400,Z1813,Z1813⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6971,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3510⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R Z4741 u8 8) u36 36),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2207,(R Z6072 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R (R Z7433 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨Z1505,(R (R Z4860 u8 8) u36 36),Z1505,Z1505⟩,⟨Z2388,Z6556,Z2388,Z2388⟩,⟨Z3180,(R Z7664 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4320,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u91 Z1597 91),Z5125,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2585 82),(R (R Z6789 u16 16) u80 80),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨(R u56 Z3284 56),Z7791,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z1135,Z4524,Z1135,Z1135⟩,⟨(R u37 Z1882 37),(R Z5454 u36 36),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2778 u38 38),Z6999,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4580 u36 36),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z1937 101),Z5735,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2853 u120 120),Z7028,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z3974 u8 8),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1388 91),(R Z4776 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2246 44),(R (R Z6311 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2978 121),(R (R Z7456 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z680,Z4154,Z680,Z680⟩,⟨Z1528,(R Z4903 u8 8),Z1528,Z1528⟩,⟨(R u44 Z2436 44),(R Z6619 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3205,Z7703,Z3205,Z3205⟩⟩,⟨⟨Z1009,Z4380,Z1009,Z1009⟩,⟨(R Z1658 u80 80),Z5175,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2647,Z6854,Z2647,Z2647⟩,⟨Z3339,Z7842,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3742,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1228,Z4648,Z1228,Z1228⟩,⟨(R u101 Z1996 101),(R Z5786 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2870 56),(R (R Z7305 u16 16) u80 80),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4006 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1404 27),(R Z4805 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),(R (R Z6335 u16 16) u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3093,(R (R Z7479 u16 16) u80 80),Z3093,Z3093⟩⟩,⟨⟨Z737,Z4204,Z737,Z737⟩,⟨Z1544,Z5072,Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z6691,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,(R Z7747 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u82 Z1030 82),(R Z4432 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R Z1762 u66 66),Z5350,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2683,Z6928,Z2683,Z2683⟩,Z3390⟩⟩,⟨⟨⟨Z177,Z3791,Z177,Z177⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4700,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2129 44),(R Z5998 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2925 57),Z7384,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4044 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1483,(R (R Z4839 u8 8) u36 36),Z1483,Z1483⟩,⟨Z2368,Z6460,Z2368,Z2368⟩,⟨(R u121 Z3143 121),Z7649,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u82 Z910 82),(R Z4274 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u27 Z1566 27),Z5099,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2570,(R (R Z6764 u16 16) u80 80),Z2570,Z2570⟩,⟨Z3271,(R Z7773 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u21 Z1098 21),Z4490,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1847,Z5405,Z1847,Z1847⟩,⟨(R u101 Z2734 101),Z6976,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3861,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u74 Z1352 74),(R Z4753 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2217 u108 108),Z6098,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,(R (R Z7438 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z640 u5 5),Z4100,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1509,(R (R Z4865 u8 8) u36 36),Z1509,Z1509⟩,⟨Z2401,Z6561,Z2401,Z2401⟩,⟨Z3186,Z7675,Z3186,Z3186⟩⟩,⟨⟨(R u27 Z941 27),(R Z4330 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,Z5131,Z1628,Z1628⟩,⟨Z2594,Z6819,Z2594,Z2594⟩,⟨Z3296,(R Z7803 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u82 Z1139 82),Z4532,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1889 101),(R Z5468 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,Z7004,Z2797,Z2797⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4548,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u101 Z1894 101),Z5507,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2802 u120 120),(R Z7010 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z298 u66 66),Z3873,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u27 Z1371 27),(R (R Z4758 u8 8) u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2224 44),(R (R Z6236 u16 16) u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2951 57),(R (R Z7443 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z647,Z4126,Z647,Z647⟩,⟨Z1514,(R Z4876 u8 8),Z1514,Z1514⟩,⟨Z2415,Z6580,Z2415,Z2415⟩,⟨Z3194,Z7682,Z3194,Z3194⟩⟩,⟨⟨(R u91 Z970 91),Z4343,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1634,(R Z5149 u36 36),Z1634,Z1634⟩,⟨Z2623,Z6827,Z2623,Z2623⟩,⟨Z3306,(R Z7809 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1202,Z4598,Z1202,Z1202⟩,⟨(R u37 Z1959 37),Z5752,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2858,Z7035,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z443 65),(R Z3984 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),(R Z4788 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4164,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1533,Z5021,Z1533,Z1533⟩,⟨Z2443,Z6661,Z2443,Z2443⟩,⟨Z3210,Z7735,Z3210,Z3210⟩⟩,⟨⟨(R Z1015 u18 18),Z4398,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5181,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2654 56),Z6870,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3359⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3756,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1235,Z4664,Z1235,Z1235⟩,⟨(R u57 Z2074 57),Z5850,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u56 Z2875 56),Z7353,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z4016 u8 8),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1426 91),(R Z4814 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,(R (R Z6340 u16 16) u80 80),Z2341,Z2341⟩,⟨(R Z3102 u108 108),(R (R Z7484 u16 16) u80 80),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z766,Z4227,Z766,Z766⟩,⟨Z1549,Z5082,Z1549,Z1549⟩,⟨Z2541,(R (R Z6716 u16 16) u80 80),Z2541,Z2541⟩,⟨Z3258,Z7759,Z3258,Z3258⟩⟩,⟨⟨Z1035,Z4448,Z1035,Z1035⟩,⟨(R Z1788 u36 36),(R Z5377 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2694 u120 120),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3447⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3826,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4726,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2160,(R (R Z6041 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R (R Z7425 u16 16) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z560,Z4056,Z560,Z560⟩,⟨(R Z1498 u85 85),(R Z4851 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2378,Z6520,Z2378,Z2378⟩,⟨Z3158,Z7655,Z3158,Z3158⟩⟩,⟨⟨(R u82 Z918 82),Z4290,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u91 Z1584 91),Z5106,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2578,(R (R Z6781 u16 16) u80 80),Z2578,Z2578⟩,⟨Z3277,Z7784,Z3277,Z3277⟩⟩,⟨⟨Z1109,Z4506,Z1109,Z1109⟩,⟨(R (R Z1866 u104 104) u108 108),Z5432,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 Z2754 56),Z6983,(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z4560 u36 36),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u101 Z1898 101),Z5606,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R Z7014 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3879,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1380 91),(R Z4762 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2230 44),(R (R Z6304 u16 16) u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2955 57),(R (R Z7448 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z665,Z4136,Z665,Z665⟩,⟨Z1518,(R Z4886 u8 8),Z1518,Z1518⟩,⟨Z2429,Z6596,Z2429,Z2429⟩,⟨Z3198,Z7691,Z3198,Z3198⟩⟩,⟨⟨(R u91 Z979 91),Z4358,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1647,Z5158,Z1647,Z1647⟩,⟨Z2632,(R Z6840 u104 104),Z2632,Z2632⟩,⟨(R Z3314 u120 120),(R Z7813 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 Z1208 56),Z4616,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1969 37),(R Z5768 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2863 56),(R (R Z7297 u16 16) u80 80),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u74 Z488 74),(R Z3992 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1397 27),(R Z4794 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),(R (R Z6325 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z707,Z4182,Z707,Z707⟩,⟨Z1537,Z5033,Z1537,Z1537⟩,⟨(R u44 Z2452 44),Z6673,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3234,Z7739,Z3234,Z3234⟩⟩,⟨⟨Z1021,Z4412,Z1021,Z1021⟩,⟨(R (R Z1734 u36 36) u38 38),Z5192,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2662,Z6879,Z2662,Z2662⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3776,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1244,Z4676,Z1244,Z1244⟩,⟨(R u121 Z2102 121),Z5956,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2879 56),(R Z7362 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4024 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1430 91),(R Z4823 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2350 u38 38),(R (R Z6344 u16 16) u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7488 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4246,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1553,Z5089,Z1553,Z1553⟩,⟨Z2558,(R Z6723 u104 104),Z2558,Z2558⟩,⟨Z3263,Z7764,Z3263,Z3263⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4468,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1801,Z5387,Z1801,Z1801⟩,⟨(R Z2699 u120 120),(R (R Z6943 u16 16) u80 80),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3465⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3830,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4733 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2164 u108 108),Z6064,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7430 u16 16) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4076,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1502,(R Z4857 u8 8),Z1502,Z1502⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨Z3176,(R Z7661 u104 104),Z3176,Z3176⟩⟩,⟨⟨(R u82 Z927 82),Z4308,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u91 Z1591 91),Z5113,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2582 82),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R u56 Z3281 56),Z7788,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u82 Z1132 82),(R Z4514 u36 36),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5444 u36 36),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u56 Z2766 56),(R Z6993 u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1183,(R Z4570 u36 36),Z1183,Z1183⟩,⟨(R u101 Z1903 101),(R Z5667 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2824,Z7025,Z2824,Z2824⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3883,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1384 91),(R Z4767 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2239 44),(R (R Z6308 u16 16) u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2975 121),(R (R Z7452 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z670,Z4148,Z670,Z670⟩,⟨Z1525,(R Z4895 u8 8),Z1525,Z1525⟩,⟨Z2433,(R Z6616 u104 104),Z2433,Z2433⟩,⟨Z3202,Z7696,Z3202,Z3202⟩⟩,⟨⟨Z989,Z4366,Z989,Z989⟩,⟨(R Z1655 u80 80),Z5165,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2644,Z6850,Z2644,Z2644⟩,⟨Z3321,Z7838,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u56 Z1216 56),Z4632,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z5774 u36 36),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u56 Z2867 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4000 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1401 27),(R Z4801 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),(R (R Z6330 u16 16) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3069 44),(R (R Z7476 u16 16) u80 80),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z717,Z4192,Z717,Z717⟩,⟨Z1541,Z5065,Z1541,Z1541⟩,⟨(R (R Z2485 u80 80) u104 104),Z6678,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3240,(R Z7744 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u82 Z1027 82),Z4422,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1759,(R Z5270 u36 36),Z1759,Z1759⟩,⟨Z2677,(R (R Z6917 u16 16) u80 80),Z2677,Z2677⟩,Z3384⟩⟩,⟨⟨⟨Z174,Z3784,Z174,Z174⟩,⟨(R Z1251 u120 120),Z4688,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2117,(R (R Z5972 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u57 Z2915 57),(R Z7372 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4038 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1470,(R Z4831 u8 8),Z1470,Z1470⟩,⟨(R Z2355 u38 38),Z6456,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3137 121),(R Z7644 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4264,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1560 27),Z5093,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2565 u18 18),Z6728,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3268,(R Z7770 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4478,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1814,Z5401,Z1814,Z1814⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6972,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3512⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3858,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1348 82),(R Z4744 u8 8),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2209,Z6077,Z2209,Z2209⟩,⟨(R u121 Z2942 121),(R (R Z7434 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z621,Z4092,Z621,Z621⟩,⟨Z1506,(R (R Z4861 u8 8) u36 36),Z1506,Z1506⟩,⟨Z2389,Z6557,Z2389,Z2389⟩,⟨Z3181,(R Z7665 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4322,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u91 Z1598 91),Z5127,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2586 82),(R (R Z6790 u16 16) u80 80),(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3291,Z7792,Z3291,Z3291⟩⟩,⟨⟨Z1136,Z4526,Z1136,Z1136⟩,⟨(R u37 Z1883 37),Z5462,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2784,Z7000,Z2784,Z2784⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4584 u36 36),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z1938 101),Z5736,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2854 u120 120),Z7031,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z429 u10 10),(R Z3976 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1389 91),(R Z4777 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R (R Z6313 u16 16) u80 80),Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R (R Z7457 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z681,Z4156,Z681,Z681⟩,⟨Z1529,Z4914,Z1529,Z1529⟩,⟨Z2437,(R Z6626 u104 104),Z2437,Z2437⟩,⟨Z3206,Z7719,Z3206,Z3206⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4382 u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5176,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2648 56),Z6855,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3341,Z7846,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3743,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1229,Z4650,Z1229,Z1229⟩,⟨(R u101 Z1998 101),Z5789,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2871 56),(R (R Z7306 u16 16) u80 80),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4008 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1421 91),(R Z4806 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),(R (R Z6336 u16 16) u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3096,(R (R Z7480 u16 16) u80 80),Z3096,Z3096⟩⟩,⟨⟨(R u7 Z739 7),Z4206,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1545,Z5073,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z6696,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3247,Z7755,Z3247,Z3247⟩⟩,⟨⟨(R u82 Z1031 82),Z4436,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z1763 u66 66),(R Z5363 u36 36),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2687,(R (R Z6934 u16 16) u80 80),Z2687,Z2687⟩,Z3403⟩⟩,⟨⟨⟨Z184,Z3810,Z184,Z184⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4704,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2131 44),(R Z6000 u104 104),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2929 57),Z7385,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4046 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1489,(R Z4842 u8 8),Z1489,Z1489⟩,⟨Z2371,Z6472,Z2371,Z2371⟩,⟨(R u121 Z3144 121),Z7650,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u82 Z911 82),(R Z4276 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u27 Z1570 27),Z5100,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2571 82),(R Z6771 u104 104),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨(R u56 Z3272 56),(R Z7774 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u21 Z1099 21),Z4492,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1848,Z5409,Z1848,Z1848⟩,⟨(R u101 Z2738 101),Z6978,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3524⟩⟩,⟨⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4754 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R Z2219 u108 108),Z6100,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7439 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4104,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1510,(R (R Z4866 u8 8) u36 36),Z1510,Z1510⟩,⟨Z2403,Z6562,Z2403,Z2403⟩,⟨Z3187,Z7676,Z3187,Z3187⟩⟩,⟨⟨(R u27 Z945 27),(R Z4332 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1629 u16 16),Z5132,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2600,Z6820,Z2600,Z2600⟩,⟨Z3297,(R Z7804 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u82 Z1140 82),Z4536,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1890 101),(R Z5470 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2798,Z7005,Z2798,Z2798⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1152 21),Z4550,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1895 101),Z5587,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2803 u120 120),(R Z7011 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3874,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u27 Z1377 27),(R Z4759 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2226 44),(R (R Z6301 u16 16) u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2952 57),(R (R Z7444 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z648,Z4128,Z648,Z648⟩,⟨Z1515,(R Z4882 u8 8),Z1515,Z1515⟩,⟨Z2418,Z6584,Z2418,Z2418⟩,⟨Z3195,Z7683,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z971 91),Z4346,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,(R Z5151 u36 36),Z1641,Z1641⟩,⟨Z2626,Z6829,Z2626,Z2626⟩,⟨Z3309,(R Z7810 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1203,Z4600,Z1203,Z1203⟩,⟨(R u37 Z1960 37),(R Z5754 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2860 56),Z7036,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3986 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z4789 u8 8) u36 36),Z1394,Z1394⟩,⟨(R u37 Z2290 37),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4166,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1534,Z5022,Z1534,Z1534⟩,⟨(R u44 Z2446 44),Z6662,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3211,Z7736,Z3211,Z3211⟩⟩,⟨⟨(R u82 Z1016 82),Z4400,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5184,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2656,Z6871,Z2656,Z2656⟩,Z3372⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨Z1238,Z4668,Z1238,Z1238⟩,⟨(R u121 Z2093 121),Z5851,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2876 56),(R Z7354 u104 104),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z4020 u8 8),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1427 91),(R Z4815 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,(R (R Z6341 u16 16) u80 80),Z2342,Z2342⟩,⟨(R Z3103 u108 108),(R (R Z7485 u16 16) u80 80),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4230,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1550,Z5083,Z1550,Z1550⟩,⟨Z2547,Z6719,Z2547,Z2547⟩,⟨Z3259,Z7760,Z3259,Z3259⟩⟩,⟨⟨Z1040,Z4452,Z1040,Z1040⟩,⟨(R Z1789 u36 36),(R Z5379 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2695 u120 120),(R (R Z6940 u16 16) u80 80),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3449⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3827,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4728,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u74 Z2161 74),(R (R Z6042 u16 16) u80 80),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2934 121),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,⟨(R Z1499 u85 85),(R Z4852 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2379,Z6522,Z2379,Z2379⟩,⟨Z3172,Z7656,Z3172,Z3172⟩⟩,⟨⟨(R u82 Z920 82),Z4292,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1585 91),Z5108,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2579,(R (R Z6782 u16 16) u80 80),Z2579,Z2579⟩,⟨(R u56 Z3278 56),Z7785,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z1110,Z4508,Z1110,Z1110⟩,⟨(R Z1867 u104 104),(R Z5433 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2755 56),Z6986,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4564 u36 36),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u101 Z1899 101),(R Z5612 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2811 56),(R Z7015 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z391,Z3880,Z391,Z391⟩,⟨(R u91 Z1381 91),(R Z4763 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2233 44),(R (R Z6305 u16 16) u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2956 57),(R (R Z7449 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z666,Z4140,Z666,Z666⟩,⟨Z1519,(R Z4887 u8 8),Z1519,Z1519⟩,⟨Z2430,(R Z6606 u104 104),Z2430,Z2430⟩,⟨Z3199,Z7693,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z980 91),Z4360,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,Z5159,Z1650,Z1650⟩,⟨Z2639,Z6845,Z2639,Z2639⟩,⟨(R Z3315 u120 120),Z7834,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1210 56),Z4620,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1970 37),(R Z5769 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2864 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u74 Z489 74),(R Z3994 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1398 27),(R Z4796 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),(R (R Z6326 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4184,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1538,Z5039,Z1538,Z1538⟩,⟨Z2464,Z6675,Z2464,Z2464⟩,⟨Z3236,Z7740,Z3236,Z3236⟩⟩,⟨⟨Z1022,Z4416,Z1022,Z1022⟩,⟨(R (R Z1735 u36 36) u38 38),Z5219,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2665 56),Z6881,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3378⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3778,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1248,Z4682,Z1248,Z1248⟩,⟨(R u121 Z2106 121),(R (R Z5969 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2880 56),Z7366,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4026 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1446,(R Z4826 u8 8),Z1446,Z1446⟩,⟨(R Z2351 u38 38),(R (R Z6346 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3118 57),Z7633,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4250,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u27 Z1554 27),Z5090,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2562,Z6725,Z2562,Z2562⟩,⟨Z3264,Z7765,Z3264,Z3264⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4470,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1811,Z5390,Z1811,Z1811⟩,⟨Z2700,(R (R Z6944 u16 16) u80 80),Z2700,Z2700⟩,Z3508⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3835,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 Z1344 82),(R Z4736 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2170,Z6068,Z2170,Z2170⟩,⟨(R u121 Z2939 121),(R (R Z7431 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4080,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1503,(R Z4858 u8 8),Z1503,Z1503⟩,⟨Z2383,Z6552,Z2383,Z2383⟩,⟨Z3178,(R Z7662 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4312,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R u91 Z1592 91),Z5115,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2583 82),(R (R Z6787 u16 16) u80 80),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨(R u56 Z3282 56),Z7789,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R u82 Z1133 82),(R Z4516 u36 36),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u37 Z1879 37),Z5451,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2768 56),Z6997,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4572 u36 36),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1904 101),Z5691,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2849,Z7026,Z2849,Z2849⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z3884,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1385 91),(R Z4768 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2242 44),(R (R Z6309 u16 16) u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2976 121),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z671,(R Z4150 u36 36),Z671,Z671⟩,⟨Z1526,(R Z4901 u8 8),Z1526,Z1526⟩,⟨Z2434,(R Z6617 u104 104),Z2434,Z2434⟩,⟨Z3203,Z7699,Z3203,Z3203⟩⟩,⟨⟨Z995,Z4368,Z995,Z995⟩,⟨(R Z1656 u80 80),Z5169,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2645,Z6852,Z2645,Z2645⟩,⟨Z3322,Z7839,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3726,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1219 56),Z4640,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5776 u36 36),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u56 Z2868 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z497 74),(R Z4002 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1402 27),(R Z4802 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),(R (R Z6333 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,(R (R Z7477 u16 16) u80 80),Z3074,Z3074⟩⟩,⟨⟨(R Z721 u80 80),Z4194,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1542,Z5066,Z1542,Z1542⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6684,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3241,(R Z7745 u104 104),Z3241,Z3241⟩⟩,⟨⟨(R u82 Z1028 82),Z4424,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1760 u66 66),(R Z5317 u36 36),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2681,Z6923,Z2681,Z2681⟩,Z3385⟩⟩,⟨⟨⟨Z175,Z3786,Z175,Z175⟩,⟨(R Z1252 u120 120),Z4690,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u44 Z2119 44),Z5984,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2916 57),(R Z7374 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4040 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1476,(R Z4836 u8 8),Z1476,Z1476⟩,⟨Z2361,Z6457,Z2361,Z2361⟩,⟨(R u121 Z3138 121),Z7647,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4268,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u27 Z1564 27),Z5096,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2567 u18 18),Z6729,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R u56 Z3269 56),(R Z7771 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z1095,Z4484,Z1095,Z1095⟩,⟨Z1815,Z5402,Z1815,Z1815⟩,⟨(R u101 Z2729 101),Z6973,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3515⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3859,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4751 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2211,Z6079,Z2211,Z2211⟩,⟨(R u121 Z2944 121),(R (R Z7435 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z628,Z4096,Z628,Z628⟩,⟨Z1507,(R (R Z4862 u8 8) u36 36),Z1507,Z1507⟩,⟨Z2392,Z6558,Z2392,Z2392⟩,⟨Z3182,Z7673,Z3182,Z3182⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4324,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1606,(R Z5128 u36 36),Z1606,Z1606⟩,⟨(R u82 Z2587 82),(R (R Z6791 u16 16) u80 80),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3293,Z7793,Z3293,Z3293⟩⟩,⟨⟨Z1137,Z4528,Z1137,Z1137⟩,⟨(R u37 Z1885 37),(R Z5466 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,(R Z7001 u104 104),Z2788,Z2788⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1199 u71 71),(R Z4588 u36 36),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1939 101),Z5737,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2855 u120 120),Z7032,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3978 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1390 91),(R Z4783 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z6314 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),(R (R Z7458 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z691,Z4158,Z691,Z691⟩,⟨Z1530,(R Z5013 u36 36),Z1530,Z1530⟩,⟨Z2438,(R Z6628 u104 104),Z2438,Z2438⟩,⟨Z3207,Z7721,Z3207,Z3207⟩⟩,⟨⟨(R Z1012 u18 18),(R Z4384 u36 36),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5177,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,(R Z6857 u104 104),Z2649,Z2649⟩,⟨Z3351,Z7848,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1230,Z4652,Z1230,Z1230⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5793,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2872 56),Z7339,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z4010 u8 8) u36 36),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1423 91),(R Z4810 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,(R (R Z6337 u16 16) u80 80),Z2325,Z2325⟩,⟨(R Z3099 u108 108),(R (R Z7481 u16 16) u80 80),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z740,Z4210,Z740,Z740⟩,⟨Z1546,(R Z5078 u36 36),Z1546,Z1546⟩,⟨(R u121 Z2525 121),Z6700,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3251,Z7756,Z3251,Z3251⟩⟩,⟨⟨Z1032,Z4440,Z1032,Z1032⟩,⟨Z1765,Z5366,Z1765,Z1765⟩,⟨Z2688,(R (R Z6935 u16 16) u80 80),Z2688,Z2688⟩,Z3441⟩⟩,⟨⟨⟨Z185,Z3813,Z185,Z185⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4708,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2148,Z6020,Z2148,Z2148⟩,⟨(R u121 Z2930 121),Z7394,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4048 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1494 u85 85),(R Z4846 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2374,Z6488,Z2374,Z2374⟩,⟨(R u121 Z3149 121),Z7651,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u82 Z913 82),Z4280,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u27 Z1571 27),Z5101,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,Z6774,Z2573,Z2573⟩,⟨(R u56 Z3273 56),(R Z7775 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u21 Z1103 21),Z4496,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1854,Z5415,Z1854,Z1854⟩,⟨(R u101 Z2740 101),Z6979,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3525⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3864,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u27 Z1363 27),(R Z4755 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2220 u108 108),(R (R Z6233 u16 16) u80 80),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z7440 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4112,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1511,(R (R Z4867 u8 8) u36 36),Z1511,Z1511⟩,⟨Z2406,Z6564,Z2406,Z2406⟩,⟨Z3188,Z7678,Z3188,Z3188⟩⟩,⟨⟨(R u27 Z954 27),Z4334,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1630 u16 16),Z5135,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2615,Z6823,Z2615,Z2615⟩,⟨Z3300,(R Z7805 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z1141,Z4542,Z1141,Z1141⟩,⟨(R u101 Z1891 101),Z5491,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2799,Z7006,Z2799,Z2799⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39952 ok39952)
