import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s41114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391779) (lf 1062970466929311836) (lf 57349)) (node (lf 8412490009117514285188) (lf 954870336271843392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808193998979228) (lf 9298275991627431346204) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307497435301) (lf 103363488743436) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 927828394321764486) (lf 3342673) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130304812916909) (lf 1008892088102420508) (lf 130304812916909) (lf 130304812916909)) (node (lf 1468229559387799624) (lf 1135039059573309492) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 9298240007368016167116) (lf 15838576720) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2214830107) (lf 3539325) (lf 2214830107) (lf 2214830107)) (node (lf 8855234388183685070992) (lf 1117018061578109028) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510330785989) (lf 15973376110) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114405) (lf 693632416530776078) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342749209) (lf 1026927928028200990) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 8486258964412544385052) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 87968916832288) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139544861982818492) (lf 7231916398394055458848) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 31339370061861) (lf 1135017070347386952) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819325087) (lf 9150593953745941037086) (lf 12819325087) (lf 12819325087)) (node (lf 16711999689) (lf 130851414065166) (lf 16711999689) (lf 16711999689))) (node (node (lf 679955) (lf 3277149) (lf 679955) (lf 679955)) (node (lf 11142328850567662002214) (lf 131952670801960) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695939) (lf 9372081006510169096264) (lf 1695939) (lf 1695939)) (node (lf 140203907735759) (lf 6051225687487578062860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 4093878285) (lf 109964250185800) (lf 4093878285) (lf 4093878285)) (node (lf 4094074917) (lf 8412426949922274918424) (lf 4094074917) (lf 4094074917)) (node (lf 15101255833) (lf 1071955127001006092) (lf 15101255833) (lf 15101255833)) (node (lf 2023655) (lf 8781442890692871716878) (lf 2023655) (lf 2023655))) (node (node (lf 88521223381137) (lf 131954482937896) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738222026797) (lf 8412499009715336232988) (lf 35738222026797) (lf 35738222026797)) (node (lf 17114456223) (lf 990882084149420068) (lf 17114456223) (lf 17114456223)) (node (lf 70926889394241) (lf 6936768495413189017636) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 122887) (lf 3473723) (lf 122887) (lf 122887)) (node (lf 12550774947) (lf 1035951072684589152) (lf 12550774947) (lf 12550774947)) (node (lf 96718788228421268019740704) (lf 6862999537914772619308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1117024664419893416) (lf 10738073632) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 2080579607) (lf 3539303) (lf 2080579607) (lf 2080579607)) (node (lf 8781505959783715618958) (lf 900818891184865332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 12013748250) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 7231862344203410636812) (lf 1007715) (lf 1007715))) (node (node (lf 990879889489084556) (lf 900827138058944536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1515671) (lf 7896044216647034552344) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227672) (lf 135799216144398) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114833147) (lf 6936696432321592819738) (lf 17114833147) (lf 17114833147))) (node (node (lf 2617548835) (lf 878300895061114926) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810909) (lf 7379535384781250838556) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101304993) (lf 990895278289027123) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 90168544067620) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112710479126669) (lf 3260741) (lf 112710479126669) (lf 112710479126669)) (node (lf 59927477723149) (lf 139654084452478) (lf 59927477723149) (lf 59927477723149)) (node (lf 1613893) (lf 8412553062806469427246) (lf 1613893) (lf 1613893)) (node (lf 2056427) (lf 120958090969136) (lf 2056427) (lf 2056427))) (node (node (lf 50029859676187) (lf 3539315) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030849705) (lf 131954818285640) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107586579) (lf 13154803780) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 8707745985290935238668) (lf 1859795) (lf 1859795))) (node (node (lf 88521357582479) (lf 900827138327379996) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639541) (lf 6346391615862070296604) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 98416626106394) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 8117450182627737239578) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528088969221) (lf 1008913530995081268) (lf 55528088969221) (lf 55528088969221)) (node (lf 139100906021021) (lf 9298113862040845713436) (lf 139100906021021) (lf 139100906021021)) (node (lf 13134604253569890156580) (lf 8590590003) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424537) (lf 882808889648119868) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3375401) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 4362592287) (lf 6862945487022662680606) (lf 4362592287) (lf 4362592287)) (node (lf 7449927779) (lf 129751768203276) (lf 7449927779) (lf 7449927779))) (node (node (lf 88520417992845) (lf 3539285) (lf 88520417992845) (lf 88520417992845)) (node (lf 130303739076749) (lf 1116978479159509020) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 1080989267377553466) (lf 1646665) (lf 1646665)) (node (lf 9298226494919463764140) (lf 130856648556636) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946378253) (lf 3539327) (lf 1946378253) (lf 1946378253)) (node (lf 1466419) (lf 6198808653873847435288) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 806222408020246540) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 720654011073822734) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293661) (lf 1144021518340046878) (lf 53330676293661) (lf 53330676293661)) (node (lf 11585104750433446281242) (lf 6862963500321660567580) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8265136760400524181660) (lf 1071955128343183392) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 14093889002893577470014) (lf 882793493264105504) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 2483134469) (lf 3473717) (lf 2483134469) (lf 2483134469)) (node (lf 1333096279248805926) (lf 1026937276360065108) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 17114325151) (lf 6641611585233067819048) (lf 17114325151) (lf 17114325151)) (node (lf 16175112361) (lf 96767358402586) (lf 16175112361) (lf 16175112361))) (node (node (lf 945853788618670227) (lf 3440993) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702671) (lf 837764098355052588) (lf 11879702671) (lf 11879702671)) (node (lf 1925315) (lf 9150621013826612281444) (lf 1925315) (lf 1925315)) (node (lf 9372026984762366017742) (lf 693631313797922828) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 85837127663781805736280076) (lf 126456924602470) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 134702859460773) (lf 6862945483724127797272) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239497) (lf 806232303759261710) (lf 15101239497) (lf 15101239497)) (node (lf 13872528070710259515448) (lf 882783597659455502) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 123705863938193) (lf 878297596391964716) (lf 123705863938193) (lf 123705863938193)) (node (lf 33539064504349) (lf 9371729701549977747484) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144037465285836958) (lf 846773490995847216) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3162371) (lf 8707655926492527198244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 91269532598407) (lf 3277117) (lf 91269532598407) (lf 91269532598407)) (node (lf 128655344107682) (lf 1144037463741677664) (lf 128655344107682) (lf 128655344107682)) (node (lf 106115557171361) (lf 9297969755648862617644) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742819) (lf 10738466848) (lf 7315742819) (lf 7315742819))) (node (node (lf 10671562903) (lf 3260781) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 1135006071808557108) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 16577200160) (lf 7449731087) (lf 7449731087)) (node (lf 111830139851395718072385586) (lf 8781388846397831544844) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302559) (lf 1035935126880305176) (lf 1302559) (lf 1302559)) (node (lf 1466519) (lf 9150422813661565763608) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 1112519959374577678) (lf 1794139) (lf 1794139)) (node (lf 17114816747) (lf 6493992588950267789338) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351843) (lf 1008913530592428078) (lf 1351843) (lf 1351843)) (node (lf 95509714830349899919687708) (lf 8412553052910864777244) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8634112179769926238370) (lf 107764152664132) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244303) (lf 1062939680603734052) (lf 3244303) (lf 3244303)))) (node (node (node (lf 918828891648401540) (lf 3227975) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686285) (lf 864774701003046936) (lf 11879686285) (lf 11879686285)) (node (lf 1459221259681832964) (lf 8486529190285791756334) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 68726792429613) (lf 107764756545596) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85232590957989897477251082) (lf 3424633) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751766697) (lf 1026937272937513044) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569875) (lf 1466448) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 1062926485121794060) (lf 2007157) (lf 2007157))) (node (node (lf 12819112095) (lf 1026927927893983260) (lf 12819112095) (lf 12819112095)) (node (lf 3825541145) (lf 8264852999531353325596) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 1071955127940530202) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 990876586591518746) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274378863047984037892) (lf 1116999922052169780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557073053) (lf 1080987066340999196) (lf 106115557073053) (lf 106115557073053)) (node (lf 15369789605) (lf 1112518865097424988) (lf 15369789605) (lf 15369789605)) (node (lf 3195163) (lf 8707854102468317904964) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204357) (lf 3522857) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 1144021520621748288) (lf 11342766243) (lf 11342766243)) (node (lf 8523341883) (lf 7084360459103108497438) (lf 8523341883) (lf 8523341883)) (node (lf 16040911015) (lf 87970459942926) (lf 16040911015) (lf 16040911015))) (node (node (lf 87970662170764) (lf 3473751) (lf 87970662170764) (lf 87970662170764)) (node (lf 26941189316623) (lf 774706006990356510) (lf 26941189316623) (lf 26941189316623)) (node (lf 876623) (lf 1080987068756918336) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 15972958318) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129237069837) (lf 107212853870620) (lf 51129237069837) (lf 51129237069837)) (node (lf 417811) (lf 7895909108658213191704) (lf 417811) (lf 417811)) (node (lf 1761491) (lf 1112479277309526028) (lf 1761491) (lf 1761491)) (node (lf 16443416757) (lf 738668409583337486) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756967207516225564) (lf 878304193193394216) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845873339) (lf 8412490002516081475612) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976408625308) (lf 846766893926080548) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023841401) (lf 882793496485330976) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 11879653543) (lf 1135023667417153620) (lf 11879653543) (lf 11879653543)) (node (lf 35738222010417) (lf 8486313014205142695976) (lf 35738222010417) (lf 35738222010417)) (node (lf 16712081609) (lf 120956614574106) (lf 16712081609) (lf 16712081609))) (node (node (lf 5704687641) (lf 3424613) (lf 5704687641) (lf 5704687641)) (node (lf 131403519221903) (lf 1008900884195442732) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480325) (lf 9395658764) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762097385646) (lf 6936696424625011425292) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 103914386186381) (lf 139651064135806) (lf 103914386186381) (lf 103914386186381)) (node (lf 1098979476296319140) (lf 6862972505321892069400) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14295834777) (lf 1112485874513608718) (lf 14295834777) (lf 14295834777)) (node (lf 2039993) (lf 990869989521752078) (lf 2039993) (lf 2039993))) (node (node (lf 123708011454617) (lf 900827139401121836) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860061) (lf 7896017197248293535772) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 990888681219186736) (lf 70925010313297) (lf 70925010313297)) (node (lf 3326211) (lf 8781496945983028166692) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1135032463510175844) (lf 26941055082509) (lf 26941055082509)) (node (lf 869299194305118384) (lf 9371810775139363586092) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040960235) (lf 11006509092) (lf 16040960235) (lf 16040960235))) (node (node (lf 2214797335) (lf 3211631) (lf 2214797335) (lf 2214797335)) (node (lf 1369129474381430828) (lf 1116994971833925690) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791076936) (lf 16577232932) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007251) (lf 792710505600253964) (lf 2007251) (lf 2007251))) (node (node (lf 17044242358287) (lf 1144021517937393688) (lf 17044242358287) (lf 17044242358287)) (node (lf 1368215) (lf 8412679151501408124952) (lf 1368215) (lf 1368215)) (node (lf 12765696388745191374874) (lf 806232304564568090) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9372081034554964132026) (lf 792718202181648410) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1351717) (lf 1116999921649516590) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 9371783744745506291740) (lf 106115557187765) (lf 106115557187765)) (node (lf 55531981545509) (lf 135802840416324) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178773) (lf 8117450194722365145136) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9961593097067773902854) (lf 3260747) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906218149) (lf 774704907478728732) (lf 15906218149) (lf 15906218149)) (node (lf 8412670172896167502018) (lf 8412553066105004310580) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13429788191944845590572) (lf 130854501072956) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 120409073885339) (lf 3539321) (lf 120409073885339) (lf 120409073885339)) (node (lf 132504104607917) (lf 1117010364996714582) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241820755) (lf 14765416540) (lf 6241820755) (lf 6241820755)) (node (lf 8121131061) (lf 990868892426141708) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671579279) (lf 1135014318951071772) (lf 10671579279) (lf 10671579279)) (node (lf 12416622761) (lf 9297870667660967264284) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 1112479278651703328) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 8707854079378573721626) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125906229436579) (lf 900827140340645946) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905971885) (lf 8486529180390187106332) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443613413) (lf 135804451029084) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 1062957272789778500) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 1026930679290298440) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 9150395795362336374814) (lf 12953575599) (lf 12953575599)) (node (lf 15504023721) (lf 107761669537806) (lf 15504023721) (lf 15504023721))) (node (node (lf 96767761850508) (lf 3490139) (lf 96767761850508) (lf 96767761850508)) (node (lf 61026184060943) (lf 1134993977180651550) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695949) (lf 9371909869724328706120) (lf 1695949) (lf 1695949)) (node (lf 13503584176538181550126) (lf 8117206980551277395980) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6241394717) (lf 107214061830190) (lf 6241394717) (lf 6241394717)) (node (lf 1466515) (lf 9297861658262689251352) (lf 1466515) (lf 1466515)) (node (lf 16711868629) (lf 98415686582284) (lf 16711868629) (lf 16711868629)) (node (lf 974951) (lf 7231916388498450808846) (lf 974951) (lf 974951))) (node (node (lf 106113677910169) (lf 963877533915988008) (lf 106113677910169) (lf 106113677910169)) (node (lf 16845856923) (lf 6862972507520915324956) (lf 16845856923) (lf 16845856923)) (node (lf 17114603679) (lf 1112496871106445348) (lf 17114603679) (lf 17114603679)) (node (lf 70927023808577) (lf 87969520812064) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 107763146522757) (lf 3522871) (lf 107763146522757) (lf 107763146522757)) (node (lf 12416589993) (lf 131955758227542) (lf 12416589993) (lf 12416589993)) (node (lf 70922862567457) (lf 8486511172588747358248) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117024664420122824) (lf 90170691190816) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10182981059645553180690) (lf 3408231) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 16040583343) (lf 1135001673762045996) (lf 16040583343) (lf 16040583343)) (node (lf 15906480269) (lf 9529876494) (lf 15906480269) (lf 15906480269)) (node (lf 16175194289) (lf 8707583855704349605900) (lf 16175194289) (lf 16175194289))) (node (node (lf 121506840682637) (lf 878297595049787416) (lf 121506840682637) (lf 121506840682637)) (node (lf 93696104730989123072213014) (lf 8486313005409049673752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950489) (lf 882803942785318926) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 8707854072781503954958) (lf 8389615675) (lf 8389615675))) (node (node (lf 8265006124671624773776) (lf 131954482970668) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221912093) (lf 1080962877084827676) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337444088905760) (lf 882808885621522483) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3178765) (lf 8781532974780047196196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9887652997285959254020) (lf 3547567) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416781) (lf 1135033563021803622) (lf 59926672416781) (lf 59926672416781)) (node (lf 869298094524989600) (lf 9298167914032467279916) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040943843) (lf 11006902308) (lf 16040943843) (lf 16040943843))) (node (node (lf 12416458905) (lf 3359091) (lf 12416458905) (lf 12416458905)) (node (lf 97318524526737) (lf 1116998270368809024) (lf 97318524526737) (lf 97318524526737)) (node (lf 184724396580936) (lf 12616958003) (lf 184724396580936) (lf 184724396580936)) (node (lf 2023603) (lf 7231970430594467725324) (lf 2023603) (lf 2023603))) (node (node (lf 88521357615255) (lf 878297595318222876) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515577) (lf 8486529178191163850776) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 846775146571595802) (lf 14832853147) (lf 14832853147)) (node (lf 70926889558125) (lf 7231970438291049119770) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 55528894275619) (lf 878307492533633076) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399665309) (lf 8265096193911231774748) (lf 103916399665309) (lf 103916399665309)) (node (lf 64328208785445) (lf 129749620490291) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293461) (lf 8707854091473201627184) (lf 3293461) (lf 3293461)))) (node (node (node (lf 96216999387271) (lf 3211601) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915728511141) (lf 864776900026302492) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172895966150788) (lf 9371846808334429126708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507057823917) (lf 129755526299716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 981886983952629915) (lf 3391869) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 132503030800529) (lf 131956428898400) (lf 132503030800529) (lf 132503030800529)) (node (lf 7852433477) (lf 15839158380) (lf 7852433477) (lf 7852433477)) (node (lf 7852564565) (lf 6493947546356924235790) (lf 7852564565) (lf 7852564565))) (node (node (lf 7010483411371519295630) (lf 878304192522305566) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526425) (lf 6862945485923151052828) (lf 12953526425) (lf 12953526425)) (node (lf 12839492372788973043740) (lf 882803943993278496) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139548161054703804) (lf 7231862355198526914592) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125906229502117) (lf 1116999922454822970) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298023808194401697964) (lf 9371972895929856196636) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443547813) (lf 84671790792716) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 120954869743696) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 1071977666184069212) (lf 155653)) (node (lf 8412526037914533249156) (lf 963877535526600768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 9372062967922403770396) (lf 1564735) (lf 1564735)) (node (lf 134705543946405) (lf 107761535320076) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 927837190414786694) (lf 3375445) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 130304007577741) (lf 1026906486611935260) (lf 130304007577741) (lf 130304007577741)) (node (lf 1468220762757857286) (lf 9298276004821570879540) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 9298240007368016167084) (lf 15972810832) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 18143888236557) (lf 3359103) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855301943827497320592) (lf 1135032460087623780) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832804037) (lf 16577839214) (lf 14832804037) (lf 14832804037)) (node (lf 16712114389) (lf 6051252710184853962766) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528793625) (lf 131954482855966) (lf 53328528793625) (lf 53328528793625)) (node (lf 11584834534455804051482) (lf 9150341751067296202780) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103053717661) (lf 135800424103968) (lf 139103053717661) (lf 139103053717661)) (node (lf 2089087) (lf 792721500716531744) (lf 2089087) (lf 2089087)))) (node (node (node (lf 873787397950718084) (lf 3326257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724719606218145828) (lf 1144024269602144328) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 17114325179) (lf 8486529181489698734110) (lf 17114325179) (lf 17114325179)) (node (lf 16711999657) (lf 9530507278) (lf 16711999657) (lf 16711999657))) (node (node (lf 1812127763) (lf 3293533) (lf 1812127763) (lf 1812127763)) (node (lf 11142328850567594819598) (lf 1134999474738790440) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1794255) (lf 1080987070233313366) (lf 1794255) (lf 1794255)) (node (lf 140203907735727) (lf 6493947545257412608012) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6241361933) (lf 116561319952468) (lf 6241361933) (lf 6241361933)) (node (lf 93091568025198314593337380) (lf 9150296712871999160344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711868617) (lf 98415686975500) (lf 16711868617) (lf 16711868617)) (node (lf 2023639) (lf 7231970431693979353102) (lf 2023639) (lf 2023639))) (node (node (lf 106113677893785) (lf 1116999921246863400) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026781) (lf 8486285986010308657180) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144037465285902542) (lf 1112518861339328548) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 70926620958785) (lf 7231916400593078714404) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 188423) (lf 3506491) (lf 188423) (lf 188423)) (node (lf 102266259734690) (lf 131956429316192) (lf 102266259734690) (lf 102266259734690)) (node (lf 106115691421857) (lf 7084360466799689891884) (lf 106115691421857) (lf 106115691421857)) (node (lf 1117024664285675688) (lf 120957017227296) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 5838675991) (lf 3178861) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 1035926880006225972) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 16577151002) (lf 5436465167) (lf 5436465167)) (node (lf 1007699) (lf 738667310071709708) (lf 1007699) (lf 1007699))) (node (node (lf 990895282853224602) (lf 954870333587488792) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2023609) (lf 8264979098121896673304) (lf 2023609) (lf 2023609)) (node (lf 1117010369560772760) (lf 990869989521514510) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980599019) (lf 7231844337501482516506) (lf 16980599019) (lf 16980599019))) (node (node (lf 6644080675) (lf 878307492130979886) (lf 6644080675) (lf 6644080675)) (node (lf 68723570745373) (lf 7822257242551085383708) (lf 68723570745373) (lf 68723570745373)) (node (lf 6913040483) (lf 990895284127760444) (lf 6913040483) (lf 6913040483)) (node (lf 3326221) (lf 8707854084876131860516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 112711552868493) (lf 3293509) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068316686594672459788) (lf 1135043458626453624) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 55531042054213) (lf 9150422825756193669166) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 129754184122416) (lf 1941613) (lf 1941613))) (node (node (lf 50031738740763) (lf 3252619) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783057) (lf 1135017066924834888) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698586323) (lf 13154312260) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 8781532961585907662860) (lf 1859763) (lf 1859763))) (node (node (lf 10805829783) (lf 954870333855924252) (lf 10805829783) (lf 10805829783)) (node (lf 4362543145) (lf 6420178592157042720796) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 135800021450778) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 8707745992987516633114) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 55528894341157) (lf 1026927929504596020) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138605) (lf 9150548916650155622428) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604257418382180388) (lf 12013535312) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473689) (lf 990899676335702084) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 286739) (lf 3408169) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 131954483134528) (lf 3154452519) (lf 3154452519)) (node (lf 8523358271) (lf 8486258965512056012830) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 130851279847436) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015053) (lf 3359063) (lf 97316511015053) (lf 97316511015053)) (node (lf 130304812884109) (lf 1134992877669023772) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436416069) (lf 9150611983537613340730) (lf 5436416069) (lf 5436416069)) (node (lf 9298240007367613317292) (lf 14764998748) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 4093878299) (lf 3211649) (lf 4093878299) (lf 4093878299)) (node (lf 434227) (lf 6346382606463792283672) (lf 434227) (lf 434227)) (node (lf 1098999269653364932) (lf 806229005090111500) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549813) (lf 720654014295048206) (lf 16980549813) (lf 16980549813))) (node (node (lf 53330676293657) (lf 878296496611885096) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819341499) (lf 7084324429206577840156) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811344028) (lf 87969520574496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17114816751) (lf 8117450185926272122912) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 4630618117) (lf 4630618117)) (node (lf 1333096279248805924) (lf 1035944475614822484) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1581121) (lf 6862972514117985091624) (lf 1581121) (lf 1581121)) (node (lf 16711983305) (lf 103364428267546) (lf 16711983305) (lf 16711983305))) (node (node (lf 5704491027) (lf 3514795) (lf 5704491027) (lf 5704491027)) (node (lf 16040468655) (lf 864785696119324716) (lf 16040468655) (lf 16040468655)) (node (lf 1925339) (lf 1135039062794535012) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017710) (lf 8117261023746805940236) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88521223397517) (lf 16107724944) (lf 88521223397517) (lf 88521223397517)) (node (lf 846777897163571364) (lf 8264898033328603856920) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711950549) (lf 806234502782550030) (lf 16711950549) (lf 16711950549)) (node (lf 1693419988264583224) (lf 8117450176030667472910) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 123708011454621) (lf 878300894926897196) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860085) (lf 6862999529118679597084) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465017401502) (lf 882803945067020336) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3195139) (lf 8781442902787499622436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106507) (lf 3309885) (lf 106507) (lf 106507)) (node (lf 128655344124066) (lf 1035953271707844708) (lf 128655344124066) (lf 128655344124066)) (node (lf 106115557105825) (lf 7084387488397454164012) (lf 106115557105825) (lf 106115557105825)) (node (lf 8255283307) (lf 96768029491236) (lf 8255283307) (lf 8255283307))) (node (node (lf 14429659287) (lf 3309933) (lf 14429659287) (lf 14429659287)) (node (lf 35737416605737) (lf 864793392700719162) (lf 35737416605737) (lf 35737416605737)) (node (lf 1958095) (lf 11006271524) (lf 1958095) (lf 1958095)) (node (lf 2023669) (lf 738667313292935180) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454295) (lf 131954482806808) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564839) (lf 9297996766251510611992) (lf 1564839) (lf 1564839)) (node (lf 6241869907) (lf 98415821193230) (lf 6241869907) (lf 6241869907)) (node (lf 17114816731) (lf 7231862351899992031258) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235063971) (lf 1026927929101942830) (lf 15235063971) (lf 15235063971)) (node (lf 95509714830349899919622172) (lf 8486340029205837201436) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1876069) (lf 1062957276212330564) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 7231970450385677025328) (lf 3260687) (lf 3260687)))) (node (node (node (lf 918828892453732493) (lf 3162443) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906250925) (lf 1134990678645768216) (lf 15906250925) (lf 15906250925)) (node (lf 1459221260487139332) (lf 9298194936729743179822) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1639378441399517284) (lf 12617121852) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 85232590957988797898440714) (lf 3449251) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97318390276241) (lf 1117009265485086804) (lf 97318390276241) (lf 97318390276241)) (node (lf 8043744303020015894674) (lf 974928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 76974404534284) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421577519247) (lf 1035935127148740636) (lf 87421577519247) (lf 87421577519247)) (node (lf 8120639529) (lf 8412426952121298173980) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 1112519960179884058) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 1062934181703188506) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414891845003001860) (lf 1135014320561684532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139101174472877) (lf 9150593952646429409308) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681093) (lf 1071977669606621276) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244315) (lf 8781641078763290329156) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 954873085252239432) (lf 11745435815) (lf 11745435815)) (node (lf 4228243487) (lf 8264952079822667284510) (lf 4228243487) (lf 4228243487)) (node (lf 1108016365720846502) (lf 90169483231246) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 96766755192972) (lf 3490135) (lf 96766755192972) (lf 96766755192972)) (node (lf 61026184060967) (lf 1008893187614048286) (lf 61026184060967) (lf 61026184060967)) (node (lf 647179) (lf 1135039060378615872) (lf 647179) (lf 647179)) (node (lf 13503584176538450182222) (lf 6051171644292049518604) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 51131384569883) (lf 107212988088350) (lf 51131384569883) (lf 51131384569883)) (node (lf 1482931) (lf 8412417942723020161048) (lf 1482931) (lf 1482931)) (node (lf 1761431) (lf 846775145632071692) (lf 1761431) (lf 1761431)) (node (lf 9298276040562678857908) (lf 8117306060842591354894) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10625756967207516209176) (lf 878307491728326696) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 138001394393243) (lf 9150359765465805717532) (lf 138001394393243) (lf 138001394393243)) (node (lf 17114603739) (lf 846775147242684452) (lf 17114603739) (lf 17114603739)) (node (lf 70927023841377) (lf 990879885126402080) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222821) (lf 1144030866671910996) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738222010401) (lf 9150395800859894513704) (lf 35738222010401) (lf 35738222010401)) (node (lf 16712081577) (lf 129752707727386) (lf 16712081577) (lf 16712081577))) (node (node (lf 5704687645) (lf 3457381) (lf 5704687645) (lf 5704687645)) (node (lf 11745419407) (lf 1026915282704957484) (lf 11745419407) (lf 11745419407)) (node (lf 13758931085) (lf 12013633548) (lf 13758931085) (lf 13758931085)) (node (lf 9372022478413690945710) (lf 7231844329804901122060) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121506572230797) (lf 878287699444989976) (lf 121506572230797) (lf 121506572230797)) (node (lf 1098981675319574692) (lf 6862999526919656341528) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711852185) (lf 846754799298174990) (lf 16711852185) (lf 16711852185)) (node (lf 2056315) (lf 1062927584633421838) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454609) (lf 954870334929666092) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738221977645) (lf 8264952078723155656732) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555735073) (lf 1112510066051481648) (lf 53332555735073) (lf 53332555735073)) (node (lf 3514795) (lf 882795692287361060) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1206980094170578948) (lf 3408193) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59926672416805) (lf 1144039662764933220) (lf 59926672416805) (lf 59926672416805)) (node (lf 869299194305118368) (lf 9371846803936382615596) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906726115) (lf 120957285662756) (lf 15906726115) (lf 15906726115))) (node (node (lf 3825475609) (lf 3285391) (lf 3825475609) (lf 3825475609)) (node (lf 1369129474381430824) (lf 1135009370343440442) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1513262256791076936) (lf 11811577904) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007219) (lf 8117360102938608271372) (lf 2007219) (lf 2007219))) (node (node (lf 34636696870927) (lf 878288799225069596) (lf 34636696870927) (lf 34636696870927)) (node (lf 2023591) (lf 8486511163792654336024) (lf 2023591) (lf 2023591)) (node (lf 1810651) (lf 738675004706947098) (lf 1810651) (lf 1810651)) (node (lf 2072701) (lf 8117360110635189665818) (lf 2072701) (lf 2072701))) (node (node (lf 29139809902627) (lf 1135014320159031342) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187757) (lf 1080969474154692636) (lf 106115557187757) (lf 106115557187757)) (node (lf 64328745918533) (lf 120952453726259) (lf 64328745918533) (lf 64328745918533)) (node (lf 3195157) (lf 8707746005082144538672) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9961593105863866925062) (lf 3293515) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12684992653) (lf 783712106733486108) (lf 12684992653) (lf 12684992653)) (node (lf 7822338331541218279556) (lf 8486340042399976734772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1639378441399468076) (lf 12617515068) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (node (lf 132503030833297) (lf 1135024763506229334) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933445) (lf 14764925020) (lf 5704933445) (lf 5704933445)) (node (lf 8389566565) (lf 8781713105571002810380) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819095707) (lf 1144021518205829148) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 6346436651858344083484) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861204) (lf 792721498770374688) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664395965) (lf 990876589007536154) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 99517413531813) (lf 954870335869190202) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100905971869) (lf 1080989265364287516) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906676933) (lf 1071986465699643500) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 1071964472044535876) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1035937878545055816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575583) (lf 9297969747952281223198) (lf 12953575583) (lf 12953575583)) (node (lf 16712081639) (lf 9530114062) (lf 16712081639) (lf 16712081639))) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 864783497096069160) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679555) (lf 9371972920119112007752) (lf 1679555) (lf 1679555)) (node (lf 140203907735787) (lf 8707502790911056789516) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 33537319477261) (lf 107214464483380) (lf 33537319477261) (lf 33537319477261)) (node (lf 1482805) (lf 6198817661073102192664) (lf 1482805) (lf 1482805)) (node (lf 14430150809) (lf 76973800554508) (lf 14430150809) (lf 14430150809)) (node (lf 974935) (lf 792711605111881742) (lf 974935) (lf 974935))) (node (node (lf 106113677910161) (lf 1008913530189774888) (lf 106113677910161) (lf 106113677910161)) (node (lf 9224227824150620029082) (lf 7822203199355556839452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554583) (lf 90165322604580) (lf 17114554583) (lf 17114554583)) (node (lf 70927023611969) (lf 8707854082677108604960) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 828759099802173604) (lf 1117010368419266646) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 70922862469153) (lf 1080987067146305576) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117024664420122792) (lf 96767761055776) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10182981059645284696068) (lf 3424615) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 16040452239) (lf 864786795630952494) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097415308) (lf 12013649934) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177905) (lf 720652914783420428) (lf 16175177905) (lf 16175177905))) (node (node (lf 121508719763613) (lf 878300893584719896) (lf 121508719763613) (lf 121508719763613)) (node (lf 1515699) (lf 9297969744653746339864) (lf 1515699) (lf 1515699)) (node (lf 16711753881) (lf 1112496869630050318) (lf 16711753881) (lf 16711753881)) (node (lf 8523833435) (lf 8781641049076476379150) (lf 8523833435) (lf 8523833435))) (node (node (lf 8265006124671624741008) (lf 1116999921515298860) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723839311901) (lf 9150395794262824747036) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843421) (lf 882808893070671932) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 882795695508586532) (lf 3195149) (lf 3195149)))) (node (node (node (lf 86321394720901) (lf 3178821) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124849165) (lf 1144040762276560998) (lf 33538124849165) (lf 33538124849165)) (node (lf 1614019) (lf 1135039059036438572) (lf 1614019) (lf 1614019)) (node (lf 16846282987) (lf 103365904662576) (lf 16846282987) (lf 16846282987))) (node (node (lf 101165808427158) (lf 3391859) (lf 101165808427158) (lf 101165808427158)) (node (lf 132503030849709) (lf 1135012668878323776) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 12617932860) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 8117414146134136815628) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615247) (lf 878300893853155356) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543157) (lf 9150620972045170425880) (lf 4362543157) (lf 4362543157)) (node (lf 1794259) (lf 882803943590625306) (lf 1794259) (lf 1794259)) (node (lf 70926889492573) (lf 8117414153830718210074) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 29140078370853) (lf 900827139937992756) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021045) (lf 8412670146501176623132) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382426180) (lf 129750358917200) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326229) (lf 990888683635441712) (lf 3326229) (lf 3326229)))) (node (node (node (lf 96217938927759) (lf 3244369) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390243469) (lf 900805697045331996) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302198279) (lf 1080989266974900276) (lf 5302198279) (lf 5302198279)) (node (lf 139104396091565) (lf 130855037943876) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 981886983818403986) (lf 3416479) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 132504104607889) (lf 1117015862554853472) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308438262509879364) (lf 15838666860) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7852564533) (lf 6936669404126758780942) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 878307491057238046) (lf 1318945) (lf 1318945)) (node (lf 16711688377) (lf 7822176177757792567324) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441811996) (lf 1112496870838009888) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1139548161054572732) (lf 738678305187987488) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125906229436549) (lf 1135014320964337722) (lf 125906229436549) (lf 125906229436549)) (node (lf 9298023808194401697948) (lf 9150620974244193681436) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369543845) (lf 87970325725196) (lf 15369543845) (lf 15369543845)) (node (lf 3211553) (lf 1071986461069115472) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 1008913531800387648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592315) (lf 9372080982320913285148) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 9395896332) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927837191354318991) (lf 3391829) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 103915460010125) (lf 1035913685866692636) (lf 103915460010125) (lf 103915460010125)) (node (lf 1468229558850879494) (lf 9371846811632964010042) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 8855504637150434525356) (lf 1048656) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 33537319477275) (lf 3383707) (lf 33537319477275) (lf 33537319477275)) (node (lf 8855301943827497287824) (lf 138554572406908) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16443482325) (lf 1466496) (lf 16443482325) (lf 16443482325)) (node (lf 16712114357) (lf 6936696425724523053070) (lf 16712114357) (lf 16712114357))) (node (node (lf 53330676293663) (lf 1116999920575774750) (lf 53330676293663) (lf 53330676293663)) (node (lf 11585104751533025091634) (lf 9297915703657241051164) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103053652125) (lf 990879885126164512) (lf 139103053652125) (lf 139103053652125)) (node (lf 70927023825007) (lf 7231970441589584003104) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 1333091880732508196) (lf 963886881576763476) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12819226783) (lf 9150620975343705309214) (lf 12819226783) (lf 12819226783)) (node (lf 16712081637) (lf 87971265249306) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 783720902826508332) (lf 11879702695) (lf 11879702695)) (node (lf 1925327) (lf 9150621006130030886998) (lf 1925327) (lf 1925327)) (node (lf 140203773485287) (lf 6936669403027247153164) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6241624093) (lf 123158389719136) (lf 6241624093) (lf 6241624093)) (node (lf 103916265447589) (lf 9297870665461944008728) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430052505) (lf 693632411363393550) (lf 14430052505) (lf 14430052505)) (node (lf 2039929) (lf 8117414147233648443406) (lf 2039929) (lf 2039929))) (node (node (lf 123705863938201) (lf 1135014319756378152) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311931) (lf 9150368772665060474908) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008926177661403294) (lf 98417297588260) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 14167680482238421467200) (lf 792723699739787300) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 10134610055) (lf 10134610055)) (node (lf 128654538801314) (lf 1117015865977405536) (lf 128654538801314) (lf 128654538801314)) (node (lf 106115691323553) (lf 7379508371979579588652) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 129753110380576) (lf 1925227) (lf 1925227))) (node (node (lf 2080563207) (lf 3195245) (lf 2080563207) (lf 2080563207)) (node (lf 26941189365801) (lf 131953476108340) (lf 26941189365801) (lf 26941189365801)) (node (lf 909391) (lf 10737836064) (lf 909391) (lf 909391)) (node (lf 1007667) (lf 8117306059743079727116) (lf 1007667) (lf 1007667))) (node (node (lf 990895282651873420) (lf 1008913529116033048) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 8412553050711841521688) (lf 1564851) (lf 1564851)) (node (lf 1117015867253129368) (lf 990890333842407438) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599003) (lf 720660608143589402) (lf 16980599003) (lf 16980599003))) (node (node (lf 10699552943005363372067) (lf 900827139535339566) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 95507501207548606221221916) (lf 7896044218846057807900) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6913024035) (lf 1112510066856788028) (lf 6913024035) (lf 6913024035)) (node (lf 3162383) (lf 8781641061171104284708) (lf 3162383) (lf 3162383)))) (node (node (node (lf 774704907479523460) (lf 3342661) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686309) (lf 1144050657881211000) (lf 11879686309) (lf 11879686309)) (node (lf 1459221260487163973) (lf 9371846805035894243374) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 68726792478821) (lf 130853695766576) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 85231410240267290920763402) (lf 3375481) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132504104607919) (lf 1144024266179592264) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 16577495108) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 882782501369053196) (lf 1728691) (lf 1728691))) (node (node (lf 105014166282383) (lf 963877533110681628) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543129) (lf 6641539521041959993372) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 990876586591281178) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8781532969282489057306) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88253503491431971867082756) (lf 1035935128759353396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138589) (lf 8412724189696705167388) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906676963) (lf 8590909520) (lf 15906676963) (lf 15906676963)) (node (lf 3490073) (lf 1062957271447371844) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424553) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 6912548903) (lf 1116999922857476160) (lf 6912548903) (lf 6912548903)) (node (lf 4228341807) (lf 6641602572536254922782) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012121219110) (lf 9396289548) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 97317584773263) (lf 3408215) (lf 97317584773263) (lf 97317584773263)) (node (lf 8707709976289488437388) (lf 1144000076923781148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646789) (lf 9298185936127558189114) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 130857722298476) (lf 1957999) (lf 1957999))) (node (node (lf 6241361947) (lf 3309953) (lf 6241361947) (lf 6241361947)) (node (lf 483379) (lf 6641530511643681980440) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 806232303625043980) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 6493992582353198022670) (lf 16443547861) (lf 16443547861))) (node (node (lf 10625612834976808796184) (lf 878297596123529256) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105016045559963) (lf 7822194192156302082076) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811278492) (lf 98417029152800) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114718399) (lf 8707745996286051516448) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 303109) (lf 3522869) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 131955624009812) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356260913) (lf 8264925063722461151272) (lf 35738356260913) (lf 35738356260913)) (node (lf 16711983273) (lf 107762474844186) (lf 16711983273) (lf 16711983273))) (node (node (lf 3557007385) (lf 3375461) (lf 3557007385) (lf 3557007385)) (node (lf 97318524477583) (lf 900814493138354220) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053962173398220994) (lf 2023475) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8855513644349823500462) (lf 693631317019148300) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 103914654638235) (lf 136352529252472) (lf 103914654638235) (lf 103914654638235)) (node (lf 9002857885867424759972) (lf 8486258962213521129496) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 1112479277443743758) (lf 15101239449) (lf 15101239449)) (node (lf 1693423836756623416) (lf 8707745986390446866446) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 106113677861009) (lf 878304193461829676) (lf 106113677861009) (lf 106113677861009)) (node (lf 33539064438813) (lf 7084360458003596869660) (lf 33539064438813) (lf 33539064438813)) (node (lf 1144034166482518174) (lf 1112496871911751728) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3227907) (lf 7231970443788607258660) (lf 3227907) (lf 3227907)))) (node (node (node (lf 122891) (lf 3326269) (lf 122891) (lf 122891)) (node (lf 1417261) (lf 131956697751652) (lf 1417261) (lf 1417261)) (node (lf 106115288670369) (lf 1080969475228434476) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960547) (lf 103365099356196) (lf 7449960547) (lf 7449960547))) (node (node (lf 14429642899) (lf 3342701) (lf 14429642899) (lf 14429642899)) (node (lf 11215908654132681343016) (lf 1008908580776837178) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695887) (lf 12013830180) (lf 1695887) (lf 1695887)) (node (lf 2056437) (lf 6936768482219049484300) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 1116999920173121560) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564823) (lf 9371846792941266337816) (lf 1564823) (lf 1564823)) (node (lf 8255152219) (lf 135799216537614) (lf 8255152219) (lf 8255152219)) (node (lf 17114816699) (lf 738675006653104154) (lf 17114816699) (lf 17114816699))) (node (node (lf 1368227) (lf 1035935128356700206) (lf 1368227) (lf 1368227)) (node (lf 95509714816837451367415836) (lf 9150422815860589019164) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930162520133) (lf 1071964475467087940) (lf 59930162520133) (lf 59930162520133)) (node (lf 3293455) (lf 8707709976285125509168) (lf 3293455) (lf 3293455)))) (node (node (node (lf 918828892453707908) (lf 3195211) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12684992677) (lf 711654512695427100) (lf 12684992677) (lf 12684992677)) (node (lf 125908377247941) (lf 7084387492795500675124) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639370194860933164) (lf 120958896275516) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 102815008792731) (lf 3473785) (lf 102815008792731) (lf 102815008792731)) (node (lf 132503030833321) (lf 1135023663994601556) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 2023504) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 8707854071681992327180) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579287) (lf 131954482839580) (lf 10671579287) (lf 10671579287)) (node (lf 8120639513) (lf 8486213928416270598172) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 84670985691162) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067049149) (lf 1071941381092147226) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88255274414894044026257412) (lf 1144021519816441908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472861) (lf 9298167905236374257692) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 120954869743667) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277083) (lf 990899678751719492) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 963880284506996808) (lf 15503532199) (lf 15503532199)) (node (lf 8523341855) (lf 8412526032412612132894) (lf 8523341855) (lf 8523341855)) (node (lf 16175128805) (lf 96766553096206) (lf 16175128805) (lf 16175128805))) (node (node (lf 792721505079378060) (lf 3539287) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 34637904994319) (lf 1026907586123563038) (lf 34637904994319) (lf 34637904994319)) (node (lf 876635) (lf 1144046259633373248) (lf 876635) (lf 876635)) (node (lf 13503516619794991923246) (lf 7231763265011608305676) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214830093) (lf 107213659177000) (lf 2214830093) (lf 2214830093)) (node (lf 1532083) (lf 8486204919017992585240) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 882803942651101196) (lf 15101255893) (lf 15101255893)) (node (lf 991351) (lf 8707601871202370748430) (lf 991351) (lf 991351))) (node (node (lf 88521357631641) (lf 900827139132686376) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325083) (lf 9297933718055750565916) (lf 12819325083) (lf 12819325083)) (node (lf 17114603735) (lf 882795691481915428) (lf 17114603735) (lf 17114603735)) (node (lf 70927023841345) (lf 1062937480238071840) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 13221601413) (lf 13221601413)) (node (lf 11879653541) (lf 1008923977362178134) (lf 11879653541) (lf 11879653541)) (node (lf 35738221944865) (lf 9150422822457658785832) (lf 35738221944865) (lf 35738221944865)) (node (lf 16174882985) (lf 130852219371546) (lf 16174882985) (lf 16174882985))) (node (node (lf 10182836931263069306884) (lf 3539301) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 16040452263) (lf 131952939237420) (lf 16040452263) (lf 16040452263)) (node (lf 15906611405) (lf 9396215820) (lf 15906611405) (lf 15906611405)) (node (lf 16175194349) (lf 720652911562194956) (lf 16175194349) (lf 16175194349))) (node (node (lf 121508719730843) (lf 878294296514854936) (lf 121508719730843) (lf 121508719730843)) (node (lf 516153) (lf 7896017195049270280216) (lf 516153) (lf 516153)) (node (lf 16711950537) (lf 846775145766289422) (lf 16711950537) (lf 16711950537)) (node (lf 8523849851) (lf 1071934784022380558) (lf 8523849851) (lf 8523849851))) (node (node (lf 8264866511433774596240) (lf 1008913530458210348) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738221977629) (lf 8412526031313100505116) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313249) (lf 1112518862144634928) (lf 70925010313249) (lf 70925010313249)) (node (lf 3547567) (lf 8117450188125295378468) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1206988890263601156) (lf 3440961) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33538393350157) (lf 131956831969382) (lf 33538393350157) (lf 33538393350157)) (node (lf 869299194305052832) (lf 8265096202707324796972) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16846266603) (lf 129753378816036) (lf 16846266603) (lf 16846266603))) (node (node (lf 1261038684137005078) (lf 3309935) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1369129474381414440) (lf 1026926277821235264) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 184723389923400) (lf 12013928496) (lf 184723389923400) (lf 184723389923400)) (node (lf 2056439) (lf 8707655913298387664908) (lf 2056439) (lf 2056439))) (node (node (lf 10551816850933027127318) (lf 878294296783290396) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 2023575) (lf 1080987066072563736) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 792718200235491354) (lf 14832853203) (lf 14832853203)) (node (lf 70926889607277) (lf 8707655920994969059354) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 55528088969251) (lf 1144021519413788718) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557187741) (lf 9298023790048298139676) (lf 106115557187741) (lf 106115557187741)) (node (lf 64328745918501) (lf 120958292295760) (lf 64328745918501) (lf 64328745918501)) (node (lf 3227925) (lf 990888681219424304) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9961593105864873598986) (lf 3342667) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15906349229) (lf 810733704497758236) (lf 15906349229) (lf 15906349229)) (node (lf 8412634141899923931268) (lf 9150422829054728552500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091627) (lf 13153992772) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106114751733905) (lf 1026943870007279712) (lf 106114751733905) (lf 106114751733905)) (node (lf 6241820741) (lf 16577691740) (lf 6241820741) (lf 6241820741)) (node (lf 8389566549) (lf 1062926486464200716) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671546511) (lf 878294296917508126) (lf 10671546511) (lf 10671546511)) (node (lf 16711622837) (lf 6420223628153316507676) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 846764694902824992) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104127525053) (lf 6493992592248802672672) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125905692598437) (lf 1008913531397734458) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100905906333) (lf 9150611967044938924060) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676901) (lf 135805658988654) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 1062970465587003472) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 131954818703432) (lf 1384489) (lf 1384489)) (node (lf 17114341567) (lf 9371846796239801221150) (lf 17114341567) (lf 17114341567)) (node (lf 16175128777) (lf 120955809267726) (lf 16175128777) (lf 16175128777))) (node (node (lf 188435) (lf 3195229) (lf 188435) (lf 188435)) (node (lf 61027123585039) (lf 963862688898400296) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794253) (lf 9371981927318366765128) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 639588121490604044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 51129505521677) (lf 107214867136570) (lf 51129505521677) (lf 51129505521677)) (node (lf 4094107701) (lf 6862900447727854010392) (lf 4094107701) (lf 4094107701)) (node (lf 15101255881) (lf 135799081926668) (lf 15101255881) (lf 15101255881)) (node (lf 2040055) (lf 8117360104038119899150) (lf 2040055) (lf 2040055))) (node (node (lf 123705863954577) (lf 1026927928699289640) (lf 123705863954577) (lf 123705863954577)) (node (lf 1548349) (lf 7895990175650529263644) (lf 1548349) (lf 1548349)) (node (lf 17114554527) (lf 98417297195044) (lf 17114554527) (lf 17114554527)) (node (lf 70926889590881) (lf 1062937481580478496) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 1543626759) (lf 1543626759)) (node (lf 12550791341) (lf 1135024766928781398) (lf 12550791341) (lf 12550791341)) (node (lf 96716463925156082222497824) (lf 9298185926231953539112) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1080990369708572840) (lf 103364830920736) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10182981059645553131524) (lf 3457383) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 131403384938639) (lf 1135002773273673774) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 16577052686) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 6493992581253686394892) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 121508719730829) (lf 878304192119652376) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564857) (lf 7379535382582227583000) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227720) (lf 78070694699022) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8523833403) (lf 990869991937769486) (lf 8523833403) (lf 8523833403))) (node (node (lf 8265006124671490523280) (lf 1135014320024813612) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 33538661785629) (lf 9297969746852769595420) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101304993) (lf 882808889044140092) (lf 15101304993) (lf 15101304993)) (node (lf 3244301) (lf 990882084149657636) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112709673787525) (lf 3195205) (lf 112709673787525) (lf 112709673787525)) (node (lf 59927477723173) (lf 136355549569144) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728707) (lf 6862999539014284247086) (lf 1728707) (lf 1728707)) (node (lf 1958123) (lf 107763951239216) (lf 1958123) (lf 1958123))) (node (node (lf 1269787) (lf 3473779) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 1144019868133081152) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107603027) (lf 16577429564) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 8781496932788888633356) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282395) (lf 878304192388087836) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825639465) (lf 9298194924635115274264) (lf 3825639465) (lf 3825639465)) (node (lf 2056411) (lf 1112496870435356698) (lf 2056411) (lf 2056411)) (node (lf 70926889492541) (lf 8781496940485470027802) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528357437477) (lf 954870335466537012) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399599773) (lf 1080980469271134236) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134604257418382426148) (lf 130853897093200) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375385) (lf 8117450201319434911804) (lf 3375385) (lf 3375385)))) (node (node (node (lf 113811198713999) (lf 3260753) (lf 113811198713999) (lf 113811198713999)) (node (lf 130304007577765) (lf 954848892573876252) (lf 130304007577765) (lf 130304007577765)) (node (lf 6912925769) (lf 9298185932829023305780) (lf 6912925769) (lf 6912925769)) (node (lf 132507057627309) (lf 13154385988) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 981886983952621714) (lf 3441021) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7084346957107568115856) (lf 1135030261064368224) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832804051) (lf 16577822828) (lf 14832804051) (lf 14832804051)) (node (lf 7852433461) (lf 7231817309306648477710) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022470681) (lf 954870333990141982) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416524441) (lf 8264898035527627112476) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 87966299349024) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548160517701820) (lf 8117306070738196004896) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6641602578041397330052) (lf 1144021520219095098) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401632412) (lf 9298194926834138529820) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081079493) (lf 90169349013516) (lf 134706081079493) (lf 134706081079493)) (node (lf 3277089) (lf 129750962896976) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 90119) (lf 90119)) (node (lf 8412526040113757855876) (lf 1026927930309902400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592303) (lf 6641584558137745408030) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 120955675049996) (lf 1892455) (lf 1892455))) (node (node (lf 927837191354310790) (lf 3490133) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 130304812884133) (lf 131951865495580) (lf 130304812884133) (lf 130304812884133)) (node (lf 1468229559387799558) (lf 9150593969139103825978) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 9298240007368015970476) (lf 129757136912476) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 51129505521691) (lf 3441023) (lf 51129505521691) (lf 51129505521691)) (node (lf 8855301943827363070096) (lf 1135043455203901560) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16443416773) (lf 2023552) (lf 16443416773) (lf 16443416773)) (node (lf 16980549861) (lf 7231844330904412749838) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528777241) (lf 1135014319085289502) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550665754) (lf 6641602571436743295004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344076) (lf 990890335050367008) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 115457138711704186634747966) (lf 8117414157129253093408) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 106501) (lf 3391797) (lf 106501) (lf 106501)) (node (lf 1333096278779019300) (lf 1008922877850550356) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 17114325167) (lf 9298194927933650157598) (lf 17114325167) (lf 17114325167)) (node (lf 16175112393) (lf 90170288537626) (lf 16175112393) (lf 16175112393))) (node (node (lf 14161240211) (lf 3318163) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 810742500590780460) (lf 12819243183) (lf 12819243183)) (node (lf 1794243) (lf 1135039062526099552) (lf 1794243) (lf 1794243)) (node (lf 140203773452463) (lf 7231817308207136849932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51131384569869) (lf 125357412974692) (lf 51131384569869) (lf 51131384569869)) (node (lf 134702591025317) (lf 6641584554839210524696) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711868569) (lf 720654009127665678) (lf 16711868569) (lf 16711868569)) (node (lf 1693423836756623476) (lf 8781496933888400261134) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 106113677893777) (lf 1144021519011135528) (lf 106113677893777) (lf 106113677893777)) (node (lf 33539064504365) (lf 9297942725255005323292) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465285902494) (lf 135800692932644) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 14167680482238421270592) (lf 8117360116132747804708) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 11208351879) (lf 3195197) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124076) (lf 1135030264486920288) (lf 128655344124076) (lf 128655344124076)) (node (lf 106115557171377) (lf 1080962878158569516) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449976939) (lf 130852622024736) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838725143) (lf 3244397) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622125) (lf 1116991673299042356) (lf 35737416622125) (lf 35737416622125)) (node (lf 647183) (lf 12013797408) (lf 647183) (lf 647183)) (node (lf 811091) (lf 8707601870102859120652) (lf 811091) (lf 811091))) (node (node (lf 990895282853224588) (lf 1026927927625547800) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1466535) (lf 8486340027006813945880) (lf 1466535) (lf 1466535)) (node (lf 1117015867118911640) (lf 1071955127135223822) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980598971) (lf 8117288053041151606810) (lf 16980598971) (lf 16980598971))) (node (node (lf 11208532131) (lf 954870335063883822) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899919687724) (lf 8264979100320919928860) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504023779) (lf 1071960072789655603) (lf 15504023779) (lf 15504023779)) (node (lf 3211535) (lf 990882086565675044) (lf 3211535) (lf 3211535)))) (node (node (node (lf 918820095555379332) (lf 3162439) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685025453) (lf 1144052856904466556) (lf 12685025453) (lf 12685025453)) (node (lf 1459212463588810756) (lf 8486511175887282241582) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 59930565189677) (lf 11812208688) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 85232590831888008332066826) (lf 3408249) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132503030849681) (lf 1008922874427998292) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 655411) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 990868890010124300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805829775) (lf 1008913529384468508) (lf 10805829775) (lf 10805829775)) (node (lf 8120705081) (lf 6862900449926877265948) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 990890334647713818) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 882790197950447642) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044227608610) (lf 131954483036212) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139101174472885) (lf 8486511165991677591580) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789637) (lf 16576938064) (lf 15369789637) (lf 15369789637)) (node (lf 3162395) (lf 107760730112068) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 1135014321366990912) (lf 6912598055) (lf 6912598055)) (node (lf 4228341791) (lf 6862999530218191224862) (lf 4228341791) (lf 4228341791)) (node (lf 16040911075) (lf 84671925010446) (lf 16040911075) (lf 16040911075))) (node (node (lf 97317584773261) (lf 3424599) (lf 97317584773261) (lf 97317584773261)) (node (lf 1433647) (lf 756691608480841758) (lf 1433647) (lf 1433647)) (node (lf 745551) (lf 1135039059975962682) (lf 745551) (lf 745551)) (node (lf 61030076833839) (lf 15838740588) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 33537051025421) (lf 107212585435160) (lf 33537051025421) (lf 33537051025421)) (node (lf 417827) (lf 6862891440528599253016) (lf 417827) (lf 417827)) (node (lf 1540295949585891350) (lf 806234502648332300) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16443547829) (lf 7231862345302922264590) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756950164884652056) (lf 878300894658461736) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12685107355) (lf 8264916049926136627228) (lf 12685107355) (lf 12685107355)) (node (lf 9298154428528259072156) (lf 792723697793630244) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1148555360443678910) (lf 8781532972581023940640) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 565253) (lf 3359031) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 1117009268907638868) (lf 11342766245) (lf 11342766245)) (node (lf 70922862583857) (lf 6862999535715749363752) (lf 70922862583857) (lf 70922862583857)) (node (lf 15369576617) (lf 10335420442) (lf 15369576617) (lf 15369576617))) (node (node (lf 5704491033) (lf 3391845) (lf 5704491033) (lf 5704491033)) (node (lf 105015240155279) (lf 954857688666898476) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832738501) (lf 135802302988339) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762365821102) (lf 6051252709085342334988) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 121506840682651) (lf 138551552508028) (lf 121506840682651) (lf 121506840682651)) (node (lf 1098981675520925874) (lf 9150341748868272947224) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852233) (lf 792711603165724686) (lf 16711852233) (lf 16711852233)) (node (lf 2040053) (lf 882783600880680974) (lf 2040053) (lf 2040053))) (node (node (lf 123705863905425) (lf 878307491996762156) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723570860077) (lf 7379508363183486566428) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 96762392371248) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 8707709969688055742500) (lf 3252619) (lf 3252619)))) (node (node (node (lf 221195) (lf 3350935) (lf 221195) (lf 221195)) (node (lf 33538393350181) (lf 1117018065000661092) (lf 33538393350181) (lf 33538393350181)) (node (lf 7121298999747529801888) (lf 9298023798844391161900) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8255299691) (lf 107763145932836) (lf 8255299691) (lf 8255299691))) (node (node (lf 1253401) (lf 3162479) (lf 1253401) (lf 1253401)) (node (lf 1369121227842879528) (lf 1026922979286351930) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16040714383) (lf 11006828580) (lf 16040714383) (lf 16040714383)) (node (lf 2007267) (lf 7231916387398939181068) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 1135014318682636312) (lf 18144022421519) (lf 18144022421519)) (node (lf 2023615) (lf 7896161310237346398232) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 720660606197432346) (lf 6241869851) (lf 6241869851)) (node (lf 16846119099) (lf 8781388854094412939290) (lf 16846119099) (lf 16846119099))) (node (node (lf 1859747) (lf 131954482987054) (lf 1859747) (lf 1859747)) (node (lf 95509714830349899516968988) (lf 9297996768450533867548) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162520101) (lf 107764153057348) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326223) (lf 882802289357127728) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1171471) (lf 3244363) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 756690508969213980) (lf 11611185293) (lf 11611185293)) (node (lf 125908377182341) (lf 8264979113515059462196) (lf 125908377182341) (lf 125908377182341)) (node (lf 1639378441399517228) (lf 129754989428796) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (node (lf 106114751766673) (lf 1008923973939626070) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995625029) (lf 14764703795) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 8781641047976964751372) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 1116999920441557020) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526453) (lf 9150296715071022415900) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057693) (lf 738678303241830432) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 84670985928730) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274414894044227608580) (lf 878307492936286266) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103915996946589) (lf 9371954881531346681884) (lf 103915996946589) (lf 103915996946589)) (node (lf 125909316706469) (lf 120958292590684) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326235) (lf 8781713136357328388164) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1008916280780783688) (lf 11745419427) (lf 11745419427)) (node (lf 12953575611) (lf 8486313008707584557086) (lf 12953575611) (lf 12953575611)) (node (lf 16711999717) (lf 103363622961166) (lf 16711999717) (lf 16711999717))) (node (node (lf 96767761850510) (lf 3391835) (lf 96767761850510) (lf 96767761850510)) (node (lf 61027123601455) (lf 1116979578671136798) (lf 61027123601455) (lf 61027123601455)) (node (lf 1486246157188972554) (lf 9371900862525073948744) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 13503584176538449985582) (lf 639588118269378572) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 4093911069) (lf 107213927612460) (lf 4093911069) (lf 4093911069)) (node (lf 1466531) (lf 9150287705672744402968) (lf 1466531) (lf 1466531)) (node (lf 14430150857) (lf 1112496869495832588) (lf 14430150857) (lf 14430150857)) (node (lf 1040503) (lf 8781388847497343172622) (lf 1040503) (lf 1040503))) (node (node (lf 106113677910173) (lf 954870334661230632) (lf 106113677910173) (lf 106113677910173)) (node (lf 16845889723) (lf 9371720694350722990108) (lf 16845889723) (lf 16845889723)) (node (lf 17114603727) (lf 882803944261713956) (lf 17114603727) (lf 17114603727)) (node (lf 70927023808609) (lf 1071944679627030560) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 13221798021) (lf 13221798021)) (node (lf 12416524453) (lf 1026938375871692886) (lf 12416524453) (lf 12416524453)) (node (lf 70922862567473) (lf 9371846801737359360040) (lf 70922862567473) (lf 70922862567473)) (node (lf 16711753897) (lf 10335813658) (lf 16711753897) (lf 16711753897))) (node (node (lf 10182981046451145162756) (lf 3359079) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819226767) (lf 1116987275252531244) (lf 12819226767) (lf 12819226767)) (node (lf 14832738445) (lf 16577036300) (lf 14832738445) (lf 14832738445)) (node (lf 132507192107185) (lf 8117288045344570212364) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 103914654638221) (lf 878296495538143256) (lf 103914654638221) (lf 103914654638221)) (node (lf 466983) (lf 8412526029114077249560) (lf 466983) (lf 466983)) (node (lf 15101141145) (lf 1112492471583473678) (lf 15101141145) (lf 15101141145)) (node (lf 8389615707) (lf 78073916162062) (lf 8389615707) (lf 8389615707))) (node (node (lf 8265006124671624773784) (lf 1026927928967725100) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723839311925) (lf 8486313007608072929308) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010214945) (lf 96765613596720) (lf 70925010214945) (lf 70925010214945)) (node (lf 3383707) (lf 8707745998485074772004) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1206988891270258698) (lf 3522881) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59927477755949) (lf 1117019164512288870) (lf 59927477755949) (lf 59927477755949)) (node (lf 869299194036617376) (lf 9298113870836938735660) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1941739) (lf 130852890460196) (lf 1941739) (lf 1941739))) (node (node (lf 10805780631) (lf 3482023) (lf 10805780631) (lf 10805780631)) (node (lf 106114751783085) (lf 131954281414720) (lf 106114751783085) (lf 106114751783085)) (node (lf 184724396580942) (lf 16577331248) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023635) (lf 8781442889593360089100) (lf 2023635) (lf 2023635))) (node (node (lf 10551816850933027094542) (lf 878296495806578716) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 9076653869361316282518) (lf 9150593950447406153752) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 1112485875318915098) (lf 16846135515) (lf 16846135515)) (node (lf 68727732019261) (lf 8781442897289941483546) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 55528357404707) (lf 878304193998700596) (lf 55528357404707) (lf 55528357404707)) (node (lf 139101174472891) (lf 9371846795140289593372) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162274341) (lf 135804450734160) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277077) (lf 1062946276331094064) (lf 3277077) (lf 3277077)))) (node (node (node (lf 87420906365063) (lf 3178833) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906218125) (lf 837755302262030364) (lf 15906218125) (lf 15906218125)) (node (lf 8412670170696942895236) (lf 9297996781644673400884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091621) (lf 120959433146436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 132504104607913) (lf 1035951069262037088) (lf 132504104607913) (lf 132504104607913)) (node (lf 7852499029) (lf 15838576691) (lf 7852499029) (lf 7852499029)) (node (lf 8389566517) (lf 1071933685718958092) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819095695) (lf 878300893987373086) (lf 12819095695) (lf 12819095695)) (node (lf 12953526441) (lf 6641584557038233780252) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861148) (lf 846775146974248992) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054703836) (lf 6936714450018637217824) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125906229469349) (lf 131954483085370) (lf 125906229469349) (lf 125906229469349)) (node (lf 7084401006900703232156) (lf 9298185919634883772444) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443547845) (lf 78074720927756) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 1071977664975962192) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 1117002671837872200) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819325103) (lf 8486511167091189219358) (lf 12819325103) (lf 12819325103)) (node (lf 16175128745) (lf 129751902421006) (lf 16175128745) (lf 16175128745))) (node (node (lf 221203) (lf 3244381) (lf 221203) (lf 221203)) (node (lf 11142112670088899641358) (lf 1008898685172187176) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1925325) (lf 1144046260170244168) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 5903651734897633214476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 51131384602653) (lf 107215269789760) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825639461) (lf 8264852997332330070040) (lf 3825639461) (lf 3825639461)) (node (lf 16711950551) (lf 1112510063635562508) (lf 16711950551) (lf 16711950551)) (node (lf 2089207) (lf 8707655914397899292686) (lf 2089207) (lf 2089207))) (node (node (lf 123708011454623) (lf 1035935127954047016) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026805) (lf 8264925057125391384604) (lf 35738222026805) (lf 35738222026805)) (node (lf 17114521759) (lf 135800692539428) (lf 17114521759) (lf 17114521759)) (node (lf 70926889590849) (lf 1071944680835235872) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 2617368583) (lf 2617368583)) (node (lf 15772016813) (lf 1026943873429831776) (lf 15772016813) (lf 15772016813)) (node (lf 96718788228421268288241696) (lf 9150620980841263448104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117019166727536808) (lf 107762877497376) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 10182981059645553180676) (lf 3506535) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 131404458745999) (lf 864790094165835828) (lf 131404458745999) (lf 131404458745999)) (node (lf 663631) (lf 10335182874) (lf 663631) (lf 663631)) (node (lf 958563) (lf 6936714439023520940044) (lf 958563) (lf 958563))) (node (node (lf 846764701413228684) (lf 878307490654584856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515687) (lf 7822257240352062128152) (lf 1515687) (lf 1515687)) (node (lf 1008923978503880856) (lf 98415820800014) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8255135803) (lf 6051252716781923729434) (lf 8255135803) (lf 8255135803))) (node (node (lf 1335331) (lf 1144021519279570988) (lf 1335331) (lf 1335331)) (node (lf 68723570810925) (lf 7084387479601361141788) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843361) (lf 1112496872717058108) (lf 1843361) (lf 1843361)) (node (lf 3260685) (lf 1062939679261327396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 95118293082253) (lf 3227973) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403915789) (lf 138554572824700) (lf 59926403915789) (lf 59926403915789)) (node (lf 1859779) (lf 8486313017503677579310) (lf 1859779) (lf 1859779)) (node (lf 1925347) (lf 11811815472) (lf 1925347) (lf 1925347))) (node (node (lf 32437673631771) (lf 3506547) (lf 32437673631771) (lf 32437673631771)) (node (lf 97318524493969) (lf 1008916277358231624) (lf 97318524493969) (lf 97318524493969)) (node (lf 6107619411) (lf 13153894451) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 8117450174931155845132) (lf 2056371) (lf 2056371))) (node (node (lf 10805829787) (lf 878307490923020316) (lf 10805829787) (lf 10805829787)) (node (lf 3825639449) (lf 6198817663272125448220) (lf 3825639449) (lf 3825639449)) (node (lf 1794203) (lf 84667764465690) (lf 1794203) (lf 1794203)) (node (lf 70926889361469) (lf 882790194729222170) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528894308389) (lf 963877534721294388) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021037) (lf 9150539909450900865052) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134568224772871192612) (lf 135805658841168) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408153) (lf 8781532987974186729532) (lf 3408153) (lf 3408153)))) (node (node (node (lf 783713206245908614) (lf 3293521) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103915728511117) (lf 963856091828633628) (lf 103915728511117) (lf 103915728511117)) (node (lf 6912811015) (lf 9150620987438333214772) (lf 6912811015) (lf 6912811015)) (node (lf 139104127590573) (lf 14764703824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (node (lf 8855301943827497320616) (lf 1144037460319125600) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916741) (lf 15972810803) (lf 14295916741) (lf 14295916741)) (node (lf 16980582645) (lf 693632413309550606) (lf 16980582645) (lf 16980582645))) (node (node (lf 35736342749213) (lf 1008913529518686238) (lf 35736342749213) (lf 35736342749213)) (node (lf 9150449853405299277976) (lf 8412471988117571960860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928797) (lf 98417028759584) (lf 123709890928797) (lf 123709890928797)) (node (lf 9335178535360133824700) (lf 738678308409212960) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113757855906) (lf 900827140743299136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298010295745849426076) (lf 1135039057962696732) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079461) (lf 96766418878476) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326241) (lf 130850474541136) (lf 3326241) (lf 3326241)))))))
set_option maxRecDepth 524288 in
private def p41114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f04090849300ad414e08284350926123c12a91290f821ee43dd88a711e623d441087e70ff60b4416a80e701d20634105840d01460da4151c33920a60a8a8d1c2bb2289468608b843505a20a3c25e9147a28e0f2a5e9c05f17a5467e2e5866ca33b452c43c519b918a23d443c5199851e0b423e9cc4d051a0aec32e81c9049644e435781712029142647a87d28a0314242809182a32f0e041e25195817a464e47187d4915323a445451918fce23cc42d488f91d6223a8c7c1c90405463622f865f0959462e33091898cbe1b9a8c3c019048546162a990d28fff213c3ff51838cb619643735181886a06428bfc24b0032021a8bec28f010e05c409f517b82be449a8bcc553212a16a28bbc55d0cb612b28bac01f095945ce1c08248a2e3157c07c516f839e092a8b6c78d0b5145ae4a9819b12bd453e019914ea2d3117c37351678cba458a8b2c321079d458e1379060a2c30724121515f839207f28aec12b22ba019a423c8f5108d457624e80f6a2b710ac1685159802203ea8abc4ab049544f601981c9227945562af80fca2a7234c42447c3909e1f0a85cc493091e42e28a8c5030b1144a62499128a29f09bc03647fd91a61ff28a6c81f05a1443e32e824b221e091a8a5c8f51139452632e86aea28f0e048a2c65d049600842565143857602128a0c089224a003c040513f8cba12b289ec26f03f944ee2a985a8a273026404251378576197483051358b7a12dc09c85530b5216242c6878b22671c243bc5131823e15da896c45b096600d4896512f818e222a896c5fb08e944ae32e824aa253046c02b51278abe03da627cc4f00be2b6a892c4b70112448e09c8066a24343c443f511f8922440a88ec7230e3e16b288dc49d09324466391871f0b45445e0bb8427010d445609d81bca2270ac404150f782ce43da888c38f01f142d608190e7013e42d23f6c8d30fd9443e0e4828ca21b0c9c101510b8392092a884c26d220f0724100510584b2440e87c8054a2031d84130812721ff19bc80e8056a1fb438445150fb86320c5c01150f9a03a19ba87bc2bb010d43d63a9866ea1e70aec04150f1914e2082877c15b01ed43b60b385a4a16300ac85850eb802243a625c806ca07312d481c50e78096009c08a8052a1cb05840b28356a00b083480250e3804e016480e866ca1c3229c46550df896601b22d5c03708ed169e2d584a30b4d437625284ab0b49436e350869b095943661ef90d78e8e1de286ac31306e60cba869c5bd0b1921d643a8496a1a3217443c50cf8056433602a84d321971f0c4278880a1931074228509989da161a481d0991205431e3e390c591ea23121c3c30d01be0e1a861c30d070d43061a0833d02f142fe4828902869b0d3422b50bd8356115285dc1a708a942e604f80e6a16f42bc02a485d91ea217285ac0e7216740843dc50b180a6119c857c7c3109e2192856c35102f1240638c900490af215c42c8900a1571f7441dc905107542a6429843ca14f0d3406d50a58bca1b9a828c30d081e037c38a836d01824142851c4fd0dcd428638386770eed422638a836121114236383908ca13f0ddc20e82f708a1222e38a86ef202e1cac84c888aa13b1c2c198505182aa0ce482887f6905b049475547b58f6a20b2442c8fb11093d0e0868f42a1370c4c1f3836f0e160cba417c3390e5620bc84cc90511c9424e1b587152125203e46b880ea12f19ec3be48e991d623a2477c3b321151ece06a87b311dd0cce1898332a12b1d043bc509384521cac848c80f11ae23b2847c31306de0cba846c6770ef1422e1b5871506161bc40ed90898e560c8c843c82711cd42160868e9ea10723d43fd50818e161dea83fc41d08ad1f8647587e091b3224445ec8d711791ede3db88d90d91209e47d8826a0fb1edc4178338a0f72154406c8eb101922de48288b6a04f0ce481387dca05740ac80b50798dbe0d5a3f1c3690452035440788d70fc541de387833090a3214421e47e583fa18123d9c7b30fc941d6728848b1c9d41ce18a871f0e9a1b9a196c31306590cc61898330a0e33f4c3ad8fd0a0df1034836c739070b0c341c2506b83ba088a834c9051115419e3a0878ea0cb38142458e02a0c7195c830c1c90489417e82f80b68437071c10d505f90c21f5e46987d68f03156407b432b86260caa3bec7810d9a1df222cc7090efd115622c833d08a9417609c905b806a019a82cc289097200cc0345057918e217e471885ea0ab0d2c2285011806a4042829c81720a323ac419504f806a12cc034504d84f601a240cc8d71031412e014825100aa0b3c824c7bb11ea207a823c2ab0d59411602a87af8f7a1ebc42f8468a0870dbc22950418f7e40fe46988a0a07b175c0188468a077138c37350398cae12b281bc651095940d613b8684900f229c40350338ab61b9a818c29900e540be2af84ac80ab012c02a4073809a01ca816c37908ad40ae364888d205323ec46d486791e6219a813c905105d40960208072a0471ee43e2c8f30f89408647987e6a03f1fa447a87c6a03b232c45387c0a0371ef4402c8e310094066202830d07420e1280bc4db0a1d4056211874d0735404e26780868b0b0f842c28146a02312cc23a500f8e3e1a9c806c2190c25402e175805f051940261ad830b03c60ecc1915007847208c41ab4ca58e321c6c65250058b861832393c7150e4d) (ReplayFast.packedGroup 6 0x1b22437c8dd0d91154644c855090db225c2a8449790e2125a435c86f092d20de4368496906b21cc24b483390d6125a19cc837067120c641a8338900320cc19c47ab90620ce20e2c801038900363d5800c8f631ec400647ad8f5a00323d4c7a900194096263804d2049419e38f90668b57116c2d5478f8e3e1e3a275c45d09d511ce22d847281530c64054432f86260cba806c7212019184e3908612a0131bec80445c988be1722238c45b08e111e622d847888ef116c23b447588b611d28d3c4cf234d418e1389062994b1c54652501188b640428f1c08d0552056c04284a520c1478627685888483007412080faa3bf099483051dd84ca08028edc4690b96476611a8200a3af15648eac5c122a13d162ab8f44a2a312bc8a847d591c61f5405b51d38932128c2c442ad855a086a8e8c2ad06ad235645388d4a39f09940ff51cd8bce17dc37351cb88b6140c23c51c984ca0aa40e4824320c21294330839b010943b626685530b7a43b20e9c1d30169444e2679112a37f023c25b91bea38f00ac12f85d7208947163a38248a3870874303863ca383023c25b8139237f09a403551bd811e448e25b9122a377191c34b51b98ea615242c351b78996154c2de85a4a36b11a482b866ca363122c01591b109a94176257905ca36704bc3c051b190f21eec02951af851e09128d6c7070ef146ae22d84af0a0600dc23951a98cba0aac122502986721b248148830840f08dc1ab41ff840e004c0ff51a7808e0af404151a582d60d5a7a2c5550dcd1f4e7a2811b0fa53d1675a810f1e8920e619c885910711fa647a87e8a2df09bc89b50838cbe45ba44ed0831139171e32186410b8e184a8a6c6ff0ef13d062af8171229937166e28eb11d4a041c76d4dc59b8a040c08e8f5a9b8b3e1c0888f408f7723d43dd4dc39b8637141ab51a188ba12b28bfc45b006e11d27f0cfdd0eb63f828bcc24b202b0c5480a48d3940a28443cb8a0c914322844698860a2b71a8c8a2514d81ee44a600b8080a1ff1d843375049a0920b42829c2b706ad0e6e18a842107353a7e74f811b020a047c7554fff8576404a74fcfff024e044c74f4fff9d6e043c7a34ff7931626bc16489a89e131d8456d4e9780be247a6f2c5b50aed378618a839a9bbf0aec32e82448fcf1f9c05b88f30fa1376621a82d0918b198437342a3854612fc73542a385462312627c26f209d313621b83ca918b12fc2638e1a897b09bc249c1c904910a8e1518167097a12fc15184930112450426288c50102003c00b915d22863fdc0898f6c918b0a8c0b382a30926022426284bf097a021415d88c4917723ac45d48c5897a02240408085051e011402391410922123c7fd8ddd1bbe3fdc12b87610cde231446488f511a6207c45085770b5e0adc1ab915b01b206ea5eac65d048d124e25f849302423812411c84f1045232e0dc81b506f21142249c4bf17aa232c7028e8109261244742875d21fd232e12b88ca97ab12fc2628e82854712fc1518e6a92170a3415d88db8cba442a424c8db0d910a8e25f82a31d011fee6278bd485470a8c26384bf0922123c12b890b0ff63cc43b0811f1bc11fee62684bf02e21fec082811f1ed11fee626814904ae12fc248848f1bb219bc46288c911ea234c3fd8849114239fc2bc8435079e0636058818c989b095c26384bf0922123c08b8c4d1e621d846f0c66f1192234c45085770b6a3cda6edc01701f9313625e843504ae131425f84911d06313425f8dd98eba1d847fc4c4d8cde232446988491899346e00c82009217095c15184c7097e12447c98f090ec219bc46188c911e6234c3f38849121605240b88f45022642e2485c4bf098a3e5c2638f0905463e4c25e8125121631361e5838117a70aec32e917e921712fc410c4371f311fe645587f8854716ec15147d3820a3aa2151c4c5098e12fc16184bd092211543e982a31e6a3ccc7848f3704ae10d43ae866f1186232447988d30fce21244858149022e12fc2638553098a3cd469f8d41096e12f41e583812172208477f490b8aa612dc2d4890b079603fc2c685890e1245e2485c4b7070219748a284ad0d46282a410c13317aa257c07d8589095a029c384918285470a8c41048cb849a093c89b8fbe904312fc74042a38aa61f4c16184550922095c15188210cde231446488f511a6207c4248117086a12dc16188cb23421af2465cad717a63132410c4bf0f4b1d7474242a384ae1f4c1618455098a12fc25e84911f323e5c3ae84370cde230c46288c911e623d446987e7103e242c42487a5029205c47a284bf1b020b54168810b05451e962a984b70b521e0c3d287250aa616a416a82d1043a0a3c043801b095a436c3528c930c761c1c8bc47d3898e12fc24887d31d2e3ccc7848f3704b21d7487c91288fa7131426384bf058612f42a991a5086a1f4c6ec8ddb1dd2095489487c1114e2084168828f227205240b890531ed51f4e21a84c5098e12fc24882570fa605240b88de10eba19bc46188c51192232c47988f511a6229c3f3881f10921f0489482d505a2346c75481050547082c26284c70926123c1e583cf061a0d7420680e701460a8a6f0ceeb1bca37848298f6e8fa7095c21a82c3098a12fc25e8491227216a414787d30eba19bc46288f522991f4e22a8fff1bc61a8c3e951a589223e547cc8eb504ae1d7433788cb114e)) (q (ReplayFast.packedGroup 6 0x4042938c4b924e14c860458269264147468e8932382ea0202990c2a900d2020c24f801904894c262ae9308a63f15742ad85ea906b438441a531d907223c298dc55d09594c6601885d708d54c5e02084c700e14c5641d8384a62707e41965311895212f2818c4c920614c3e3ad85b50af54c361b08728a61716342c487090e861b9a211c74d08461e3a91cc02f24711f6e14180688bfb1f6c43a45eb8bd617f437353098cc212b2983c4b3229d4c162fd8202a60709a4036530184d201a2915c04f00820534006922aa5ff00d42598503091a11ca97ec5d725894bee2dd8586a5f312d4342454d8a9a430a97bc5532071474604091d101054bd63ed88a4a5e71d1c07e52f188c6281a977c2bd057e0d5a976c5bb0b11414e1599052a5d705d4974c17706ad474621291d0a5cf07c401152e5822a4b8e32388e083a7074c3d452e1857e44e28d2c045008e0d5a0b7c16f23494b7e4438870a45b153c0a6922d01cd4b7683e880904514b6e8c1902ea5b30e541cc878ea5af1abc30a86b2a5ab17cc23850b9829a42e403852d3813e02da968c7c321cd4b3e32b826b259b1aec34252cb8a2213aa964d2bd0f8d4b1e02084c7029a040c811c0712046014a962c6470cd94b0e2c387530ce547760e491dca583191c33552bf8ca240ba3d7c7af00a54af63dd90e6a577197481752b9848a0924109841f05814ac625c92b0a56f00d413b90dea56b0914009806ca56712e4144803300d94ac613b806ca55f12e4047828300d54ab685791eca5571f5c3df52a984a20152953c1cf0b9107660ec80bca53f4a7c81252a5854a0912951d07d0fba0352950c41908a143ce26790f2a53f1f1c3dd8054a53b195494dc6530dcd4a663878332a52f07f410085ff065d4a56242828f0c0e1ab2949c6550ca6494a948cf450dce1954256527d899e1ad432885f524f94a3e15d824aa51b172c234528b88b612c4256477b8dfe1dea944c563073203ea943c7470ef54a161358684a2ff12c48bf5283803a08028bfc60122fd4a0632181ff0ede49fe1ba832ea4fb42d493a527b8cae09ac1224305849a01520b2c5610dcd058604690b10562469c0b2816121ca401c2268304a4f30aec8315277917222642ee5275896a1a048d0c76f0ed23d148d086e6a4e712d42f885e51e8a16342c4876921454976328827d24b923ae09184f511d549c613b8068a4df195c135923aa4db1c44197526b829210ac0dd5269806e180423c52678d1242962f890a490df1774457886ea4cb12642528684a4c722f44185261810201141ab525f8ca2497635b8684a4b737843a386bb0d0d496632886b50d09495e26685a8a4ab0aa4831523f849a00dc3008657039248fc102820106e20cba929c4ff0a0e1b9a928c54f01d5493e3e2924da0c6492e1479024a4931f0c02952478bea0802922c6bb0bea1a12921c28f20c5490620f8de0a47f12c42fe86890e1211e291ec7090ef548ee25886bb0be61a1291cc4f508cd487e90f9230a46f00cc13d8064a46b1df455c5233892e1fb4918c09f021a039a917c74f073548b63f687cb00e148ae3e38070a4531c3428552278eb619ca912c08f04d248740098064a44713d401787eb2042217c44d9221a3da19963328578a43f46448f6521d84d246a290dc1bf2255486623a8473242f13fc38685e70dcd40be265902ea42b132c256521380e61f3487882cea42300b40f780bd241f172c2768478a41b1d6c337520b813e153c0269209051e01cc3e387e9001a479c0df9172a413091412381bf07021eb43f580eaa40f12f4830828f070201cc80f80eaa40b027c0735135899644d2900c0332401480e04791fca40309bc03251ff8fb6233282dc4b320b547f6134904ea16b072c85a51fb8b7e16928fcc43f107a214a8fbc6b30b4e47d630391f38a1a121a484c54f01d121164228908a3e319bc8f7c4950aed180e00982448bdf17bc30186e6a3db13d423551eb8246015a8f4c54f1065479e2a791e5813e03aa8f1c6c9108a0e128d7d1af204945b62e5863ca1c7096480250b58bd2183c2e450b1811a0ac4267808483b307643d45089894a0912828c8570ec941163e390178f76401601380549e830154000807297a70a64812490d801201c2482c64705321a5a47dc5bd0aa6132c2d448f9910e13ea47ac38111e7133c5e948eb809642c2471c04f2169238602590e291bf00ac82248dd82fa414246bc6f12111233e13291e29167132c8b648b18e324012306c7190c190e0e18683828a1f1c6c28748ab8e36405a396c7150e591ca638a87288e571c5439547898e2e1e223c3c7170f0d0e26186838881cb013c07240eb809e03aa074c04f01d1039e02780e680eb013403a432386160c8a038c04d00e1014e025805280af012c02b40598096016242cc4cd1e81211642c88449037216440d481190b22042400c8eb1001213e47588b08f63213c3d8484d909e21323f7c84f0fdd1f6e42787da8f9f213c3e7483791ea20da006c8f50019200e47a88028aa322ac2a848939156224a443c8ab110d1fc645587f0915f235c459481391ae204a424c8fb109121b647d886c838b23ec0e248a791f623e244cc8fb115d20f647d883c8fe724143f94897914e2432425c8a710951eb647187ac90d3238c434483391e620ca3d4c8f30f5121ce47988ce8d932384364487191be) (q (ReplayFast.packedGroup 6 0x529e1c084bca33b46742bb54a584d229c2a51c4a90045528695e93dea68b4d14268508984d24222a4fc03d029e01c295ed2bd10f1346e0078d1aa93b1f3446a8696a937090ca4cc01d01f5525e1908ac8a92b3fc487387bb0b6e50daa49c4cd0105524607e801d0485523e3af83caa91b1eec9d3511588964452a45c13704fe01920acc0a502b203da903c26f240d52261399487826e0192a42c26d20c1520e08880e6a9030a1c32b94628bff17fc2f686e6a8ff4ec49d346998c0e1a629b0c49d26c151f63b0864721f151ee260923921a24db2a3cc30d081e20e2a3bc3eb0ef951d626084d6a8e70e3c12351758ac60e4c8ba53c1898e4f02437c2710925193e323864f10dd51c632884b5242951be4838788a64317d425c828924b14a5602087c510ce4a54039508981160aa49908069001e004c8448082a6430aa424c849f0c064c82a36c2690972195c034801324b7091412482a724b551ae25c828b00d551a621a82d4a8cf153c08380e6a8cb00ac23353d5891a140ca0753c190ce1f1402093c100e214349ea546383920e3c1245461896a12ac33a858ea8bf1d4c335545d84b20152a2dcf450b0d516612f866ca3c303fc8f0511f84b2447aa2bc86321c219aaa2ac5f50d0549262bb92491149111e22382fea8a7031c4555451896611caa26c0272899513e1be80daa89b014ca25c7bb289321e49ef544791e21caaa22c03508f1510e2628482a88308d40ff543f844650f6848872a992b463c1464c51992a0bcc628543b85f61152a1cc7bb060950de43c84d6a86b170c814543386f2114aa18c2df048550be1738086a85b1cac44c88e6a2eb45d407d542b82160c8453a542989821352853c379214e114aa13c4af08f1509624584d4a8470bbc22a5421898e4f02a0fc4c3009646c2a0cc5c12831507626184d2a837154c0998588a727154c9c954198aa61622a0bc12100a550561378068a8270484a08c25b00b1503e257847094f729ec53e846315052b7e56f8ae708c62bd2a06c4b7027201aa9f6c6ef0e5131b625b813d00d90ef638a836d018220021dcc5ef006e11e21d6c3b9077a0eb46364c419882310c5c3839f1715310e62083a30752310a625c09f004e4fb40754c41971231041da8c4aa81704ec1fe540986160ea446b481b9036230206cc0d92801501e0158054a80b130c0395403a6ee32eaa00c2b505720d5a9ffc5e70c1e4a9a9fed31d0e514fee43b84d4a7f321dc26b53f78f764fd643c84d4a7e742bc02c53158e72103c98a88e4a7e31c8c38e85408f5f00ac3d753ef862e073c7a253ed8fda1efc02c4fcd8e220cc27d0c26104be3e827d7cfaf1f9a096c7d44faf84aa09447d753eb8a0a3d129f4c4c309a94f9e86884d4a7cb00bc23353e389aa00bc9d24ebf84b2094c12b8ebea61b1bc498653e1907623da85bc02b216e119a9efc4bf09a94f7625584a30d531c8438f86a8a7b712ac24e806d00260922655cb7116ca0eac5b34c8985a24ccc8124c7b995632241d58c7aa7b3191c2608832a7af096433753d5829216929e9c123274e4f468208574a79f4ebc24593cd90f2217491c4591808212122c5c58b093a16429e5c10304b2015a9e4c02b26ad4f1e81f857aa78b04f413f806aa787004403350f9a1f201629e0c04109054efe2af815f0b494ef68f380bd075615e29ddc7610af148c62a79230a77309dc9dbc65704914ed6450857881d3153c02591e910ea1ee43f7805901d209341c08242a767119c4508574a763432c26b53af89164d029d6c49f093a0e3c9d5c0fb2753007412453a7804e048c02953a5a1a2119a9d1c111274300ac0295221805613d409180530f721ef43df883310be40fc910444186c611029cfc38f01f54e761068226a0f71894100468b8dda1c9a341c683093e1a2a10bc02321f6085c1ab4441845241ec220539b8182060c06a47458e861d142565399801e006410253978916134a9cac45b095e12b29c9c4b7027216229c8c65d23bd4e3e3a08776a71b1bc4395538b882e37829c4c1ab07ca114a9c3c7350f0d4e167c5875b1f194e0e21386a320cd4e0638587471bc20cf420f906306594dfe3ca840b087d4df61f990d4a6f703b41cd5379892221ec26a5377898613543e78072a6eb19443435373811e01aa90ac5532429476601b81c90bf647628e4c02904be0152467c8cf23914dc613281c9095615642ab906104920a9c6f0536f84f601b29b6c5b109a14dae2c485910a921d4c9b4c833118619ba826c03320994d9e45d888f0c1a1b1c2875365a1ba168c214878ea6c7203c414535d84464d742ee41bb811a059c0dd41618d72058299ec55326794d862558684a6bf04bc2ac8588a6bb2264405535b895616229acc4fd0a0a4a729a9c6bb006a0a0c2f99352a6af0474029535582724aba9a9c06d08f2160c345535181b2035c1ab534f8222153c2ba534d8e3a18ea94dc68b0d0a1d0c94d534b8f5a1ef29a4c5f324b14d1e266816701011f3e3e78880a68b20cc43b522b813e48aa9a1c14d00e14d062d984d290d321a443d533fa196014a99ec4cd0b494cee336901d00a94ce62d78540a66f432c02a53358a9e20da858c1672161495e0b39256a6671f1440e53318f8a4c5a997c6510d5d4c4e3879312a65b1974947532b8b961d4c34453298e8e3782993c5f3091a4042992c48d0b96) (ReplayFast.packedGroup 6 0x49c6c24cad823604746e0416b8552495435d808d197e05ac1cdc5cb19fe33620b5c2a924aa1aec0468cbf0cae091400c824706121a1434184990e8e021c210839b02d632b48034cbf8cae091ca3995a10b96353c17f821d197e332a6a7c30b07ae0f541e88687177212d46a74cbf861e0c2c01581eb100e1f0466294c9197d568618586850d0612d41ed83e11772353ead08d4f21663612ad0c11d02063592acfc61905fd567625a877502764612acdc87310ed566608480e4ab2f00ac245957d27bd56562fa8da0aaff195c1548687048e0f5c1815483a19652d242bc79510ad51f6130947ca457131c9155219891a486285cc101217148b6083922ca43f00bc90f4f4189863d02621c111290510fe3cf843e875b0eb462153af897e4eba625c10918954db6260936ca4471254911510180964402843c361210d505e0179416aa171bb43954fa184b23e829a9c4b926a5233e04688cea7130dbc9c4524584fa49120e2c30f038947b601791eca347133c8d148d78616235a3c3c41b0f0d54261b0950aa2bb02248ae550588165412a45c08f291516462638590a9f71044a7d546384da518a9ffc65f27fd4f1625b93c4a3b309948ec538187b64e029c6c36127194b2e2ad92caa3cf04348f35117899a445aa69c4b729a553be1f294eea8a30f9ca84486f8cae21baa22c03528a14df62599444a54f197c9534fcd86e63f3285ac70b26f9334e32c90b48f9312943434305860a09d432b957f0f9212d43ba86890b9617d4669957719951f263e4957f860a09d432b86bb29d2559c6775577805655fa954c48b08d11f26ab38db12ace00ac0268311061e010426387a90f921ee414792a92aed564eabe84d4a9d312d4a7455918d12107c3b782c1067e08bcac6c32f03fd55f686884688f930134188830f0f5a1f240394cff8056096cabe8054860b33fc1825577a0c6368267fc02b009a0c4418780410f521ee4a0b4305ab1a36a4020802b009a0c4418787a919fe1ee41824cffaace370425a802b009a0c4418787a92aee1ee467f92a924b2563e2fa8d90ab1b195cab38dc1096a09ac35d86850b9600ac0268311061e01043d4885b08d2562e2458e6aa9cf195c2de84b5061a0c2c97b85a9202a21bc4eb83330ede539aac4c4ed079a1d4c2c75587825e1564ab6c4ed2ad946560158311061646549d0558588760b42ac1c4190581560632b87750d114b362e592ccaaff4aa4128957d8f82201cab4557b896a1dd432b8686aaef0134188830f2aed55e61c793a901e955de3d687c92061558612a9560aae70aac18150b382224e8c8599572aaeb0aaca39557386220c34928534b86220c3c015934b274105760ae8445037155c60138052aadf1efc873556d8b7a1622ab3c02b06220c2c9d384f52acd4ab601592ad274d55ae2d884d6aad30c3c185802903d9559e0919195a32a1ef28f0d46523c24e82ab2c28f20c1437e01a90deaac713b405d5561861a0c2c08d955f886a0f129e6d3cd26814bf612992fcaabb154c97d555b8ab204d42c7555782be555aaacc26707160a9c12155578abe04b407b5555914a1f0c9d351f38c0e47cc2d250afa15e47aaaa9c6130c795546a5a90cb29b9553e43c93e8aa9b23a441f554b80420912aa4c48b2079551e07b84a301015516044827728194f9e9f3903caa874f9c91c52f98cae4be2aa0c70524fd54fe13e865724891d963db88f70ec954f6256916988ba45a2a9dc08b222554e624784d2aa6f123489652d382024b4aa9ad4bb204954ce32e86b9208d54c62e58470aa5f156409791d4aa5b17cc9ea53d38a924f4aa95c6570489506e2f9940ea4d312c4934522f896e506a079c0f3245d54a60af80f8aa4f09341225525806a140ca28552389864d02422c25100b11e1e0cc94328d63104439e8385108a1e1a355c6b1094a1aaa843d50b210e4c32a90c08f20b1547e09181211cd9547628985a4a7230aac9c848578e6a215c9bf551b8e721d9274fc109021a3bb26e2ce9f1b89546638890d4aa2f1bb4a8ac36b0e51544e0f18322aa2341a447b550f8b020fdaa86c20b044510fe1b386eb074a1ce421f885790ae1d8aa85c6f1064554261b795078e160cb2a82c7950f131cd43c455038e521d94a80c8a711cd5276264949ca9ff21fc26b501ba03607b2a7ec5bd036d520e2a794832166015aa7dc73d0f1153e61b8870f03ee0cc2a78c5cb0f5d00fea7880e6807b00f401f8800a9ef106c22954f586ea1c141965295898e4a52a79d1530f7d53c62478070a9df1c4484754eda17e2022a75d2ab00b153a63ba8686a9cf1c442c3486b90be21aaa72c925004543261bd90c8a2bb056c095915d00ce005c24c8080a9c7086416054e187d21152a4ac4bf2929537e09e858ca9bb047402b54db8b5e16a2a6cc2cf06c60b42a6bc27318d953561278dd8a9a704f4a5854d1826601b2a67c029255153362ac939ea9971dcc37354c98206014a888c559026a4442a63c09f01c953161ab90530716090aa61c5b128fd028e05180c101cd50b6a1685daa983081431481fca97f0c9411b81fca97b093ca3454bb851e459aa5cc27300d552c601994b0a96f09cc03654b58b66135aa59c4a90d6552c6142806ca95f1a8c35e548f886e523a1a8c351047545062668167228152b61b9832aa9571974359549da93a01caa54c49f0491)))) (q (q (ReplayFast.packedGroup 6 0x294a6dc48b19d102962458e051d02397c2308e41014a41d498c85d709da536c27a8e7ea9b7094c2dd84b70aa64e5c2c485871cd603fc3a9843506420f3ca68d153119219ca2fec4ed09ea39fc2dd922e814b3a040528e2f009e4cf473f854f0bfa39ac15182570ec245bc74193698c8e4da22fec0a51c5e0a14083854f009e00cc017809f09ea47b42e581c922de0814741831b0c8e13142fe80bc814b00cc0b894551cfe47b408c85cb014a39ac12b84350ec20724137916f040a3a0c18d8647109b0f3c337884d119902962af8131050a45c407b838d014a51861038f86a4370e0490d52b5896e04f413992b4a8ab12dca26c133229d4fae0838574a6f712dca6852e783924b9a99ec553096e16ec2668033039209bca69914f00d24dec99e85a92a3a144480a80a9097a12a4121807900454dee13781c900f6458c121866126f54f6e027854f296a4f6443b53978b7612dc2a9813d0b11081e1178206a69721fca5a53378c8e21e4468933680c3157c0b884cd0576021c0428017003603dc030913ea66f1a5c26b878329b54c8e09985590b1d4b9e1c7826d0485086e308821aa55313d42ba515984e60e3c09893ad27b645640365291907a1eaa942c55901f14a0e2eb82530cd949068ca85890ee63d128cac58d27d6162a859c2af010a106c1814f47821204540918f46a15f07ec973509983fe426c1834f8780224a0a6f6c313062e08126edd04100b1374e02293229b8f153c08885769b6305c46ed90129b5f127425586869b53056c07c4da1896a1a0ca3086889b37048c0908f869b23112c7394d8f889a08e41834d8b850236163ba86829aeb42bc91c4d73a66e13526b7ce490b62390a6b6c657250932be25a8775195e355614094e89a9f12d494847c989321f226a1c6bb28a934f61198d4e9a67195c15482469a5f195c15494729a4f0c6418a80fa9a4b3df40888f3e821f339c0878cff849a32e6015847b80aa0c263dd830590f205ae24593de821f05ac18283091a5e33fc6998255197200ac69e865700aa1f0442595671a8612d423d810f0d12172cacb447baace350c697825508f533fe18483051972559cace8d42997305ac18283091a5e349c67f8d332ace350c65c8d3c99ff00aca794cb9896a0c141848311061a00ac3ba8cb91a4a040c02987b90f7a1eec810885f10f2154c075848f0cae1a242e584d708d616bc84c4cb9aab613b46c2447b86220c2c0159587024253ac05e43c783923702184c16b0612172c67f83c70612172c0b5847b091632e22abc70f21a905962b18164878f155cace83c69aa717049394caf895616322abc3090aae172c0b5802b08f655dcac7825500aa1f044258cae997355dc015846910ca217c3e1887b00aa50a412a8dc7226e36422abccb90612172c0b5855719ff36bcabb85f51b35155e3ba84b50b9605ac0158cff1aaa155c3de885f2551155e2e595770056014c6a981030aad354e2fa8d529aab172c3ba84b5005604d42ac955b0b1a13b42d7846b10be21ecad14cff9ae633fc6aa81031acb122c3d74cffaab613b4ad64cb982d60f1cad04cafaac2155e2fa8d6e88f7172c6d48cff0bea363a1e3c30902d60f1cad885cb2aee559caca43c78612172c0b58db12aee5204ab38da0861305ac0158cb91aca12d423d8d8b061239ac12a80550f82212c6ba83c6861305ac65c8d6508f6362c25a802b0612155c12a80550f82212c1e3d5af021f0954186830b0ea60f341e3810f086e35b22abc4b5195e195c344876f0aae1da46e08021099a40e22abc55727de37061249241048936de10293810d110c260b58cb91aca11ec6c584b5061a0c2c015812f0ab20c2412a80550f82212c090958923290c266b2855908f6056c09780f7003a00440ac816b1972362c25a802b06121ef442f85c10b1213b42458466861332bc18494cf1b22418c102820106e2414a6c5c4b506220c340158da91aea355408780530f72408407280eb0292152426694e69aeb04bc2ac81212ada465223dccb902d600ac23d8daf1cd653cc6be447b82d611ec186830b005635d412a80550f82212cab08121078a10dc6c54d759aea439c3dd88792b4a39ca23dcda91ae6046c6b9802b00a61eec43c804b269636dc2db944d08f64e5a6b2ccb902d636c4ab3802b1b82095402a87c110960c341858121078a10dc6f64cb9ab0232e26afc46721a2136265cccb91aca374c85995b51abd3596ada956706220c34015804b1aca0424ad455b5825a056cabcc6572af156ce00e80f49b63559c6d855b19aaa42cc6d84cb99972560625a9580ab5f195c34455ad9ae6361608a91949973361465c55ab893a569e25586889b0b559cad38d84ab53014c3dc902101d6123c8d855a78056045402987bb10f237b4ad2c5b72b47122c26c55a1aace00ac6e08db11b0a53ce12a956129e6015265cd5671ba505ae182816b197155fe9d88052a99313340b38084a69b005401081fca4c300ec872c4cd010d353e19281fe999712642528688865b1c3c1964cbfa1ca4982656c72126990e6e1b794f682d7195c15482450032091c35d816b00fe020c18083030836126411c957f0d0e1d1c9c5815b08a505ae92a8ccb0cae0aa4122801924aa1aec0468cbf048e05ac17f839b1959336608a87ae995b0c2c3428683093212d43a39451010e4dec5dc8cad1aea) (q (ReplayFast.packedGroup 6 0x4da4ac09488a6d339ac12b876105464da2a43c033290d4576aa3915cab8f16f42a988b2a2870184ad680892b8e133c8a155c782ce0182ae2c4d11d01468e8d191e6ab5f13340b38086ab5b13447025595a8c60e3c09684ab01f143662c6850521b155b6323923920ae43fa886d09b036d43b60238045003216fc0b38cd3099e43b42a985110b5222cc3c58357040e1b9c2fc910c89a3122c26850fda1fa19ca2fed2310bfa479a95ad2b52471551e00780110112056c0959546a56b218481f85758a9e13d4086857489a3018495a808909a2537c7318e652b0245748928e291cc2176442d9238a90f0a14a4344d1811212fcab694df09a25606007934689a302248ae9125291213440448069093252248ae81670b7e4d1c00c95ae89a3093413795ad09a240f42eb959510c6191c87095811ce1134672b8e271c9a013c2a784d0ab5b3a24ad68e52ab5f01a424e849f0b5209243a68dc0ab371c8c38f85a6ab031d84339556da2823a1ca6f8e8d28f63a3aa6fc0890576532295ac46120ca4ad28ddd59b2375193e25f95428c9b193432750f7899a43daa5fc24b048a0a341e983dd03794ad695a8e072b1252f62d88e0ca56b382495a8060a67b056c8d952b58b8213340b390ed0aa616a42868783097e509443f887711aa219c241803b010e0a3c15d91bb1c150ace387832e814b5464197870b0b15027638e854480c3029404e8061056547a682b8670a3471914a534cfb8c8e131441948f58c8e131441b45fd829223d2030c5fd10c6216c7408e5f00c243848f494ea80c317f44318e811cbe45bc03045fd805e119c740903d1ca217f499e92391cfd21c612b84d18ec24da2159ce05013b0294159809d23464ad426845518aa221c2268ce3b1cca1304a5e8e6127ea1304323855309a233ec72544d1896e40f401885d710c6217c8da90e110f6097433584d11cb61d4c2d794dea97b13049e64cfb90ba16ec67d93e4a56b027495a91a2a7cf4f1c43052b5897e45bc9f38e4aa40b144437351a3813a398a67dc4ed19f5451e2d88f9c9bdb127c8b141cb8396172267dd22f2679087e2a485a8813b027467e8cc9097e135443c914b218a087c67a85b32b7e3374a558d0327b64564661421fa6f2545c668409d813a391410f93791c71087e10f8e4322de391c91c8cf790be21eca1445d9809e56ba10fce4522de391c32394d31c7a095ca148879218a19bc3ae8e48813b37b404e9379043e13642db8e58843f00bc9bc8879218a211c42e8467247213b4729821f1cae191c9cb8e4d04ae19bc3ae8e58843f12dc27684cf0576197495a8e4d04ae10d408b855325f6451a04ed1a31d1a50a443c885d297e3954018942910f2217423384ed08d217642e8887f21e2211c2848cfb19ee13cc9cb8e6f049e10d408b8321297a53541e283cf0442087c14b873910921eac04e9580a3474f7c43c885d297e12dc72a8879108e1fa415d865d256a39bc1278435022e0c841e2838111e6468c0a485490ab248147194dedaada45bc9ef887910ba545c6f684c124723a226f6c02f1bd9570e12b94c58ec251a6323866e9bdb21e443f88772a2e2354878885d08d2172c6f693cd28d239b26f6c4690b9600cc1428ded24723a2432381c9220e56e48ac822f1c625314027804527b2152426681750a2616b40438783051e1a5aa34c25728d20874883c03304de441a97dc5530ea64beaadfc2570ec247c608f91f0ab0f334c373556da2de3a34a14887910ba48e47439517896e453c099933ca97f48e474352778b8649dc30642b3996e37fc1598e09014a4de46fe5339aa2e460645e88ec856737ecadf8e09014a382ca14887910fe21748789181051e376470081c9056e0acc13684cd0132029499c928d846e0c94a5f81ff004a4a3299cccb31ba60d5a8c0ce0b285222043ff887710ce21e442e884709820264ac3803b090614342408047008a50a444087ff10f2217442390c50c8e05240bb8cb3040e003c01784690b96346c126866f005e11a42e593e509da07246598357040e56e439882031c020dcc21a956d26724602ac3c1c9010601fc252814920c2092c126826d0702561aadfd5bf1bf5570642488b9116156fe15d8099099e02940419139003244dc895824d04da0a8c26a88810ffe21e442e884707020524ac3d5871c0156f645b95bb91ca1caaadcc1c904da0c9410255b7a0d2143aadac6bd15ad52ae267871f0e420aeca5555b187de080aad7c54f27b156b63239594ab53218cad2d0e10ce556861db9086ab2b00c42eb82532369563e0f9837107de0caaac4c02f09ea357aabbc6072aed561e21a956cab03034405a502ba07a217c43d816a8903133489c4043890a1204349800700864f6439d902aaaef1af431e556da7ca045c0c6c18d078946061d891809bb3095c6ec556784da44daab0c02f08d14de681e80310bae094c42f93792369557e32391b4814b0294a73c48b19d90296a73848b014a216c43190e11cbe3a04ab094eb00c3212c8708e411ca2175c12980611cfe489c742406180c238bc15d865d096e154c95a91a31cd60e0408083212abd558674090e122de47a67418647098a5584717933d009e47a473f5561a2b251547358e7f21ff095c87f5129899a05c489480fca9e71d7433754eb9ca24bf474154e789163812902c10124094fae2a793ea814b) (ReplayFast.packedGroup 6 0xa3c3dd82fd00a6401c084815d1c4d3796130825f1c99363e1518261049a0c1c11a8d8f0d7237948518e731b220bf414791b527d23c9c7488e8b10ee05242ec95951c6d46d64758ff8a1470c1c1518de5046a0934015804b2146112c17e828f222a130c9f48f2710f205243dd885d00a611a423380ff0b96199c7c388370a9203842b480f71c6144564758e7ea147363c35c82611cd639c4a3d8e6c9bcb08d412685c11bca112c09d911505fa06e41478149084a3c9c6a48f3586260c541fb4f2789864fa43e780749bcb09841268e6b27d24bf443c828f26e21eec42e9061093e47826c7c23504c24a14a768e6a9a8312542b942a3860e3504015949305453506183802b29263a146a0802b292635366ba8e7e9a8300aca4982350b823504735844b04f204ec88a82fd037210946748d4999da0a949a84d47a9263a126a0c02b292634fea3e94ea90cb191ca75451384ce2192183c3070a26097c70948658d7255ca289c3070056551c78885d72abe3cd435c82ab23763c44432903c860f00ac11a91b5049a098418386b91a8e34fc6a08f37298e39ac0e4844b2ab20bf415293511a92172c234886321c219ac3ad85131e613526735824d08960bf469e90a3054a39ac22585c12749351e130824d046a353470b844b05fa351c65d8cbd054a0a9ca3d93510a2638726a3cd471a920a9415388eb26a2144c79d4d4d849a08d46a58d4d1ce636440e482fd2ab20a9447593511e7a144e2e09114860f09841268235250a363c18383011a6e34d47358445051e0aac1528f2706ae37943c185bf0a26058c2d351b5846a00acaa38d3f1a823cdca6391b51aea172c79885c129d639ac22582791a7a04ec88a82fd03724e647c3842506ae0864adc94eb1cd643e408495571dfd56e63a995d10a6614c431f55779cd653ae090875d21f1219601588650f8653aaa82c5cb23b953b61268301051e4bf28ddce6b089646eaa75c12100b1531e32393911e694a162259284892312443375493898635caa44c15f025a0e3c8b85399a73206f2a3ec64727223a0a9d2cd3f1a8239ac153911502760d5c9ccc0c9037105960b280fca677057caca52fd80824dda974c4ed25c34e9426a528584f20c1a910c12728f946ee1338302a1db17e438581fea14723ac7984de5a85213048dd4db1829206da56cc7bb10ba4782534c5052145231608e87a58eb6379234bc7170e321a4a34ac24b21062312240c64726750b3e2608d728547471c72842978abe36c2030d48900c2397a0c6c099010505d6097928480c30634a4494ed00c200aca2e87c121c253ac12c8e83098a191c96285cb02ea235487882970912118c151828f059e1a5410e957685470964a2e87c10c8e43849eb92c50b961ef48c982a304da4b9c7178109013e56bc05e831b27310a5e12c802b28ba1f04870864727ae1d4c85b8d7509da39fc2e095d1054505d6030802b29da51743e090e1031a5224a75806129da52240c6802b28ba1f0487082591d064b142e585d30d2e0a3c14b829302e90a8e3d28e6a82eb339c6758e4100a20264a49800f008e0a8c0ba8480854707241ac82372b721cc41018e6b06de0dcc21a8ad914d21cac068931c831b53b40c682a300c200aca2e87bd10be522472885d7263213b432e82bb2912018402894c92b5e4ab403b80191cfe23cc12285c1051a0f7cae8432582461d6c87c42a3831a0184a769489064a006c26780510096118489b826d054643b425d8e7f227e152491050ed99d233b400790eca21b04ec88695d0864b43dc0c642bf848a0f74146418d80c2014404c90f3031a53b400c806100565224a2e87b92042133c0288e41022a0aec89592fd22720e047178149298d0636a44806100a2063411b8099234e133c6768ce902ea44e404082bf008a081a0bacce902ea4ba20c6c325291253b4030802b28ba1efc3fe87bd10be464c3e0884b21e2014404c82591c820454879800f00324b8423582bb1c82133c89c8149225644dc13683811cd610d40c652e19c82133c2e5846304063a1418d9585017a0a3c04f913902e238ba192d4ed00c2522412c88df0056014404c90f300a202648d384cf008a0c9411b8ce919da4ba49708206864b172ca2e87c1109643c400c800f04060c6c1898d1b008a014404c91a7099e096472095d9022a44e497483251cd6541448552e999da4ba2aecc28f1c8256147425505886a465aa76d4891d014bf632e912b048a0e3c1464697805651743e088d521e2438412c8647098a4bf434b93d729b20b4434a82cf2a0a182ca768226abaf1cbc37355d58ab203f2a44c48b291151662eb9458aba71c1c302437f864a0dfa050c0a1013e1542a44d48900c2574c731954704be09847258e5b2b9238a425f804b021246c2ae9c0612912012c25f8e3b2b5b04548d8548980c200aca4495acaba304ec2c555ad80c256b472a95cfa7be432ca6755cd8cc20912ad6d5ad00c212fc01584d510f21eec02a805304aa39bcae5c1091c6657260ad9594ab8b0dbc1ab55ad80c212fc26a88790f76439c7225581a7ee4012aa3c02b22855226a25945ca87300acacb93df0b9621e4a1c8200a7bb16dc26c5369862a0c5c8955143a8960152268d3dd223901862688e5f00c256b48ae84d11c5e450c03095ad09a257148a09368a43f153c90f5369809e02247418e7f0a9e))) (q (ReplayFast.packedGroup 6 0x19029d2c313062e07f29ccc4cd02e20202985c149262d411e32e904689d713b427552fd8056478602987bb2a9d452635c82ab0601443686593c8a16f04d4a664d759aea3872821c1211c793cfe1e884528ecb401c18044e189c21d926f0c5490b1933661c79473048612aca4c4abd8626571246fc2ab2255144e155914885fb46a400c901282ef09948ef8d1b094a021a074c11500b103960728abd01d6390417e802b099a471c728823519b205dc04380e911be015418d85cb0f82346c42582791cd6046c9428e8482ef336455e82fd01d6390407291c71ca208d4015817702e238bc08180590f7a217c23484670b9613b413291df0392090c0ff84ab0cc237841ec85131a9903a600c800f005607f410182790b9639ac234811b27e5039655e80eb1c820bf4126825f04c23944735947d27220aa48ef81c90486556408a866107021e3c1548e6b25ce38bc04f91df095612949c88e83098a03940a485a90b764452072c2a923be12ac24f81c9005603a40728e7f0fd61fb42dd885f0f7e478266cc2a905f92af617e8abd1e7e471c66c802b00aa1eec43c93dd2722396279fccd9005601543dd887927ba0b3c7484abd957a4e4407591c71c712af60758abd05f93366a50825f01d638e49c88abd9c8e1304075802b238e0b3c26a8e3904c221e471e87bb05524b9c02981091c49086e023821a8ba7042479f42fd81d600ac025910d05fa386c6758ce7238e3944a3e8abd11be42dc02a85d30b9a1f043dc90e10f8a219c2639317284220cc26d9453111a212439b866e957b39041308e6b25ce4b1c71742fda21a0144075809100563364a4991c701d60b0c015824d208608d418082fd27d221e442e84690b96174c33481ff21362af45718aa30c62082c8498b06a08738e495e93e899b303ac8868051012200ac7088cd900aa1eec43c93dd1c45336607591c71c2608d4708824d05fa0724121841719b2172c0ff83d120854436075828f221a386c720928d898e01049648072a50b1d7421c83cea21b0a3c97e84bf01d6384487ac04b2b5942a62458e84a1470c5418b824a9a7b1d74a3442af84f234f20ddc08d29920abc2df81672b364d1c02384cd037532fe1b5943e83774d4465f844d037503ae0758d8f811a35ae15494c8919f0234467844b05520bf2114c827215107a66b48d6b06ad05763ad946881d703ac9c88d8f1d0a43d40758d8f21460574015910d0f82201c114821d03d207bc0df91a904ce0c84735422982ba03ac6c790a321ea44343e088070f7a217c98c87b90f8a212c87086b91c364a14735875d0ce219243258e6b19d655a4161802b204a0a8c27984f906421edc0f783cf1012082c1b18228a50b112c8ddc2ab04ce0bfa886c15d280d43d66c78e50a147175c7284f1184ce46a2240c44b02760fea075cd8f1d06363c015815d0c8e3a141928e7f09023c4413c80eb1c353c463238e6b29d63a126a4c8610fae02fa240c15d1a92099c01584811cae175c7488e7100aa1d746a3d5a50f8112060ae8d4904ce00ac6a385d70901351e0ae802b1c9a015472c8d470f8135260ae802b0096363c7288e831d0a386c2eb8647099219b446188c7119a20cc42f87c32632016427680ff0ad239fc2e0936b2aee03fc9d681091c5d351e32390e129e5057612f815d1a924e446a34d4984c235246c78e6a9a933524126802b0096363c70d8e8328fa3a1426480eb1cfe13d43ad8123267638bc2a784971bcb40fc2bc40eb99da33a474184c9267603ac7174db1a6a206f26c7c48b02b903ae2e0813b039255642258109013e014c3dc87c5204203ac14782a500ea4d446d840eb8392418412184a501d535260ae825f1a8f118483a430787b6092210fc7531abd03ae1c0839101ca03ac3c78149043d0a8e0908e6a82bb471c0ae8e13046a05741518261049a00ac0258e1b1c46385c9c88e210c8e1304a3d84d51c3a21e409d87bb10ba20dc02984690a9204242e58e0f1f0e4e7a0aec2a302ba098412691c70056012c7288e4d09864fa443c87bb10ba014c234846701fe199c27688370a9215a472985c10b124eb40848e2682bb0a8c0ae8d49098608d4130824d0cc600ac02593e910f21eec42e805308d2119c07f85cb0cce13b47c381ff106e15242b48d8f1a8e0b9c08481c920c24b9c121849f060e38c26a3c44b0a920c4c07f82ff195a0a3c793814901c203dc7188d47054a0a9c9a84d8f81fe39b408485c11c56162c94490ed0ef135261518261049a39aca3e911519d233b42e0813b1a92418424f84ab0cbe490427e930a9a934e4474184c9039255646768ce9089600ac025828f054a35240db814900ea1f1c3dd885d106e014c946854902120d5c0ac8e2e8a2707248308243093e0c1e1ed858e8547471c15183072a8e3c42183c02b22860a8c01580550f82438485b84ed298e144c7358d75060e3cc2289c2a3298e3cdc01594ea854700ac8e382a329263942151c5130545357e2e095d09a8f170488645138056524c02a87c121c242dc2768d4d28fa0c1e2e090f52ba10a8e0158d4700aa1f0487094931cd651f4a79415d8546097c183802b0096363c6f2844b02ba428c72c8e530b62144c9f48d5f1cae21e443b93d90f7615a402950a382ba097c4758fbc82bb3794225825f049a00ac2e0813b273206e40a48e5119a233349f48f2710f2) (q (ReplayFast.packedGroup 6 0x12d46b685cb19ee11a26cec48b1d6e51ec75d42cf91c20b3c697c04b098a56b2167c8e10916039472286bb059e09347938d330cae34bc1c08d551c4a390c91c919123cd0b3e2458031059d2386af588e12bea3b0c7bd81151b3a367c246926f1f7e439c3e087bf21c240fc8cf824d04c239ac1548fc12bee432c7de55f7abca1d6c2da85cb0af613b4301519f8c8e57dc7de919f27a957de0ae8fc0a8bf172ca2f55f5898a38e46fe8027022a014c3dd887929da3962af8d2d5252648ea865c4af0a06432a301c47108ee127c30154d1822e0c8412e875d29a1432e9ea85e708e60044af748e1abd6432c470534b8cae4a2a865d26f21954bde295864305d629d296fd2df09f5463626692f6a1971314865918d196e37ec7048cb31c0e57c49a5824d05524f6c6fc95f3871e51cc121849f0cc2004c90c534b898a4d2c870815d1c1957c67038dfb098a380412e876128d243849a5518d898a57c4014864704be463472183251c9146362628115231a015aaf8ce451d0e53c62d9947ea31b1eec43c94ed296a3a2a865c68d095e432c65b8dfb1c1232cca788e010a0655743b684cd0aa616ec9ca918d26ca144483c55efaaba4b2c83c54f184ba53c4a148879218a461aa78c5030642045c12e8489281e172c96288c922a64a1470650cb898a57bc2818029009612bc262864704be53c407f936b0b5e432aaf7ce4521ce1eec43c94ed1d1d53c6014825f00b21f048709187a58a172c9ea48e1abd633b467488e11d02461ca7895db896217cc35d92d509fe576aa78c8e11d02381401494f1283713b496ac4b1091a4b528c3c5031d021234a0d48e19c823814025825f01d21ee467d9187091a23828c3ce051c82097c07487c11096045473f854f1c5e13340b895ef0552099c1c79187010d57be73581470ec20c848b8838107992386720825f0c8e0454281940f0b962382af6d4ed1cf957ae73a8e3f1c06439c3dd88792bd351d4af0c5b71cf91fae84487ea8fb712e43ed55df8e62577a943c3e10d0543960a490e48fd739d4af09287006239047408e05022a39fc27a94f1050213d40188d331a5e0e04717809f0a9e479c62587eb2326217c05e81e323d953c67028e41022a39ac0a3832129e21ef48c980bd0136027c717855f02e203da943ce752bc23a0470294a11d0212d40188e6b0d76096c9438d6d037e172c80d55e78a9e041c3d24da18eba3682af0ce752bc23902af2c75b2581578672890892bc1578e1339472abc3175c3238e0504be045447054d1a9a24a12aecc38f028d56661b58222aaef1d842bd4f358ab204d479a555b8e160cca467c265119d551e94e94cc81d3009c07454f391864b12699c26b1a6553c60149410a9db16dc26b54cb9356077c4db54c78dba1de2865c055219651d20f6c32103d9526e013802d1d81406e090832120360162a0bd19b25894bf625291de9ba713346e9503d99ee40f2943c2a924f547860848f5a9a4b04746924d3780561eec42e805308d2119c07f8d36a21b44349d75115813e566284cc00b03d941e63b694caa087077c46b4f3b84ce0912799c6d520f13cc69d880549e4f38f412d8e389e4b04840848e2a9e2713b4a1f4da188720f2a6c5c55f01f508ce153822d846608b41ab490d829a2434a334d75837e1ea26a6c46908ce34de2e584ed1b4134d613e8d36995f32bc79986bb005601543de885f08d2172c69a94ed1a9934d66579493195e3ccca798d74995f3ccc35d88eb195e34d473581210f5e172ca768e7e9a6b32bc79994a1222932be7998d35195e362c97e8f05822a410a6c5c8eb049a3ccc35d8d8b2a3e39b43d7825b0b96394c341823510de43b49434d8b9e6612d435d92fd1ada03fc0908cdb19ba354a657cf331a6a093435d8caf11d600ac8f0865701fe042471894732af20a3c0a48f269a6f1aec11a85f52132350a69ac6bb11d634d479884b5294234dc7354d3591d61aec6c58d351c3a3c14aec87ae9e0b04540908f049a6b362c4758d351e4a096ca0b8f130f764e4443c8f3a9a6f0484abb4d35896a1aecabb824d0212048477d8d371a6a12d435d86571ada1a1c2f285f10ed21b9c05391b382be46ca6c5c8eb29423872657cd8b29e232baa05d2cb0dcd3cd61c7949a9e670394799940b1c8a439c3dd88792ab63a02799cf351e660394a498e809e673cd407295471e653cd6a0580e51e6a23ac7434f3581ca3cd474080e50056578402987b90f7621e4a6355e181ca46260908e6e9e6b039479a92fd1d013cd609d824d08963cd4072810919fa4624719540b81ca387a8c4c55902760e3ca0580fb0eda1dcc00e80a7231209228e2d1c51b81577e806863aab4b1aecad255dd84d61a1aaedc2810d061dc494d55d98b9653b2ae8c5b11c45433e2db90cea9e700ac02a87bd10be53cc23454938056524aae2c1cd049556e63af857aa9e303fca7855a58b9635b2abbd4f11ad955ce0a69466995f00ac65755698b6e4002657c6bb1b0a32bc2e585af08d24344a0e555f8b6e3a2aaadd41d2ab316dc74754f38b961aeca76c4b51ad953ae2b48836a99b1dd425a8688a98f50742d794291d1a132c2a993c09e7750a479d54a18d76526632b8d54a8fb1aec9324d858d763612a1fc7751b4105ce0b988b2a7e71644a109317204a083c48088d928a54f7609a80fb07be556a9e4c7210e3a) (ReplayFast.packedGroup 6 0x21f4161809915ad412682480569b9709346bc448f8b6600bc9e684f5091e4eca6a8cd511b1b09d46bcc317062a4eda6a8cd7710fa354421b8d8c9aa301dc686887d1aee09546a880570f8243c418b83150cae2b568cc824a957f12fc8d84a9b89164de240ec4bf279d01de03b827310fa0b0c55f823e80ef21f403b881d1af20b0c1a2833b089e0d1c11d86e30da60c4c6638ccd19b6093c21a8aab1536041456a867f0c0935e643e82c3012e2afe9688abe959710d44d74abf90fa0b0c03b806119c120760198acb21f62afc137881c957f21f4161834506762afc227807720b24ee46bc8dcb1b7610d412b91d0a773416443e82c300c24c46137823e95970c549884abf806601dc18b831306320a1410281fd0c5218bc55f8023285e287255fc033050a0c5440e8abb80d2127c25e481d90fa0b0c18b8315277101de43e82c300ee09cca02423f868e0d1418b83150486092432e82c0820b0c541898abf15960eac56d4077a5a221f466382c3068a0cec227881d19b621f432e84ab05865014137823f1a0221f421a82c300ee025c55d8299197501de21a82c32b6a359c18a831900ee017c07e8ccd086a0c4c660810506422eb2a02cd67062e0c5482793b9848601e404b481da5a221f466382c3068a0cec2278cdb062a12f46b382c3068e0cec11d8ccd086a0c5c18a824b051e00ec67c8dd9103e207486287c52772501465d53b9862a0c5c124824d04960c4c15d80791a022a6c9625333a6663762968c317062a4ee254dca9b03be2afa627c097189d455624a857890fb33549688cc722aa21f26b3c45b006a43ea43ec87d197517a613d80330bd121f643e8d67029a0d141a480dd02f201449638025068e0d24048804928cd57ae08195df829a520eabb8056a8cf244c87d4d6790fa0104a338cc11a4f130c69380ff00ae1ee43dd87c510f2359c038546790fa33e4126825f068e0d1419d83170db20d2418a83190092182c6668ce1048600dc22d82169acf0524a3394b51acd519e18a83192ba94a6e08e948300a5303643c94b490fb3034261887d00821f1418b8315063201c40398149051e455c07e487d90fa3302606cc0d10ee56dc67841ed805a07b2606ccb310fa4a6c660487d981a0534261809f19e2519c3f6887cab6f130ca5a54318f8a21dca5a53a5808248b2606c345069203740bc95b719f212dcaef814d274a41341898cdb199a09a460653a58202053418b83152bd609ec0199431274957ae18995eb00be336c6668c0d8642097460655eb86262d9466d83211999577e18b831506264f1409e827f07ee0b8c12155b7829a237c69093170f8a348cad6c87728e9237e18b831511bd348e2db8d22a2ab517c66a4d0b82920c5418c91551a15349e2af8d26aaef4cc43dc4d67862a0c648aa8d66aadf116c01a9505a1f60d1c1a48048a8bf0c5c18a826b276d4f1e147912aa60b0c5c1899304a1db122c6574d8781fa03d42ac81469aa303fc09181091b0e43b46a852d199aa4b449e3542f89163382a07c7530aed4b4618b831525a14f1e0218d00a6cb0ac426786510d6e1ab2968c2b122554a6e09990eca253157c8944335866a0e12940c4bf09ad47461378aaaa33f01848c8c28b21d143d604f922ca1db156469350cb80be0262820c4b525361dbc3414d4f8be2353a814c33f0696114a003c00727b13c9e08f95769b3b098469e4d85895e140caae945f281d1f9e3f392309a7f1c3c3734d1b82323b7a65ac2a904ce3cd2193c3270bf207fa658d0410af5328e2ec88769877466c69e4b55a4de3822470d3991bf1229692a8e868e7b5414335460b891603922f4c235274917360ef8ac48a4713b491744f38b6e16cc74540d3891a13b4a224043a112010c0698e04814b0dcc0524415a1360bfa167c1710b520ab628a85ac832705c40434177891246aa069c043059e1a340698ced19d239040c982ad1d0205dc2f485f91e8a0aa48ef86610dce0abe25285bb0a224d920bbc02b046a3a141578e6b04f205dc3f6956e855f098469f4177855207240bb82431e6a05241c091151c5d0ab611a90ec832739fc27a81931d0239fc08a8e850eb616d42bd92d11149064e08a827d1a861d4c8738e850f7e16d49e340d3859e010c8ec8e7481a308d413e85f50d76350c6c2928080873674470848b059e13146fd919121ea38240178cb5196208d424581d1058650a443c887f10ee2204862884710ba235444b87ff08ce11a427c84f30b96173402186070c1638342db852301a2093413c8d3d1c01034665a8cb11a3607fc156831b055e380408b84390eba06440c983c90f4e105406880d30e7a40a2157ccb3196e0abc26690cb25d650ba291c63b0c7a14d429d852318762d54651822501a23c9a021c8670c8e13140215191a79a381a87ac2350d1a43b613e85f50d76350c25a8d8503fe43b484d9245065e0bfc32995dea19713348e84f27ab6e20226cec8e1059e131424590f501ca49547224cf7814e4b2a470c8e119ee0b3a697d03f10fb21f4a5a4cf7a3b2380a470c2cf11c2131487387bb10f253b473e87eb1d1616cca3a48e1859e476471f47eb8bf64f52167c8e1059e39446fe8d2f1c710b3e47084610fd6367416788e119ee122c81e8e0899ef1aec2458031098a4f3467b8e069b3b0b3c470848b1b3a40f475c4d9d8d76122c0188d9d19ef))))) (q (q (q (ReplayFast.packedGroup 6 0x3fa2b32c71f083a2af2b31c4190e42086455e4d8b9b1605e2b30c1a301b557560a395d5027d20b6090810b10592f465e38bcd0f2e2f42b2fcbf717920ebc5c8565d8952596e010824aacb315c42b78a26a86750cca564ae78ae215bc5735461ab321bac8488726a867105ca309432a7171d1c9c55461834606640d681b1082e518413288caacaf5954540856b14f959565458aed0ada2bf2b29c36b1115518620b8373065e1b2c387831328c206640d18373065e1b34893938aaca31d8409284f517c10df65c78b950ad62e321a8c37d06a2513a40ac83d102953ce26193f7274d488e90c866126351fb62ec94f2892f1fb49118496a91b523443c564f8aa604e48ea51cb806a12dc8e545238a46119ab26c2890401592e009921cab6f130c0a680710f8a21dcadb4d759aea092a5eac2ab17a92aee1378abaa133426405e564984260b023d8c30f06221ec281bc4cf206d4d6e24f935a83df16041f6877c83cf195c123400583de00140f356478e9e37028f7d14b218a47bab22c6cd0db6181211dc34b067a08eab21c4c3121a548aa9ed3170f9e568a33ac7690cea1dbca9e56418ca2132c945563f8cba4c12ad6d3d92b5958f601a865b8cb612cc265931aac77505ca3a5639897e53c28c1d183260958de9e0963589564a5284ec37103e64272b19c5052ab958c600e80fca637116c98d92188cb7127c32d562f8ac615848e644e389ca138c07d47638e721d8c9f090c2a6d3077c9b4506b84160b14835550786e2541ab16c40f20d958ae0f994f49d9b0e6434a4ebf9cde3afc7d78eccac5300d413b92b1209e04e404b562782f6010a10dc22f04350bf615d82fcaaf309d4abc443f880a10fa482c4c912094e4e2de93929a1704dc68555c782d2571a268c4cb09a155d632e95749a8709f46a14d7f800235fa905c10d24154826027920883b300b40ec41d3805a074a8fbc4cb23ed58963dd94ceac4712fca188bd2ac4314842d647438e8647129f9c7c510ce4fcab0fc49d0b4958762459492921b21e448688769a9f17946a7561b84ee1a22b0cc08b00c1196e32d9218a227130caa150b3a6ee1d961479162808b444c02282b10d7242cc3b2561790f2159ca3a5611899e5842a7fd0e129fd20d632388352589431e96290c717a50c9e13783270dcd585621d8e72a7af191c9eb5613a55e04aca365611a1e6197415d8019003612b404280f32255583e0e491c4ac1b16c4739557584ce55d2b05c75b0ec239ca249c26d092558262318aaeac0f00a402a560587d2580e1ea8248ab6356c410056018d46109c3c74faf9f423eba7e1c25104b23f0aafcd5f91cf157fe20f8248abfb0b741bb92a0abf7010474a55f984be09647d155f79cf23b3c1298ec0abeb09cc86f505d81124172ae7c5cb26f957068448060a5db154c28192ecab7f018404955b5811a010aad0c28b18d954162af815f025603dc00892b0921b1fa43e2890ca9731f148185467827a52e2a02c4892a494f360b885a8a79701a40098dc08a03140498253b98b6652d443c914b218a56fa462c25929ba1f043df90e1207e483424a88c4a76f04c4a5853b3829a4c5a8f7d1ef0ce14dbe0609479288d4da63cf95a098830c8c9b18226977f1c642e195c0975b2eb412a82511f592eb67e5825b1f451f263e486ae875b31041d68bbf17560e845d64bbf87660e9c5df4ea59db60434752532d8ca61722982c45b095e48522cbd0310f9e13622c9c5970b2612b295ec11100a5139e04793c4819b139c06680a8a50300cc9b751d184d24dca8d8c0011b91411620e8f41882e1d426f9c00100ee03ac6708cf9806e08d498240e78fd2039a03bccf928be01da43ec55f062a0c6443e4deb84fa08d42fa81fe80ef33e418a886f199a4b4466a8077196537360c28cba9b1304dca3544f989f249da685c315062609fc6854d69862a0c6409580f49a5301246b34d2788b65412690c48d22fd342e22583f690fb057c07e4105851e4da203bc251299e1f0487886571b1a428c66d828f05a210dc6824001820a33e443e807704b20004663d01710f100069ef84891a16000425f84d7199a331c2d991ab19e1000643e80770002533c3e087bb21c221e46858d21091212fc26b8cc70b6633c42a98d85099a19149ca4d2190fa573c03b4d0ba85e4f7a684c317062609341298d0f006e17ec102407780ee32ca0c2c317062a4cb2000c07710fa0c5c18a8185051e0004684829922563482000ccbb030a0a3c082887d062e0c5414c8d0b04b244ac8518d890c8a127c2558d2900aa4f2c0008d271ad134a6261804b0f821eec87088790cde52d426b87531bd616bc2c6858701fe140c8d88dcc9a170c5c18a912b1be5061643e82c3047e093468581851a52348e82290249a1b21e443b87bb0f8a3d020c2c18525024af4685418590fa0b0c11f824d1a1606142db8d4a830b130c6868f4100ea1f043dd90f110f20b440c284d69a1b1f1c3e687c50f7643c443b805705a2062426b4d0b80ee343468484c31a1601d43e288771a46135a685cd09029a342a082cd8d020944e62679138a333403c3204d51896217cc34041059b96354403b887d062e0c54437865704960a3c0828d131b26533c3e090f12b0a39ca082c87d1aa210d416183450676113c03b9199013204128ccc87d1aa210d46bc82c3068a0cec227867b00ee) (q (ReplayFast.packedGroup 6 0x8be0288ba90b1600e405283e307ca0f441f383730e3a1c1429c967115ce036c198844b0332110c2d58abd045e3e1c07a8aaf17b229ec5ed82591cc12f6e74f8f7097b33fa412c8fd0955f2ab45598aa914e22abc548846301be3d825d4c53b17522f46052844b2ced2ea61b9966f0a4a14dc5d496652cee06642d34bc39bd2096468f4ba986e60d2c22b8373014a0f941f180390b1614dc2928ba907ce2b9c0cc8bc302f62f4405283d117b212942494bd986e602941f283e30072162c29b852517520f9c573834b03322f0c0bd83530b4e16943a5855b0f1e0c4c5e883292b0d2f461988ba50dd22ae455b8ab10f3a16e25e1c06b0932587a5d4d6770a6e162c05283e507ce06b45738e60974f01847e94ba19fb2097c8848fa686fb0df45d38ba118b12e9e2b8856f18a92e967e18eed04a63b125d0c56d18ad2e7655c8aa9156e1baca8d4b03894e008a571caed1606118c571458b8b162e5e0d8967696f708ec22b458b814a0f941f3858b1f9a0f941f383d116f6163424f849296f712ac2494aff8832115a01cc0a507ce0f8c01c9665173a2e5c57f47638ec62a4c2078acc95ff1a0c1b986bb08ae106c5bd476395262bf457d8acd15fe037c37587910ec52e5e05283e707c600e4b3295ab19962e5c20d9620973b06c40cc8b7a97372e4c5c44b9786e602941f383e30d061aec4814039814a0f9c1f180390d060f4417281e680730d2c1b98039035a115a573cae72cad2e5608681091de12e4e5c68b8f01be2e46540879d15152e3e569879d15992e36549879d15312e265448ad101be2a5a108ca810f3a2a220e3c49b09521a2201cc0a507ce0f8c341834b042200e40e386b5014a0f8c1b9845703320f9c48183310d9a1e3c5bdcccb17c6569c2d44039814a0f44437803896c7048c9d392ab017d00e605283e528d63f3496a8038842302941f1821304220f4412149038362115a1c3c40f070d22a647e88e90e511c9e1d8951a8b731c9c116c8a90b71029611680a506e641523c3c96900451ac64b0802288071284a5940a5a1360292196ca7d0dde2a22052d5192866599405294612a2a59ec1b9832d262650f43c4840317922fe45ed8bf517ca59fc48144038f1250f4a3095152cf60294b3294332a321ac42018bd116c6300c3c38bea8807546405294612a2a59ec3c484030d631bb437c8bde880708b422a9519286659945c7840308360294a3095152cf60cb4a1e8bc306e64c4c358878916f606b453b8a8912062a325bdcbd917d62fb45f786f90e4e239485f938717d21a445f3861f17d62df4a888bee96c730145f6890318011e261b98705065d1ac65cd8b6317322ea45d38ba1173e1be43c987891206241c5d2888f28a6149c5ce432da8c25454b3d80a5178659941169433065a2e545c8935b2a322e3437c858b16f62fcc2b58bf7172e2e2448186b117252fde33481e71fb12fce5e78c0512061ac46004b91a8662f0c05294612a2a59ec1169665172a54645c68bf304ae09549ad858b16f62fdc2b58b911515240e3cb890297ef079c7764bf3814a5184a8a967b045a2fca5cac6b117ee2e545cb8b930f2239ca5fbc1e722c23afa5f9ca71172306b422a432da8c25454b3d80a51786599411694332cbe0cb4358d16129e90cb672d8373065a2f245d08bf917ee2e445fa82c50f221ac45f98b7f0d22187c5f8565fa8c25454b3d80a5178650cc1b9832d2cbd59fe37786f5180159ee0d1813ea1234244b3cc36b0416089ab3ac36b20d55986162966cacab0dac9f65515971e106cb32822d08aa068c0d681b1295a00cc5f1806698071e743c98c02aa23545447290bf0f112dee5e38b7b17d951865c7841b045a50cca3084ab01f2068c22a49038e4e240ca7d5461978650cc88594ac814b0294a1ec22d26b706c422a515789721a02752d619012d0296116845501fe2e3c20d8bc3286606b405280f501f200748ab40a581fe0294a56882d157700cc55d4ae781fe2b9cb2a4dc5876247825f1c499093a16a25c7c373171d2f0e1b98419171f59fc55e4b7b875e2e3a5b9c79718091e1e3c88bee8d970a940e694a3049508b6752878717860b0ca19951906e60c4ca56832f2136074436586e90e0a1c3c29b80db088a06b40cc852526a208b41048dc516f62dcc6008b6f17c62e4c5fa8beb179a19a439c9453075e15aca88876696e732fc5bc8b8516e62df41d791e18f3a39ca5bdcbd917be2dec5f0879d28c13a961b996609b8b074416182d728790cb68b0832c8f0f03fc75291e105f659e4a19967b1786189c3c396811b8a0b94a8c967526b6091ab40c0f51f0e52b26e2c37328664784b3f82e51d4a37142228abd039a090a0e3c1c7040159fe365832ea3c359ec1b982b323c159f624d84a70b1159ee11a94aca3c32f0c8f0853b0c75478675283732cc659bc1804ea581fe0bbcb3b81b12cf20294a199677033259ec416c82d1d4a048c8f04ea5905a3a92b3dc0ff22e159e691b94acacef0dcc06d56758a6e2f0ab36c20b197d50f65378a7d14e62a24105959906d61bbca1e4bc397860b94178943322c252b27eecfdd02463b625e1d66d29592e365c68bc3075e2f823e9c7d31cd559ce8038642acdb4354382966d2ce30dccb37c1ad01b559b611a86430c8207e4b318300acd709948b056698bea190ab33d6671fc239bab33c75f0eba) (ReplayFast.packedGroup 6 0x29ec53e803b258a23343e19607196500ee5428a7b00ee191c00086d900761b7c1a2831506261e3c53e85d71a2a373c0149103151e1d4c3ae84811b7529f603b8001062629f40758d0f046a473a542c6d9150a33e46664a8594f601dc54296070f82438496285cb0db200ec36f83450f1e4f54547c0772c0e1eec43c94750f824384014864722061d4c0008347068a0cec1a48a8f1bde1d743d087931b86112c6288adc951f01dc3238001062a0c4c0ae91011ce6364413383f8950b0d1c1a480491ace32ca53fc56719f529f668a8df31b2d29ee01d8d0094ef1e445084a73841a3102205c67b0f22283a003c4c10c8e230c4398697119a208c3e28299120a40c416894d90816001c01e873b28dd29b602094b891d3198c35e47c9898e0a6490946d980761af4345c66300ed162e21b843b1aed0e2649883838f3224b211fc185047d0c668d88d0b1b750c5e09b905a80771ae418c807719d2061466a803b08c250bc9bc9311199900ee35c831919d206141a38349007634a4a17403b830a0c5c18a8ce11ace00ec9e39402863301dc0c28ce9196633541a3834900920d1419d83170db20c5418c8cb919c21974895845b051e085c1c1802528b90e0e25f87b90f761f1443c902509ae352c69c85b1260a3512196c413018241f2108c5b10b6a3e2201cc3732cde00e207acc8701be308201cc3730072036a052c661243100e601c80a506e603d4a43907681eb02940cc858b172e03d401c837320ee1a2c28d94f907ca0f441f3839d04220cb45cd83e707c60f441f2844b29f20e74108832d11d22b9c1c195951d550e0e573839d070656547a9438384b20e245838ad315462bb454c840f07060dac377954d0e550e265368b8f0f3a1bac39c83890f922a7a536cad115d61ce41c486f527c21d9a474cab914f62ada196cae7172a56547b94211865a0844545468b80720dcc83b81d129f202940cc817b0b162e5c07a83e307ca0f441f3839d0d151cb673081231bfd1a2e3458a8b151229dc5378a7f14da29c4375871506d60c34063840f0e5659844728a7320fa598c1068a848d171a2c5668ad115a62e3c2b78b9522e23dca345c72d15262a3c54b8a99171a0dac2b7868a8e5b037c20784e315e61ce406f8387107e23a43968afb15fa2a7c1b586eb0e551cb620784e3153a2bc4579836b0f3a1cb2196cae714fa29bc545832d151229dca8d95012ca907ee22e845b0936163428541f183f607c43878313215e528c5818a918ea245a247ec6bb0c0922a62fa86bc910b59fc3758be0909f106417184568feb106417284568f9320fc474876386d61caa361c40d07091a2e37588a92a3503d61b980f501b515ae01791ed09ea352223bcbdd17d215ac5ff437d8ca21f22117c37d1a363aca109cf4708ee3aac0808eb681eb149c29c803906e641dc05283d10332437424940bb8e9640ca01cc0f50a6602941b980390896036a01cc0f51f9a07442768039014a0f8c1f283d107ce0e741b980cf2ce22a4405d80db0a5a146c0bd81990636084c1178ad315322bcc06f840f09c7031c0aa87f70fea223c41e850f0d860e1a117c56f15ea2a4c5588aef159a2bec376866901be103c38d80c7061a1ce43b190c32cca20fc104884f100217741b585c3153e085457b4213950629c45458a89150219a43ce822f1de902ee05283e507c603d47e696711522162c01c83d106e60c4c05d821309c623f45e1888489c7084c05d80a507ca0f8c07a8fcd2ce22a44388858b00720f441f38373006e036c285852d0332138c54a868b04b23f6c5c98f52952b0f941f38a89160e2a5457d468b97b62e448004213ace21a2a05dc0a507ca0f8c07a8fcd2ce22a442c58ed30b16347c07a87111f9a13b405283e307ca0f441b980cf06360c4c8b084930832414ca00865f0cc22af474c8eef0dce084c27191091d56009404f80bb155f2f4c554c7c50fa12a4601980648d1702941f18ab715660f9c55c80f507a20e74296868a94f71e7455848f782323d0a07ac37301ea036a23bc119210903d6b3880a507ca0f9c0d88ae7014a110c0cc844b036259c407a858b00720f8c1f283d106e60c4c23b88f71da6347c5d291610926500425284ab0cc21e3c2d44477814a0664b3880f51752162c1f183e507a229ec5578edf08ee11c4008849d155229c454880fb01be3aaa557caad2c122aca53dd05b00ca01ac008849d01f62aba47bc06511ee01aa1bec123022a3e2a117c02716c503d6b38837301ea06c406d40f5845e02941f183e507a20f9c1ce80f506fa2adc5598ab90d172ac43ce868b173903d605283e507ce2b9c07a468baa021a2a442c49322c2221488448fd9b662e842499161110b197420c821320a60b0219acba51f4d03d65d4858b00720cd407a847717a22f6207ac0a507a20f8c01c858b17520cd447e825f04b2221411783e507ce0dcc00880f514f63d845c48b931fd929ee2d580db08963e9a47ecfe908ee11c447bc013295122161b9819901b51c9e47688e7115e22142f086c709f50cd61178ba90b1600e405283e507a20f9c1ce8adf14f62b8c54a819917be19a45808ae9159e1e7437587390e4e23f447b88e910760cd49f64bdf8b1600e408a8f9a952b0f8c1f283d1073a2a543348bdf01f203d425593a897bf01445ed4a9596022b3c54a879d0dd61ce41c393e10e4d))) (q (ReplayFast.packedGroup 6 0x2fe60138c7d17f238a2643c4c30ea61dd47198259220a35cc32286471c6a4c142458e2c98fb321c3a987751c6603ac7168c7d191f440c3228647260a38d2643d4a11c6603ac640cc7b1c5931f612f91d91c4d31ee2818d5e843f175c98c867309da087a62bd3b128b9315635a937498a3048c0848e3097f3096465c44a38eea30142c6845f09462fe2602d195248213f483c4bff8cae09d4a744bf984ea195c81c8beb29992fde8e693d497e71adc9ba4bef873a435c1d64beb8aaa128c6a74be9a63e59025f2c25d064200b496291ff01792f86b01806c97bf105c20c912a97bb0dbc1bb820297b312a4010841717a310641254bc38b96564a5d4c4a909360a2c5d2c8630d0d2e86431828b038d2e761ec82489737218c14381c6972f0ff43734b95954608125c9c67b1415218e3b5877122d12186430903f10c6438409287610af22e4624a866a81e709dc32b84cf057654ac12380190042021c0798a8695e309dc25c86570d1200cc959886f0392441c1f08af0971f02246c447d7813e153c27a923910b6218481087d7207e4ef25c6c13104fe437a5c4c65728c618025b1c74522652c1e25b806c960b083c34889009607103c8618155011b1fe4421407f811a4cf40ad801700fd2c0621b824f05a12bfe096957890f7130c03887cf2a4515ce430885f207e21eca9c857295f70a0c8744af78a9215ca57ac4cb10b658d442b4af389da54c2576c2531cb52a36a078688951347143434a878cae12e42564a858e720e1a541c3e908a529be2fd848d0b5508de102823724d9039e07387c690af122c42d885f278221ec2d795a28ba701049054561848a091c0e7839124a505960b282591c890ff633083910925059612a8251049a05942f982c310ae17d47bb8f7b0ac2174c07f8d711af2195c2f885e50dce0e443b5824707fe0ff41b78afe8ba7172c6b245618b96174c1c78561014e03ec07f8d648ba7172c2e98d6490af17d47bc4165849a094412a8aed0cae38f442b8f7d02ca1a242588f7b1ef200ac53788790f76014c07f93ad1a4929be7bf85b12b450596126825104aa2bb442b8f7d1c7a35e432b87530ed61dc40b2947314de38920b2c85704a2093412a8aed1c7a3df46bc876b1ae21dc43a98657004e048c5378e25071e092400e81cf02ca052414780530f721f140b88f0300ea130c7bd4a6f8246009c6b8854f257a1ee43df9021207e479c2bc838109da092400e81cf2815215e126825104aa2bb471e865700a20b0c830886f29023d1c0a0885703fe29bc1eb8a8300a20b0c04c8a86950701449c18633013229d45468a79150a2a22537c68308020ddc3fa485780a2093412a825915da38f4a40814110de0e4432b9061083e3d1c161938107a21a0c04c8a83151629e437982cb14de1ad4319878f15122a341b3885695e308141b88aef8e160cba576c657299a38f2575c061012d2ba632b886f20c612e495985f5083e2a4c34446018cae12c443781c90c0200dc6db4ae38d5e1d2c9294ae184ee54aa2b3c56727ad2b7e23485cb04ee4962003c29911862334870800710e6208c43f890505a21e6ca3a4045899e011256ec235220d2b4e265929495a30db43759502831306242b7905126fd2b3e37784db10912b3637b83b706452ade1ba87052b1a53d2559c55d0b452a8e1f99080953f030c06a439b87ca0e6a54ec1a9152f017c0a34a958e0a0dd4198478987ca1e22549c3e126512a3e260956a94f7022c82646e389da573a36cc13d28d512060e0815119c107060e0807688ef0a0c93241e98c8e132443a41c199d2335400080eb19660004331815119aa1b8c36f86d3011e17a41348d0b0c0a50343bf803b062a0c4c6668cdb0bae31ea0a8ccd502a2120446f8ddd008656d46b54151952a21f466a8a950db233a40a881091981054666a847703d233c466a86d900a201dc6f98a7b00a61ee423b8a8f0f7a464c3e287c1100e05ec0258cbb1982333466d8041262e027c19087a902a202d40e093d50fc6172c0024477889601dc3318a9283d31b646f98a7b0db2014403b8df3151e014c3e090e1068e0d1419d834908ee35643b0946911be07a223bc54f0dbe159436980770cc61dfc02987bf207e00ec18a83132c1649242bc85af2c1a13b423b8b051902323c1cf81a719252a560008ce894f700a466646d98db23464844956e8db31b6401a8cb28db3349c240cd8f00010c662468ae0847f067c040403b8632120401d824d047e1af2240cdcb00750c66a2f8ce900ee0c6401d824d000229ec24086d9151f2a3c12f82611b251b66047904e8903000418c803b09022a3c36c825d19992a3e687825d1a2529ee2258a8e8db300046858cda8903097c0758d96863317a467c807719d232cc67080eb000100ee03b86d914f600ecada848119d242240008663196633340148a9519b6112c18c8a8e952b21946824a9384ce2a3e36f86d3062a0c4c1fc83f702761dda542c799210d29f626685bd02ce44ea240c6d90bd233e453d803b008633840758cb286330b6ca64403b99d21b6437186d3150a00ec2f488fd0002023c2f48d0b00ee198c36f86d306261de424083191b9e365c3ae9496890301dc24085d71999120603b86630da61b7c3bc8313199a336c682875d064231f201dca8500ee198c36c86e30da600ec3028df3196500ee36c8a8500ee) (q (ReplayFast.packedGroup 6 0x2b45e640c59292124417d841d1a26427c85d9423035a066c68a845106b206cc86480c50e961d04399817b0f161c6407c86bd0cc619e433e858d01ea2e0c5b78bf517762c5c10681df0b861bec58d88b50bb903d62cd8597184203d45ab85b981822c0a2cdc3b10752320a2cbcb0901be30640568b22818b252417d841d213e344c228833f09221b6c3a5874916421d0439986cd2176508c0d6819b1a2a0d640d990c908561a842cd8d1501f205ec2c685b9099a1af416086790c7e122440f8885161a39cc72d80c5163e1e7459240c59cd6037c5818f5d1df62c240628596961b0ec41d48b3a961339cc73585b11eb522165848b1316322c340ef83ab11ad207e1868719103e22145b6840f01822c9c83e88e50e564e343768bb4964f08341078b7496370304a3c48858e322e7c5b48bb3041e0cb4472938c903f207c46e8885015a304a442c0ad16b1207e106820f015a30a22dcc71902f612b40fd86bd0cf2207c2dc8885041a2554056898e8b73251c4a789330dda1e74b2c85b8910b22148b580ad12ed221606088dd28f22214a23481f92fe266c4b38945041a2372350c74b0d461a8440f914492930bec20e8d1308a20cfc24886db0e961d2459090bb284606b40cd8d1516361a8c350881f129212b258dc2fb083a344c864909f2176508c0d981ad0336114468a833f09221b6c3a587491642347c3a086bd0cfa252425684cd05822c9c58d8b5a964f305c59c8c3096372c6c7398b2716a61e745ae4b27964e1e740568bfc964f307c61c8c671a4a2f9a4a4c96b129202b44f24b218d3a184a58ac4ad0b3719f435e449185f61074689909f2176508c0d6819b1a2a11441ac81b3219210acb00878f22e21a7440f84911a3e2c542e58679211a46142cd8b2116b631fa590cb21164e0ec41d58bb6964f39cc737875b0f3a3d6c60f80df17cd2c865fe8c2718d634945ae4b1b87520eac5fe459b987230c461f8b2d1641124617d841d1a26427c85d9423035a066c68a96010f1e207c2288359036605ec86487190922166c8468b1b18122ca461a8c2f18561b1e10786c696371c6410687f9163631d45a48c630616030420992a29637083438c8b1b166631dc0608b1d8dd61ecc3954b1b8d8e2d0c5878b11964e2d2a363c30b271a2394056832d1731166e363859b0ff3303c5b380ad1639166e10687190d1a166c6458c751692318c458830b01822c422cdc68d0b3631c445886ed2b79166e346830b0ff2166a588c41324c5166e10687190d1a2d14598893d1162104c86d88c10b3620e40638b408ff30c2c1068719271a239445b832d11623182363c71918122ca461a8c2f18561bc4185820f065a56ea26cc03125c1124617d841d1a26427c85d9423035a066c68a96010f1e207c34e868d08a20d640d990c90e3e00ec2158b1b09221fe433c84d922d2436c95380ba89b33454b00878f103e05ec3468b1b0d36092c33c867b041a1a3401090db0b36136458886c68ff310ac17d841d1a26432484f90bb284606cc0d6845106b258043c7819b1a2a1a743468b1b0922207c3fc4b278f3a0f0473946c78d8e2cda3fcc20d081e1a34265841d08a20d640bd90c91a261c7c01d9083221e451489a859b017651dc26c8b110d8e2cd45868b3b01be0ec427146c7881e0c3438c80c110720ce446088950ff218340aa86c701be143c5d84b11881e0c3438c8b11018220e419c8801118223c43fc883f0c1a055436080df070a0eac9c68c009623103c18687191622031c41c8339100223043fc883f0c1a055436080df070a0eac58c4b1196a22c4438680b3169d1366106871911622304a3c80c1018e136459a481f80c619f488744d9916222dc47288b9104e077c37d832307524e3458b4491849a2c9c5958b2f0b96103c186871909222c245ba80c1041e317a248c3a91ce6396c16a863f0d6a207c87884891cde39ac862887f09b213543ce8490964f2ddc5938c3316be30a2595cb2d16562cbe5c180ad165d2cae5908b7d165630b45afc20f11b92cb61d483ab170a42345bf4b21849a39cc72d879d05aa207c86286731cde19ec33c8c3c96372c845af8c07015a2c6a590cb2d16ca2c8459180ad16dd2c865908b69015a2c7a590cb2116d642345b6cb7119564782590c3a91ce61e740568b21211a2c925b2cc19182630545b2908d16b3371460d4b2d916222e445b882711ca2cb4a858c18965b1bec0ef832307524e345b74b158f1e1a74b008d1f162a30946058c1716da308c0ef9408962b2c545c08c31015a2cb258acb39162a32a45ac8c691a4a2fc258acb1516b72fec0568b5a962b077c5d1940916292e8e38a840f061a0304a048ba30416317e98e938c9673317c63f8bb71672349610588dc9a3f31cc5a38d1b815a2f2a68ac74d202a58043c791270abe005c00f90db00c6404c0494d1386de0f8c2284d0f8052504a685c40704160d8c96e4c818eb616c4640453f8a8e14fc39792048d7f16d4adc45e383ea41822efc5df0d7e178a04ec723013934169c8927900c133e62d894ff244d332e5f5903699270a1caa34c8f82ce06da643c4c31e61320688f8c5698fb0ff42ff4bf981fe04540848e2518a23c940138c7d1c522fe46408e2d18f61d4c3ba8e3304b2323a640ccc31982018432b82751aa653325fcce2f004e31f47148e0f190e32045fc959d1c65) (ReplayFast.packedGroup 6 0x274c3cf89d095cb2b9408a81191db52b966cd8eb0950b11744af8a0f0bfe2e524b5c55f099a4f32042c41b08320212405c6ef0e551bf6060840920f9138e1b4950a8193202c27180c9169a2a141f483e30df9202e584880a85bb106416e845690170dec271896b18a603245a68c3706d2327c31287f50c36326c6328c9d03ba41ac57285c31016328444c86f30cd21772442c6f703b622141914ae587da0f9c37ec6fd17ad22169b1888492d725ac22a44e389c62b9484d8c7895cb03245a68ae5034e02b45eb46fd815a31e2271c0c9169a2b940cd8c1d034e2f5c0bd837b194202b463c86fd16060f44642840f01be138c0578c990a32325a581cae5034e2f5c0648b4d015a550463c46fd873a0f0c1d88c53190a0bbc20b845081970f9484740c9960614e437e8c790072032406585a68dfb14cc1bd86fd06ba30dc57282f5069a513a37ec6fd1936189464f46fd992e1bf461b8b098c66327a37ec1df0dfa0dec29380db193203248538c1d073a514c19187b511292c0e0d68ae495a3017c04a44598b061162210c0ed08422a4a542d42315c925e62c0909692d7327c17d8ae4910b0b14a8646c18aa6163233ed3f700ad08b60d99422818b0314206844901ea1d2c116960112d60bec139809281eb1b0417d80c5081a1074689839d07a60fa41f580f5045a19f44428449012625ae20e871f0076133445348858516221435e494997f23aaa49ec0df0ade2a1442187f102532fe409448f786da542a474c0df1605229e8d28086910b018c86d481f83be29ca33ec1b305f610743fc867d0f1e1b3439981fb02f61f7c2d0897d128616e606f85b88fbf24cc4ad87b38162258a33ec49b0942456a2d0c0b3015e24ea206c0c504e610322cec95512b6077c4b4440d85f608b406280950d361a8c89c422d818a0fa41e9841d05f6066c22b8341045a10346c5801f0b3a436c0318094881b08b4351869d0336107417d845706f60ddc1ac80f50ff203141f583e907a6344c2ce85990b3e0a5c652867d0b421032236cbf908da3aca206c6a30d3a0c3486d858d08b61ecc4b5896512662564593895b0186103462f47b384260a2cb0c88f71f1604047b0467d883a0bec68980c507d21fe40cd8457045a16741bd867d21b627a4394c94d0d8f02b44b7467d85f6066c2d0c0630131164e37d849183be3102236c1011d4d08b60cd841d05f6115c1bd87f9018a0fac1f4878f0b3212442ce859f0d9a07ec2a040f5883a0bec07a819b08ae0cfc11686a300f60b02116c59301ea066c20e82fb08ae0ddc3fc80c507d60fa41e9839d1a2611b41164597803a44aa236c2fb083a03d43fc80c507d20f4c689878b092224f44eb80ad12b908b63c7859d0b32167c1168b33127a2c3c59490db0cfa235c05981d103be2cfc5a290830e1a11b4302422d8b2e2eac63781870459165e05685968b37239c9c645978d3a2f3c5e58bc716f22f143ce908708fa077c5e086271791164e20e82fb01ea066c22b837b0ff203141f483d31a26165a248c7490e960bec2d08b1481eb03141f483d305f6107468984910b26166c07a8c748d83031417d86a30d3709d435e459b8b260bec20e80c507d60fa41e9839d1a26166c34d80c1181e02b45b3469b86f618cc31282fb20fe06cc0bd841d0d3630bc5d58c7718de31c41b4856f0de603543ee87df116e229c458868d0f1e1ccc47487668d371b0434d86fb0dee3232360c0ad16f11a6e1af820d1882077c0568bc88b37186c68d8c728b27124417d841d0ff203141e98b490b26186c5a34593818a0f4c17d841d0ff2344c599849116920fa4587859b167a1a6c587859316651a6e28c847d1681166e297859381662cfa248c2fb083a1fe406283eb07d20f4c1ce8d13092258043c7868d0d3a164c0bd81b30d822ccc5878b4b16622d1c5a183610f3a083c34d859a8d831c541b6822d17562f2c5b386c7173108b61b680ad18ee08b46374593883a0bec3fc84910f1e1a74b0080c507d60fa41e9839d1a26115c1ac83770d82207c39485930f6625e240fc715103e30bc6078bab18ee317463780c10dd6082c209859b0f3a1b149fe481f8e2a0c2c0568bcf17962d9c5e38b99164e1e7419688e526191b0634e868d166624f45878b4b16622d1c594820b0b262d0c2cd879d0d371b0498691810c19164e34d859300c644e404a47f9835a40b2248c0c507a60bec20e8d1309220d841b68b3289231b6c06283eb07d20f4c1ce82fb083a344c24881b308ae0cfc1bb8b210e521fe45948b33127a1d2c46b81d103be2d1405986792c8a2cfc35e846d21b51fe63d980ad181d1ece0be80c1015a2c7463b472997562c3c5e58b6716f20834378830b0e2a1cac46b88e503be0cb45e48b990cf252ba248c733018a0fac1f483d3073a0bec20e8d130922166c5878b6703061ccc06283eb07d20f4c1ce82fb083a344c3fc84910b362eac5e78b0f0de21e7406087b30e51166e2cd8b3316961bc43ce856f2a05166e0568c770f3a15bc5684491818a0fa41e982fb083a344c40f40c585f61074689942308a2432484f90bb02f606cc0d6819b06b234542488741129203142cb859b103f31bc5e380ad1685166e2cd8bab179e2de4378879d041a1ca473988ed06421a8640782268b37166c5888b328b3702b463b822d8dd61e742b7822d0e55165e63a8b4901eb)))) (q (q (ReplayFast.packedGroup 6 0x63c2478ad904b22d925b4d0a901c92d9604c891695972c6c5654abf80962afa565ce67031e2b645658e729673378c12882591f822ce47fe4acb88aa2b2a5a2c37705b92cee08d8e7288f7008400a801b003e53920c7c48f1c1a2cec253849b003e063c23d84ed27ba11ec5a28b65091613d47fc4b65968a093465c91b4831f063c1268b45280e1eec43c816b1edd11ee5a2824d280e1ef442f847a831f063c5a2824d280e1ef442f84ed08f742a4a32418f967a040c23d824d168a501c3df87fd1676123c56c8b6516da063c04c8b6916e1063e253849b003612840408911124605241fa83ef0b0e246c2d780b1031d2dc659d849b08be007c6f38de32bdd2db61268b45280e1eec43c816b1ff12d962478ad90aca050427a8962968315d49698183246111ee59e824d168a501c3dc87c500562cec5a092c7262e0524595847b1edd2d061268b45280e1eec43c816b1e6d2cae2538b2a842b08543094b3b96da123c742824d16762d947338021097e2d1465c94251d3a21dc5a087c5204a0a3c93d82651dea55247654b6f8e16080a59dc48f15b2116c75d8f911676524c7084b6d95b23a14126845b16ce2db465c8f9096db3a145b38ad91ce6093408d8b691cce115421a895f1ce610d408d80570f8243c456c848f003612848be82d096d3093422d8b6b1cfa015c3de885f005642a423480e516d12dae00d84a105b60bcc0414b698b96443456c80011a0e12a422f84a11d1e49d47454b67891e38325b2ce73091e2b64161843508aa025448f448f891e3a125afc3e104912d765ce81fc96a70ddc5bd4b4b8166280259fc09f098e4e923b2d2f11401123e22d8e7d0eca399c00a848f0fb6022c7118b41005e1d94733848f050642a4254849b259a11a2247c45b1cfa1d94733849b167e4a0407f8b4b21522d4c2478e8a96a71d94733849b167e09ec9408b53169604cc71190a90042005471b93b3005e1f1c42e91da967f1d947338b4b0936116c0108015167e09fc636806d01fe39f4854921d091e40047e3903d20052cfe59f8e731cb209747474b3f8eca399c59f8b5d0952008412282e713712d763b282691ccd0ebe1d783a1074a26f21d7c9af075e283a1d3cb5d135e0e9c4ec4b5d87420e7c4d54b2d89522cb25abcb57135a0efc4fd4b57874e0eac4de4b3f8eca2cfa5a9c49b002a006c250808b010601a482682d7047a09fc48f891d1ce60e941cf892f2ab6246a5a5c7651cce2b6400d8b4b1e1654ec0218f9e9697010459d87651cce12a40108269150b091414793768ecb2b647248b4505861d9454286bd0d1a00542458b531ce6535c3b28a8505861af4346848b16a639cc25f942510ee219c43f90f100c212a424d8021002a2d5c5a58be116b6129c00f824d00be0f4c06282d101f60a3c20186070c3a16444b08f3d020e3c025adc49b002a01a41f4806696af1d9454282c30d7a1a342458b531ce6126c00a8b5700d2019c49083f507de189c31a8631125e246c493891526d224b25abca850586018456c809696a70b0c56c839d086a11545a5c9ff0c4e18d430e8631140e264c5048a0d267222c2542c01525622d5c3b28ad905862d2c22a8e73086a247c02f89af049e2d6c48f805f0ea603fc25f8ad9000212a4010801502862d4c1248399150a4f3c7e34b578eca2b641618b4b08aa39cc21a891f095200845ab805f026647145adc48b13fe12a424d8b598c4e1a225abc01525612d2e56c8001002a56845a98ba10b9612fc245802f2b251d9656c800108b600543b28b3d169656845d48dd116a720746f84b3d95b239223b2c2c315b212a422d8b3d16a63e447ce80611c2201049bc93770eca3dfa5a9c2c315b224ac575892b16962cf422d8ff1097e135443c87e916a212a422d805f027a04c44dc8fed1ece094c8f394a71f752d4624d8b4d802a52da5a5c2c315b239cc22a843514152cee56c845b09163e4259bd29510ed2b7e25484a116752b6659b8ad901122d148548adf1c452b6656c8e0c95bf01bc5a58b370126010456f8e85095242cc72c4adf9696399c7428b4526f23a3c56f8b4d1d212b7e5a280310952126c25086b5252a216c56f4b4f804200542fa964c969b13245a58e67168a2f4c3e28877284a3a125a5cad9166e023c7064b498162251a5a3c2511ae52d1622d8e7c968712a424d828117492d0625384a110ad2c8e2538b22967f399c24d801526012cde22d8e7d15b2383459e849b002a448c033812b026e2cdc7394b3d88b62cf256cc45b15b22cf68548e7c95b32b647424b3b8d5237d256cc4a70936116c73e88eb1d16170456c94489673379c161845d163631f45cd4b379c6e3a2c3ebc10b005e1f5a59ac95f13de0ec45074b33899a45da1a6c34106992cc63e291ae8da31b44a634b2f8cae0e3c13a963104912cb60108248965304b45944b2b803e03dc1ee80fc9653056cabc4b27871e09d49d54b2582be45c2591c4b50ed2434a584cbd30f9e50a2572cb09022e2b92590d5550af12c7e9da91ec963b29a4965453d8e3a14f258dce7304aa399a154cbe9096211d203fc2a900fd2c66a22901109da172c87e857885730ae432e824b048a0e2c1464b17a18a452c2d8875b1a82483258ac74122992c4e2c1923c96230ddc17b907e961f0f9c1b782e525412c360908eb29613366c57281251d6d1dfe3a3877e9607) (q (ReplayFast.packedGroup 6 0x1d9c3d7818f08b62adc5d183130e160c1c5e691690e821d1c5fe82cb1f960e844fc879913f92ff65f889bb0cf629725f8c79917fa26fa5e6cdad086e36fa183c4a900420fc41834ba39746116c6708ce510c52e8e22d8e690ece087452b8ab70f5e063c22d8bd9086e3e8c19089e90f4616fc4f04ab7831e1ebc38e845b156e39a46708862956f116c6054a57804200542fa82028ecf1ebc331818f09422f345d1876714ae1c7437f8ab70a56146403b91690e822aca55bcab717e2265c3198a2c956f1c74189886329ea17d447f8c0f156d23feb1588fe97e31c7437f845b17e218cc31b86231826306c8b4874114c2287452a879b08fa290c28f8a38983736ac21b8dba982736344314bf1931e2b7c4cd8539016224d256fc79b13424e0c4d34a578ece2e8c5e6818f08be2b7c52b9383201e18e452e83670f46290c2cc8595130628e4063888b17af14a45164a5795be1d9c5d18bcd0cc6063c253849b08be116c2508bf100761ad433d900d1826268c4dd8a5714ca18d43cd8a1f148a306c33a886308fa28ec2908515129a28bc05889e921021d1c5eb89f898371c8c23e8a3a98270d9c3cc8a5314b61bb42e1942c97e312a424d868517fa297256fc7671746063c33b8adf174619fc2f884a908be008422e8bcba0e609223b3cba3179a1d9c0c784a9093611744c98bcb11fe2fc438f93830e821a146bc90a497e328343318a1114161e5c33b86350c3e281450389ff14121bb42e185db1132239c376872b06da24fc23e852114052f2e3b38b9317471d9c0c78ba317962fc45b286350c3e2dc45bb8c13141a102c507879d140a30662ca8c1788fa280a609c18f17462fc45e58c1317fa3056532879514c5304e3d78bcd17462f2c0c7876717e22d9411e862900760a3c22d871f10de09dc5cd8c0b1f5a3b648258fca981710dc72e4ba3979a1d9c0c7845f132626945bf8ba30f42403c4d0899b133e18c44ca859508fa26625e6c767179a264c2548021048a092c5d58c0b181f19ec4d04c0b831e2e8c80a89a118131ad496c4c078e3a12a424d845f09421d1c8d0877a979b12a422f80210942428c1258bab179a1c74319862d17e249d43a3877a979b2eac2548021049609143b3818f179a102c80a92d90d6a282a205ca0d1422102c5054bcd89520084122818f179a2ff45328a5d0f2a19ec5314bfd8f3e1e64533867b14c12f365d584a90042092c831818f08be117480a907325b21ad45e695070e12279c52e8a2d0f46290c9c685990b2a23944c18a3920d2514a214c42920cd2fee0c78bc10f3e1e542cc8a6497eb063c5078a0d0f221e74508859914092fc6254849b0c6618b43404be797b23f2c21d8f8497b310dc21c8f8097af0e847344bcf925e2f263cf892c8ecf1ebc25480210ece0ddc5da8767179209d45e54bcd8952126c25086b50d5a18643404bcb8952126c3438629038d2f263b383770f5e12a40108bd908a226461eb895587d6092247fc4a9093618cc31686848ecf1ebc22d8021002a1d9c47f89a1007619ec33b898b133a0804a28898f03c636644318bb691ff1d9c3d7818f06860cec19e837b06de218c4d184551342126c22d80150d6a19ec833898b269a269c5c2879700d206cc4cd47678f5e063c4d289a10d6a1d9c4d187910f3a269c4cd841d0f1e1664399874d0b2a25d44c88999018e23fc1b7898f07564c549c648ff883a41fc228817b03560e7447489548ecf1ebc4d089a50cc612a424d861b0c4a0dec4cf8689133a170c37985db115e23fc5db839d07d20f4c4aa89910e721d9c2b78571133614ac4cb4bc793420ddc5054bc5835224b22cdc8990b352f063cf87a114892eee4a6879f127d2ede2548021176b4a845d48450976309d42284bad80361284041819b010d2eae254802104ea09125d4c41704952e9619f9054974726943ca89a6974306cc4954b9f8e3e1d048b44acd86b62b325cdc4a90936218c13a8688973312a42508b1106ee1fd43594b95a13e2c440d383fe970b2eb476c8ecf049e3b025c1ca1f14421e445114b819606270a5bfcb7913492df6173927a96f718b40fe4b7796ee2962598d3e9166221da5bcc9930f3e268a5bbca570f3e28225b8c9ff143e1e7c51047af831e1aec3d78b711b1a2d0a5b8c4a909360a04343871d0e3e2dc45baca6114ba1e645054b7187ae2b2a3d7c6bb031e129c25087af06860d3c38e871f14c229743cb87991486282c88e819f08a52db6177892a842308447f185b71f152da6253849b0a6614e42c34b678952129c1bd904508a52d9652f8a5d0f3e282a59ec09112552cee22d8e7696372c6c52147af8d7612a424d87af2bb92ce649781a9148d2c6e52f879d14b91ebe16184810f5d2b7e530879914b92b664f0879b13d91ebe3d78acb8952008413582488f5f1aec24d845d0e8e42946b6448f94c21e5452f418f88b639f45b28e8f16ce00ac0c7848f15b212a401080150f5e1aec73390a901322b2c48b892102ca094459c86350c4e4434a1c94cd1f8d1ebe5b3802b031e12a424d86850b961ebc3de885f215211a23d7cb670f5e399c254818f09361a142fa86870056533c02a8da51b4e218c58d47af8952063c24d86850b961a1c5b38ad905860704742848b0f5e32bc0218adf167a218c59d4acb95b22c6c56591431f312d9622d8e7d16ce2da42478e0d1cce) (ReplayFast.packedGroup 6 0x303c609877d0b82063c01080150036007c891828d17be24b4a7284510f2e2f7449887412119304e60782f1044e063c254849b0042005435e8c130cea107484f80c50d46344c60e8067025645e260ec4a908be008400a845d051a325412585f920e5304e22d8e79036624bc3ae8e68981f0bc4113818f07c60fa435e8c0f036606c45d84c0f87a60fac25480210cea301e351824a976b25c44b7879d12cd2eae22d846d12212b9e22d87df9836170423647afabf257da3c2c2f1095200843b3c2e50489176e427824487af063c2548021048a092442786a307ae0dec33a430787ae092211ec4a900425812113c2270f5e11742ed803b0d6a08f418387850fbe106416082750ece0d4c57381c68fbf2eac1834785860e08f43c285db0076089c3d7818f08be11743ef83d3082e071c2f890730cea08fc22b834315cf0e4485247df860e1d9e254802104ea092233ac6750ece29243c88a468ecf1e5c3ce8a668ceb298c5328793148908fe00d84a1036608fa2efc3d1049110be4bf896713ea16e44a24307844e1ebc2548021060e0dbc5da4307860e17c42ed86790ece087452b823d0f0a10bc0c784a908be116c010845d049241cc73485df049e26f44dd8791137d177e22d8e4e860f1ebc11387850ece087411e84a909361a2452b84550cc609dc1838bad012624b448d8927271a077c47688af0bbd0c1e2ed86b508be1ebc1138ba50c261e143b3821d0c7e122411e84a909361a24126842f060e116c14786751c0600a48a18e748ceb116c7d982d122424f7a11ec7850bb61ad401d8227060e1d9c10e87af031e12a4253849b08be116c010801b09421d4c33d8677047a51446058d991f663ee4431867508aa2e947da86130b6218fc244936d10fe225c3d38783048a471420c82c112d606cc9cc47858bb600ec25480210e3a1e1433d8863180e09223c2c5db0e3a00ec3c2872f22d10a4e497891b1252083414947858bb6089c31284a909361a243d782751825176e33180770952126c2ed86810be21e14113837b0e3a1a1c3d784a708be12848b48c1307c60fa41e9828b22ea1d4483f8c0f232a2cec3ef81ad0a662b9a3efc4a703f61f7c22d8c1b98a2380a607c3e30a72303a609c37b0952129c8648f4108a1303e1bd84a9094e0fa41e9875120fe06cc5d8c91b121e2e1605689108f0b12a424d85db0d0217c434382270f5e11745c2868b0f0a42941a78bb08f0b1e14254849b0d0e0f4c1f483e3031e2c6c2538751083a115c0d88c0993ce2e6e4a58b93815a25b25c2c4a909361a1c11387af08b612841a1833b22d21e141f4828b089245d4591c46d12d91e160c78b1b094e126c00a801f08aa42f40d9819f01ee019c591882d12d9176e1138767043a1ebc24d845b002a176c11e878506860cec43189b908aa2e1453bc06d034e01a23c2c22728a210bc3b387af08b626e44f382c503b6273c6cb8d9910c64a822edc2270f5e12a401083eb0bb60dec5da45db8f5e089c1f58ba50ece087433f8cad0cc612a424d845f094218ec2ed8613265e10649508d1306760d641bc91a113ce293422d845d03be1bec2ef889911ce1e1451688ad8e12142a3c2c0b10e5625322edc767043a19fc656822707d61ebc254849b08be128420e87411a26114419d8379234248f4248c9e70817252c0588a2c866f25ec2cf8a0285270d7437b8490844f089c13a8227060e1d9c0c789af141600ec10e84a908b6008411e82490526281c5cd81dd1b31089e24d8227002a116c3d78307135e1d9c10e823d170a01b42178a0b0d6a0b144e1869f14121c6401d8663031e12a401082490526281c34481dd0b86177c9c191c50e8e301c6ca8fb9115a28449bd8b13141a1e147da8a010dda13c43db429388be117431286770be22834507907314ed08f60108015248d089e113829304e253d45c98307031e283c506879d140a1bac3b3836b0e2a0cdc503840b16ca198c11e869f13de28245fa830d041a170c2ca897b0bb6280c20788af018e20c25c9c307031e0a4c113827129ea102c5b284a90042092c60490148d3f117c34f900c85270c1c5c94227860e2e4c18389d90ece087452b8307141e1d9c1ae842f0cc612a424d845b066e281c34081df1f5a177c35a83ab116a3ee44f78811047a089c14989c2866f0c1c33c8a0a8457037c7ac422584560cdc1124c0ba996076c0ee89e297fb11f428f8a02885f1ebc21748dd93fe23743158b6497e323745b2862b14392376313862516e110be22d8e5c860f1ebc22d8e5d031e116c21d8e3f0ece0b2c1838663031e23742478bf1182a186c312842f179b1eac533879b148d1eae3d08795149110be3d5819d085d1eae4978795126110be217843b06c6116c3d5892f14ce29644c381af0e2e08344a780c119be4a8a3d5c42f06c6116c3ca893114b6294c4c481af0e32083437985c312a2176c060889919be1eaa46ec307031e12a4253849b08be116c22e801f11ba1a0452f892b0be21e848398a4313ee06a40ce896d01ee260c06f8e2c91bb1d9c0c78437060e116c46e8625038e09d473448dd831e10ec21b82c90856117c5c0900f2c022ddc399874d041a2e8c46e8bc10f3e2fec2ca892d13f2261451d81a9018e23a44b748dd94c624bc4fd8a47035206740d78971130e23744a74ba38f421e8c5314ab79782298c3d18a46860f))) (q (ReplayFast.packedGroup 6 0x20347e88ecf0aee371c2a6480d8876015c759459b83a2298c5b281f303ea187c4f58a5116ee1bc42e1859b0bc10ebe0c78a630f32299c0c68b6509520084611414b937a07440c78a630f32299c38f83670e2a06345b2803b1746291c22f8021002a11744d2820103fa0b2c387916920e6185439989fb16ee0c3420283af041a088c404880d107641f442a90c3087a052c613c599130d30960c78a630f32299c0c68b65095200846098c23983e0912610c45f08b6076c0ee89eb14a21c3c3024c1f89520084b00874d0491307616d94ae8103006c25085990101302625480211811304e0c7818d16ca089c2548021167224bc604c05f05e60a3404a86bd07ba4a3a59ccba3167125965d18a4716ca0fbc6048965035224ba604c43b0872254c72d496588b63e145ec895385e624ba0cac23d12a625945f0819507de53d20cacbe117ba27ac1138bad14a2116c4d281df1f6a30240c784a708b6128429c8a470a4e16d47bc81950b49302622d845d1812303e381850a9813253c0588a30975b117c22d8bac97c32f44010801517c22f741014be187de55024b2c953004200544b28bd104022f763198a5e97a3189452f4965847a089c22f845b174225945d6c7010c092e862548021173a53d24b2c95314a226f4254802113d61bec80481e3105222bc52f82450d3e29644aec5c30bc1254e11e8227095200843be86ff0eee1d1c1fa82488f67116c73c430788be116c302862d269908f60c68227031e257c11e830712de1ecc3d0879b12e225cc37f938e8f671ecc4ad830712de550438e83130e0a45a41fe8a948f67259c183896f047a116c22e8953126625744b886ff0a161eca4aec31b060e25bc11e818d12be089c0c7845f08b611743a987952cce25cc1fd90730e061eca4a9c3070a7225ba183c23d031a257c113818f06ce1e7c3d1879912e2259c4b9938f0b321c244a989630b2a44bc4b2423d831a257c0c784a708be116c22e801b0942007c11e830712de1e8c3cc896712e625b42be871f270616643a0803b12c6021c07b895320f245a480a870b12ba256c1cf8f591e4602c40a68933122206bc7c24307831a257c11e8227031e117c22e871d060e259c3cd896d12e62db601d907916290c1e0c6895f047a1c7422f845b08ba15f429c8963126617048d890792a8202c44ad423d831e129c24d858d12e2163c3cf852b12dd06360c6823d17420c1a1e0ca5d14c21e4452f4307831a063c1e08bad16da0c1c5e88a4314c2160c3c98a5e860f0c1c0c68227031e116c3be966714bd2f4611e83c1175a068c183818d2a8212425d6c18d047a0f040d18307044e063c58d877d0b06426c2484b6d847a0c1c1138b1509360f040d38197031e129c22d8b6d0a32161cb33892e96db129c25085a4927b1e5c52e43c1894e0f04183822709361df42c487090ef21d1c0c6845b213625b44f389f7075239a21e0c307031a063c253849b002a2c6c2c69541127a019c22d896d14be279c1e08fdc927b063c0c68b1b060e550411e81ad181107ee253870303f50c1e11e818d127a0c1c0d3892a860f12a4010830714ee129c00f8b6d01ee066c495493d847a0e740bd818d094e007c1f483d307d625b407d89f714be2db45ad819b0366260c49e8a4296db25b4253849b08b6306c5d0858c847b12a40108b6d048a063411e82e312552db611e818d16d92dbe01080150e0e2dba5d5c4a9004226425d2c1e311ad2c8e01091a892af0bbc2ed42938936005403382ef00d908f60c68455047a53841f183d30526115c1bc8c0888db252c05689e6852712a40108bd0847b115400a8021031a12a424d8be10952116c010824907aa0e3c591418d8952126c0108015047a063411f82fb08aa2f8411e818d047e0bec1398454831b0a4c11e845b031e129c00f878508aa0634a7083d307d603ec236897112de1e444b980c51755063611e818d0fea0d0c11382930f0a115401d818f175a26ec4ab89bd0f2252bc4df495788be116c22e8956831b08f43c2801b094206345d2495787da41e4117895697530f4c1254ba5847a1e1422a84a7003e2f7ca7083d301f602545d5476785e21d9a149c23d095200841bd87f505260bc41224293847a0dec3fa84a900422ea422b423f893600545ad806905e2115211ec227047a0dec30d823f05e20a4c5d28b5b21924a8420186bc974b08f4149823f05e2186c1bd82270952128406286bd0d6609cc9504293847e089c11e837b05e22edc1e984a90042189431983e304960fac1ce861b0d7a0a4c15d809312290a4e11386bd0576024c1498926847f12a40108767044e08f411f802106f612a49508244847f29dc253845b003e112c5d68917034e066c4ab80f717f2380a11ec22700762f7453b823f047a112c5d68ba50366245a5d6c45b0952008400a87af09260f44a604ba594ee063c22f845b08ba007c4dd89b512ae1e5c3ce89bf137a1c7c83c9557183508fe5ee8a77044e063c22d8ba5175a08fc17284192bfa4a841b7934d0f5e26ec4da8797181e1a8c4df4ba597ba12a401087671749303e3cb879d137e419c4de4ba597ba29dc113818f08b600545d28c0f2bfa4a84ac1836f0d46457c3d78917137626fc0d987971369303e5ee8bdf8952552a53bc49b002a29da5eec2f1044e1af46078c130efa2f740cd80c511f52f7617882270d7a) (q (ReplayFast.packedGroup 6 0x46c483c4829844a1bfc11e81950b020cdc2e581f5044e063c22d87b70dbe365c3bc83f518151ede37f871d08be116c22e907922d22c543a38ad903be3eb41cf89f50f3627f2112c33703ea063c11289eb06b61bec5ee89a503be297c30d8a59041a170c2f088b50f6a204419184370445089619b81f5032a08f4113818f08b61e843db88831cf21d74414822513c120a60c7822708b639e43ae83370cd207d40ca823d044a26ac2f1891a844b116c0ef8fad159a04ec4148f79101e10ec11248838de61e842b289e71486147c0ef857f14722b3451684db11f220aa3dbc1f5031e1e840ca823d0f6e279c521857f145a2156058853912951ede19b86f303ea063c3d081950aca08f4113845b1cf21d54319898f13360c2c2bf851f132e266438d84db09f6220c44487b70f6a173c566433783ea065411e818d044e063c42a833711ba2eb452889e30f4228fc2bf853911df2d2451448dd96ca2dfc3148a510f3e293a42ac45f08b6160431195d30eb328fc3d18a4e8c47117c22e871d175a28fc3cd8a4d16da294a19bc1f5032a159411e8227031e0cdc52889e30f3e1e8437b8a4d149e28fc2bf851f145228dc26d892709f6178c4448c0b0f6a2b3219bc1f506c6065411e818d044e063c253849b08be116c3029645175a1c345b285871cf20cdc5318c1513d21d74b008b03110a26ec49685e38352302219bc18f044e07d45d6823d0f3e27ac60988ef137907d60ca818d044e063c253849b08be116c0fa83370c0a2eb4383870d11ba28345078b650b0e1e4430a895314210cde0fa81950aca08f40c68227031e117c22e8a070c4600ec19b8a0f0b02160c5028a010df21d644c9861f0c662824506879714221c7c9c190791386178c10789d9271a239439388b703c624044d7868d104b0bb435e4759831a281c19b8a0f044e116c3118e79007607d40ca823d08be11743ac83f5104a41e46058d988eb3063411e8195066e283c2c18a010df2160450281f50aca178c4ec81df10aa1d64506485588b607d40c68337141e08f40ca8581140a178c4ec81df1f5a188c11384a900421bfc3bc874713de0e9c12582db1d2e0a322f1c18d044e063c38594f50ef228343a0879714210cde113845b0c4639e40fa8195047a06340c786f30eba1d5433489af10aa283438a87910f3a2844502857f1402277c4c98c1d06d6270c10585e31f5a36e42e781df13b252b449f872b11ca239c1968acf066d277e0fa8195047a089c254802105da277c09d83dd1812092c04089e5884e1a8cb2449df83ea08f40c682272016247a42ac18d044e116c3118e79031e1d740fa8195047a2154319899290ab178c22d8fad29ea077c4ec45e388b639e433489af0952008409d8135027a0f744ef8f7929363d2c76080e9258e1f0478790f116d62b547d141f58c4608f40fa85e3073a0634503822708b639e441289d90df621543d98a0c904b0fcc1f78a0f0cd226ba2f1c18d03ea281c0e881950aca08f4113818f08b6178c50786f30c4639e43ae8669135e2094506879d140a15fc500885503e6264c393876290ab281c0e88021002a276410195090c3e20a450488af12b920962f1862303ea0654253849b0042005441285870e0649fc3198202904b0634311861b0c6228245fe89fe8bc707d40ca8565047a06342c08583140a28042f18a0a8eb31c9c9c645e3831a281c37c81d1044e063c2f18a0d0f2e28443938741271a1de438589d88bc7008400a8633050b550410141f5832a08f40c68227031e07d414285810e0e1de4502874114221e5c505862514190a160c68a0b031a283c113818f08be116c22e8e790eba1d646de85f911ba18a431286151326283450487910f3a0dac106847d1422281450190730b3e148441289ee83eb074411e818d073a0a141fa83ef03ea283c4ec89930dee0d74191882711ce188c3d9876314190a1611e818d09520a142f1849387b2124a2f1ca0f031e12a4010801503fa18b45068b650f22284460f85e2850b12a41f08492832b08f40ca84a9031a21541428a0e92a7254c50449df8cd2077c4d783ef13b1254e0c68c1890ab063c113845b1cf21d6c59d482592f64dbc49f47b38042005431286332b61188e0c68a0a8a9b0fbc5ce4195847a116c0c78227032a599c2a683ef0f6609b431147b38a9a116c0c782270f3e1d4c0c68b650f6641c4179892c8f67063c113845b0f3e2f0421d8bc52709188e22d818f044e20943d08bad0f66290c52689e70a3e28e40ef8623134120967db875b1f69188e29a8623143a203623e8a548f67089c5d6818f0f42116c73c875b1f6a18cc3d9861b0c6220340ef899b133e265423e851f133120364f089e513b611f428f89de8f6728fc30d86310b37292c50c847d0a3e28da2a6c2270b3615344068633175a26e452686690f6520361138bad031e116c73c875b1f6a20345d0866918162672406c45b1f6a089c5d6898b152a302a2cdc45b031e089cb3384a9004200545ae845b031e089cb3384a9004200542a6862d173a08122a6c18f0f3e1d4c0c684a900422d946118c14832b12a40ca823d050b089c3be83f500422d7a0cac195047a0634113818f08b62e8c5b28a631cf230941d7859b1672254c12681d108b6008400a8bd917ce0fbc1ee82852b6227ac4fd85cb2a12101433988251192233441d903f0f86) (ReplayFast.packedGroup 6 0x9cc80a422b829603fc0c78109156e06740f98ae683f312a40108c0683e7129c00f859901ed067660a879f0f32299a084c14b01fe089c0c784a708b6007c08481f306261c2c11e80fb173e07e43cc88f913fa29843ef83130e162e7c07f849b08b60054036806707e20bcc1158be7033a26220fcc3130e162e7c0a580ff031a089c0c7849b002a28443cb8a05076e01b484e83f113261df4199836b0aca15f40e881f91402281c40586ef0e4d0ede0c6818f06261c2c5cf8a110f2e281400f814b01fe129c113823d01f62b9a0fbc1f70ef90ebe0d7891e866f1c7c3a0803b22d107ce0a5818d08b611740f989d9066e02cc4568a00866f063c0c6814b07460cdc5088797140a15f45a543a38076282a19bc7410e3e45a43848b4a83e7063c22f845b08ba1e8c3cc81f30e12142c2be88f914861c7c3a0803b14d107ce0f981f48653052c00f9557065107d6113877d029603fc24d845b002a07d4113877d029603fc253801f273d0ca622d80ff093600540fad4b7183507ce0a580ff094e126c2c481f301fe129c22d801f032a166407b901503ea08ac4eb80b313e508ae1d1822a83eb25dc059897c83e7129c24d80ff0b12117c22d845d003e1dcc0ca871f0b3241cc83c80f70076356c4c180df13ed065651980b313d904260a5818d031e28340fa81f30afa28bc0ca818f0296063450681f50afa28bc07f8227094e007c11e80fb02120a16057894c82131c2c18980ff0936117c22d845d06e643541989079296235740848d16847b1c2c3a383db0ef107de2548021044907ce22d845d115a089c3be814b095200840fb874703e608961f8824883ef28bc113814b0eee1c2c0ca41f591f2291438f8741105200ec8b487090e1607ce5178195816627a20a5c18d044e063c254849b08be116c010845d047a06540fa8225050a052c0fb85810b0623e438f874106522914414803b270641e48b48b6f046a07ca194c18f044e063411e819503ea0894142814b03ee160447c87410e3e160c0e8856508be11741b387a31486289c01d86ef20f242343ac87270e5507de0e8845b004200545b28ab71cf215fc0fb8b7f04060d8c30a8b77041a0ca43cf8a3113d61bbc65f843711ad0ca64f48a2f14c61bd43ae8c4085db0bcc86541f796ca18a430f8b7703ee22d444c87b511ce0bb44f48acd14c50bb63cf938d13d507de0fb879f146229442e186ef0bc107de5278a630de625720f9cbe726be45e20a5c1f3031e07d41428227047a065419b8ab7031a2d94112845b004200540a5870f065208041db892f08b6063c11e81f5050a06341138195066e2d9455b822503e6052c194801500421c3c10083b7179107ce113845b031e0a1411e819503ea0cdc73c822503ee07cc1d7879f149e19a44dd414b844e116c0c78285031a08f40ca81f5066e2d9473c822503a2117c22e8b7f06c60bb40fc861502962ddc3cf8755041a30544dd9073059627e4111880910764062176cb6500420054ad882ed04010ede0d482f317cd0bb655b845b0b822f9c1798bce850b0894010801505da0fe41db862505090ede17681f5032a08f4113818f076e160458a8888876f0fe411281d103ea08f4010801509260e7c1018be10c2e29544f389a1041a0d6c1db86f71881124e176954087f30bb40fa818f0952117c010845d0c66237424783f92c561c145e543f9831e18cc0fa88dd0c5a08940e881950aca08f41cf8be10f420fe2176c49303ea08f4441822505da0e7c5f0839d03a2065401080152b62185c5b487b31296279c4d08a5506ca1bdc5394493844a08f43d9862d03ea063c11e8883044a0bb41cf8be10f4207440ca856507f3279c5218a4d0df62b342bf851f105628b451c888709b613ea1cfc021002a2dec10242ed847a08942548492844b089454a822503ea065411e818d044e063c254802105da1e7c3cc833716ca25946118a66866f063c2c083f3073d0bb611281f5032a08f4113818f066e0bb42c0839f8e16425447c4337895200842a642ed831e089c22d818d16ca07d455b823d0952008449681a90bc62f9c1738244844b07d40ca823d031a089c0c7845f08b6117419b85cb044a20945b28ab71cf215fc389839f14c627a460a86690eba41cc4dd85e301020fe47d681df05da2dfa1fcc45b027604d409e949b05da2de40ef8f791e963b049638f0e85db12a401082ec873f089419b85cb104a08f40ca818f03ea2adc2bf8713031a2d94113845f08ba1e7c3cc89eb14ce41cc4fd839f1332304c1fc42ed85da2794125499988b63eb40ef81e3134a26644de4825844a07d40ca823d031e16044128953948620a63d18a5c904b063c0fa8225047a06542c088f90e3e160c19b822708be116c22e803b20f220943d189e912a6077c0f1882913762666176828d02722f9a4a9c8f90936116c7d68439073e3de44fc935f2029209601d818f11f21c7c3a091690dd24e0c4f08a45139220944cd81df059259b2412d383139200ec38f874122d21ba4113861f1482083c30f8a4106b61cac47288e7116e209c48090090d1a20944da48f991f229243cc8a4491f31e8c3cd8a649053266c3d189a2844b07d40ca823d044e063c11285811052220c58a88dd0c66266c3cd89a691bb089c4418b15047a06542c081f5031e2226530879b1485220e38e8195047a117c22d845d0276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x147c51c847d17e10bb60a5808d031e042417683290a56166424785350c4a101a200cbbf14350b264e389971456250c51289f305921c640618400880f288c529846314650ca60c787a1179a167c51a818f0a9a186c3188a4108fa285a176c14b011a063c3d082ed0a9a27244bf863313360b240c7854d179a117c22e861b0c62290450b8719065214cc381894520e603044fa8401861a342a176c14b011a1004319814b011a14ac20082ed0c4a14d4084861b080e166a213c47d146d101e3798669080e118c2134407932a27142038a1a884f271c4cb8a2b080f0b1c1b1820b03ba170c9ae4401811a063c22f845d091e273c4c1852b0a3e101c5168a390e361004526862d0e02268429c907306c6082c164894b13ee060418683a50dfa2142200c10908c60d6e29a8a1c85db052c04681090042005400d801f0a6a0bb44b086250f0e118c295896285db052c046853500361284043835b080226c41768920880314ac08484011246118c31289268803042404b82f30747189429589b708c626ca1b9c98108c625f21adc1a9123206a4489814b011a06940d4817b121e0304319891504160b243f1429f9436187c4ca408d831e1e7c215801b094225bc5b28ab7033a2fec04689f90e9a5804043829f13762f1449682ed85e62b4214fc4a90042549a046cbfb031e10ac3cf84a900420e0439c83a506e62eec046836306b62dfc4f4958f049102360c78401156e0c341c0842b033a0e8c4c2840916ca0a7c2ca8a3b018e0bb44dd82db070a20fc400808d08761a6c72d42ed895200841268248853f100455b81a5061a2614204842b16ca117c5c0892d05da26ec16386c3107e210441e881910a610f414f8209041e184c5bb429f9002053c14f4401956e06944c28409033a10ac5b2868d0d3a1a8c5bb8b81041e24b417689bb058e1b0c40a82a086e70e9439c830d0856063c3cf8ab7033a0e8c5fd898508122d941b2818101820dcc40082e1811a1a743518b77041e2e02046c209031e2d9422f861316ee083c1068b8116fe109c17082c100de055c046838487471c6c2ca8a3a86e7063c3cf8bfb130a0e94204883f20d90ca6084818f0a9a289c312822588c628fa0faca4d08c628b20a5c0ff0952126c25081f50626089438e840102961c14aa084fb22d245d45fc83292cb2381a194c49b01fe13ec25484a12a821c74189870522d245d45fc845b0a7214d419480af20ca284a194c45b20ca2502112c0ff031e1e7c2158109156e06740f98225047a28bc0578bbb06521c3c52784630a6e2dc2194c373156e03fc24d90d5066252c410981af125908f622d845d045f1c442854225831e16ec55b41f581fe063c3d081f50296065429c89e10166289a0fac79f08562adc4f480ad01662eec2968a2e832b16844ee80ad1285063651680b313cd052e29581fa8213063c0c6814b021208bc11281f5044e08f42958194847b063c0fa823d029608943ca89eb065202b44a743298212063c11781f5031a14e4113423d82960424112818d13b202b4059893f0a662802113cbcd1422283c3c98a0483eb089411781090e3a052c07f818d044e063c25484a70936008400a86ff03ea0ca42c4823d0a660e8c8b4874707f618cc3128203049611b431187b715bd11b64ec80ad127d0fee4448a0a874700ec44483a2865316ec0fa423d83ea0894084814b01fe129c24d858913c214cc0568944844b089c2548021065208f41fd82250ef90fee194810906261c7422f845d072741e4aa04329821208bc0a580ff031e129c24d83fb08da1eac194839288db063c11783fb0212123c30d863114ce288452c879b148e147c1fcc47d14790e4e113845b031e08bc1fd8e790952129c084871d06261c148b4875102960eec3d58fe107260fe21fdc1090e3a0c4c3829169045e052c07f818d044e063c25484a70936116c2508a11141e1e4c50283f90a5639e48ba858f0eba3f82117c109029603fc0c684a70936117c22d845d003e11b41178a0f07f61c1483980fb13de0fe4502858d0ade3d8450580df0c62186c4bd89ff1412167c60b43fb831a11b411789d9141e04240a580ff044e063c22f845b08ba1004b3383fb20e61c0c5a5446d8212052c07f8227094e126c37f8741173e1ddc189803b0b761624299846c845f04240a580ff044e129c24d845b0bc614cc2c7822f0296178408485e30a6627ac37dc0b31461178e2f1814b01fe0424200822708b608be1178e788803129c24d858d065314ac2c7422f831e1d6c0a583bb0bc203fc0c6822708b63f841948401045e3e2c13f843b20e1178e0a585e1129e02b44f545e18212052c07f84a70936117c22d845d003e1c1483980fb07f2163460d8109029603fc24d85e1229e53d22f0c49b029603fc5a6454d94be1e8452144fb952a52c4aa043f98212052c07f849b152a5504a588ae6876f1c2c5cf422b91f2234a084c14b01fe06340c784a9004204245b2822b141a283c3c8879d142228140f983f90e9a580412283b715cd0fe60a580ff031a08ac0c78109141e28343ce8a050f2228440f9822708b639e43ad87550eba0fe4249cbf512f50fe64f780ff094e126c22d80df070e3d84421858f0fe204a40be83db8a5a24fa115c227031e06340848b65029603fc254849b0042005455b819d03e608ac036806705e61af4351824b076f) (ReplayFast.packedGroup 6 0x6940d8c5bf140906ae0d4891e8253007c25380fd011a25ec4f78739031e1e74502895f166a0e1c06f883f10861fc4094857114020f6c207830d00720234508818f16ca030417083bc834b063c033879d02f600e42538021002a006c00f81ab01fe067c33a8b1b29ca1074062819b0ff226d407b83c3034627d439c842e833f063c3ce81ab01fe05ec253801f033e06cc0d880f71256244c498890f034a068c48e41a581821ce40d241ab83b606ac0d9891083b7008400a801b003e259c0d394e483470f0480a4199882e0dbc1e8845080cf00e404684a900422834532841d00ce0dbc0cc8d130bbe11420ccc08d141a063c1d8846d1635019e0468a0d00ce06641d8896f13d20234506818f163606c41f24067811a28344f4846d00ce076c4a64199834e24b2033c18f163629140468a0d0072299420e84a70936005400f8379035a06640d18451130a03dc4b7858d00ce15bc1e089f901be25221e0c4a900421d341e98223ac0209120edc92d034e1b1a01cc08d031e1e0c1118675078200e43c88a0d03b610f4236c1b3125910f60c78791076210f420b89e908aa115c1ea83790e5110f60c7879113d21cd438b84a9094e008400f89f908220ec422a8b2d07d225bc07d843d13460ddc3fa824a887b0eac185835d08da2744105843d08ae106c4c2838701be20fc712880102fa02cc063894d145e146c51d446d8fea10f61bc83e5815a25320edc223011a063c01c8791141a1e0c1e08675095200841b781db0fea0d8c12543b185f624b21b1c36f082e3cfa0edc36f031e1e44254802102f6067c0d881ab130a25344b780c103b627e420b83d10ece11420edc735034b0ec44744039831e088c3c18675011a283c0ed8a31007214dc4a781a5035607c60578970834b063c1118783078219d40468a0f034a07c41f28363217907c60f8818f04461e0c1e0808d141e06941b787f50cea00e4253801b0942007c28e85ad083653dc22b83d105f6020c6c541f1831e088c3c183c1011a283c1b1834c8073076c518808d141e06941b7818f04461e0c1e0803b0cea042422f845b0036007c5c1846314a21c3c191938907f206c401c890308a60d5447e83d103e10fe64b88a31015e253a0edc223011a283c0c787830782076c1b1c2fb125d076e3c1818f04460f0401d808d141e069438883230cea0dbc0ed8456864712a4253834f082e2a420edc1b3125d06961118a63011a283c0c78783078219d44f58361034a0ddc17b861f14b218a4528950b11ca22dc58289d308320b7448181ab129e02b44b841a5834a28c411189eb011a283c0c78783078219d40ed8529134a29440ef8a630de20d8433a863f2a161a7c47688e713a6203c4139675064626f4497839d0459076e0d28a310446063c3c183c10cea18543138a59170614541fc41a593d6076c52c8363034a26921b1c18f04461e0c1e081090c5218d452884631705076e111818f0f060f04084861503b5089e0d9845683b72944231861d144106961118a630de21d8c476880f041a0d840c787830cea4e7484981db058626f40468a0f016602c44b8894f034a5382111c783044e088c1adc31306b5088e0c7822306c614ac516885513cd0d8e52f87931485088e3188625044629443c18109094e1284510846314620d8c21e42238c4a00ec1138783031e1e4c1118a3f06b614e431289e30a5623ba111c631031e1e4c3c184a70942088c1988363144e10f628c85a286c714ac28f8a2508fa186c5154331942e14ac5094223831e1e4c01d822706f61e0c0848463142e186c3198a1b132a0d6c4ed82230a3e2852111c1df06ba08340c787930212118c50b86f30e6a136c19887b5102202c4191822312820e74161935a86b71c7425484a70e0a45a43a883d12a810cc62e1871711821b24582830b061a27144ed89f105ca0f4495042278f060234084818f044e14ac5058a010c4a14d4503819d88c627fa046c109031e10ac04687830f2a089c0ce848f0a6a14ac31282ed9442062e518846314a102360468a67031e062c2158a6306ce0bb452886ed06b656f4198435b811a299c0c7818b156e10ac531836705da29441ad8b710a3a28f437687150b32108c4c389fb08120c34063882f031e2d94194863516fd0d6e5318109031e118c518950b11ca23c445b83310b32261c21189fb06b6145451e435b8e2a031ca3c8209831e117c104861308fa2dda198cb650d1a1a8c34e8b8116ee083c48042ed831e10ac0c5808d14ce2d9430a8b77156e0bb45b8859507f10ca65b2820d04162ddc34f8b8085db062c0c7842b0c4e2d920c5c08d17a20234084818f14a2062c176854c8317023452881090316291c176c5351442118c2958a3083170234533861b14b22944084845f08ba18cc31889a51442118c51885330e06253c839818b13f6083438c8405061a14cc4a783650a3228f40619027153d052e3818330811b063c22f87a102960234176832912ce2f342a6900f2c02189452086cd0e9a28fc31989f513360e941b1820d0b262784198c375065e1ecc198432985da052c04681090a560ca41ad85350d3e101c28f96010e661d3429c8633087a109c515847d1449109e2318427149510f64ca8a131432250450a89f114360d8c10686f501861c6c26d830d080a50d21adc329021207d41ad4329831e10ac30b862514aa)) (q (ReplayFast.packedGroup 6 0x14d40c3418d981626744c781e31315061e064852b025200e40c3835b146627b429c80b112a1061e1ce80c90a5604a41bd871d00ce042420e907f058607045a18187031a0a4c5ad805f2712213c1cf8bad03490636033812901920dec83f871d02120b0c0e08b43030e14ac0ed820905ae032c0648129083a019c3808307271207cc0c6891084131c7416181c116860c0413c8bad0195076e033812906f6032400d84a1109e02440d8c599010d06960d881db08c626c44e28995034a276a0edc9cb133a26dc0d289e28363265c4e389b3034a27720c3c52b021218b417a80cb924e24842318922819304a41bd806700720324530907f01960bd449540cb8252032c3818533030e019c1bd80390192298483f871d083a114c08482c303822d0c1ce845f0362279c0fd8a8313720c1c31e900f129626844e7835f110906c622e845f0e0641cc254802107c60922065c0c9030e2874033812906f600e4530907f0e3a10742298109058607045a184a70936161c0d88bad04f20e7c38084a708be117400f9073019603ec149821312d906c60fa81088357089451341878a7604a41bd852f00ce00e40648a61083a114c0108015030e279c1f186370c56080454a41878816032609480670072061c0d581b1019214ec2978951016228ca0d8c37b20fe0bec3188920835704a41bd81ab0c6206c20c3c12906f612240c381ab0363189401d871d0252019c01c81090952129c20389ed0e060d8c54841ab8252019c3fa84a90042107483f8f3b08a5061e244812906f6019c3fa8625007204240c384ed08c6101c4e5841d20fe2c4422982f1133a0e740d289b6830f1224094837b00ce1fd431280390212061c2998407138e107483f8b1108a60bc44cb839d136606961ae8884830f04a41bd80670fea00ec38e8039034a18cc8b4818716ce254449c8935073a41fc1ae888505e224da0d2c48900761c7422f86cd0e0614fa0c3c35f02520dec03387f50c4a00ec38e80390c6645a430d8b67073a06940c38a53139641fc44282f1136d06964d3907f033b0bec48a418786be164c0a5c20b041a2732094c039011a042422f845d142204a44ec814b1416189430d8335140e282449f835f030e118c500870320e618cc4f78993075608342c94187811a052c0c384a7093627fc29785870361061e0a5808d02522764046852b140214e4058893e829702340c78a0d0f3a281409489d90dee00e450885950b32280c4bd814b127e061c5b8808d016214a45004187811a28341858361030e27bc0468a0d0e2a063c5b28039142211f4504936f0d3a08220c3c0c7011a283438a818f16ca00e4508845f08ba1d3483984232c021a3434e8b8116ee104c1078831067222f444989011156281c3868a008297023401c8a11031e28343ce8a050b2a280c2cc897b018e04a44ec83610a5a222c500412980720234508871f031e117c22e831302962834375879d140a061c4af819d22d241cc39989ef166a0694501859912f604a41c380c702fa20fc49f888f0a5a22ac50041a588ba117c01c808d14220674839814b141a1bac0c7879d140a061c4af859f0a4225ec094817d127d0676046814b141a1bac0c7879d140a061c4af81090e221c3c5008a0708c62dc429b81a4830f02340c7803914220674500818716e21474501859912f6031c0468a0d031e2d9431a965316fd061e046819d030e28020cec45b08ba15fc1174187811a00e450881090952117c010845d08c6281c387907313de061c49f90d507de09220c3c18f16ca18a45bf8329011a28341b5871526de124a0a5c08d030e282c08486250c62052c0ce8a06830f02345058631030e27fa0c6c4a7093614ac2c784fb0425061e046895f00ce0424253849b0c4a0cd4503893f08c628042958a050b1a15bc0c38e4280cf00e40468067031a28440d58a0b0c36282419a81db036e167c501863108fa27fa0edc08d031a019c5058625140e04240ed814b05c106760ce8a0083b70234033818d13b2076c0d843358c4a281c08485331402118c29d89fe8363282c3128a07021206c4170ca0108c618c44ff41db811a063403381ab1416189450386f30072284430d8a09094e126c2c3813b025e14cc80a893f0c6627bc1af89930756207a0d5c08d031a06ac0c6808d00ce14ac1d7895f14020696057893e831b16fc0c6419f833e24ec4ad80af13b9067e0ca8963016224ca0c6c4a70942063420e841b0b5106360cf806706f611440c681a507d2019c0fd83d30c4a067c01c84a90042092c13a8631021252bc20341a580ce067c53b81a48363116c22e8c0e834b18940e380390952129c24d8021049206641ea83c1073e16344b98a49137e27b4529856f03c60cd20c6c19f00ce0dec22884a9094e126c010818d04920f542c684a90042177c254849b0d0e29dc033801f073e2eb40fd9557137225b452696590cd22f6a0c6c19f00ce0dec22883e91a2607ec0c6896c833f067c01c878514c21114033837b002a006c00f81a50f1e06c43658f328363129c250816382c654720d2c4a916460b5cb2d819f831e00e43c28a610896019c08480210942007c80a8423055646cc823927b033e188450e419fab161d7c3ae8e8680cf063c0d281b103b6019c3ce8039033e11ea0edc2fb03662c6a0d8c08d00ce063c3ce81b0834b063c033879d011a) (q (ReplayFast.packedGroup 6 0x894491435b844a020449183598e120a4a16ec709173d0a4e22d845d0b06142a112c359010208940ed892b0d1a02043a0871f08be117401d869d0dce24a438386ff0e16249c496891b116246049c64225926224ac276835b124a0d64040845f08b60d74496836b05261c1c33b86050c2a07444948225041a1a84476429389da0d6c4928109124e032c16e891905262c1430e892885270b7448c84ed06ba24b41ac89270102230445b881111ca59d41498917121e0bc41f5935a85bb02041728419161e0b7448d80b1121d0d7608486250a6a032a1adc109031e1e5c496892b0c4a18c4065435989da24544958629021218d406543398916397a192c40523f20c9219ac45f08ba0c4c69f421588be0852196c36d06ca2832194c41f10dd0c9639c8405074a0e12191c45b1f4a122c7d1408d811a019c507403980ce00e4533430b83a230820d2c5550349068e01681a2860f1c0418342e98cae2c9a170c26f15d10b761bc890281771c7c05d412982520542041c02701050b5e1438b88857b12dca3342af87ea25e2149c36d1015065e0cb839a847f09c4300422f86f641fa112c6ef0ec5086e258934884130af410d41db883a419a033c75300cd06c6009927081430c4405041a58dba0aba0d1c25b20350676013832482fb4f242e3412984b23422064c4c129d9020e1308864810324bc033c129031e03240408b1b00ce0bec0be40678106063c0648081163619d409480670952008422a819d07ae108c124419d831e0324040817d8042005400d801f125a1e74a7240838252063c06480810cea2c6c03384a70936007c17894e1081a11545da858d047e0f4c07d82128103020c29b817d0252019c01c808112a2068c22a819d06c60f5411289ec833b00e40338129033a02044a8817d03462cb422a814929c20f4c595897301be27f2040c19d0292020c0be80c90252019c0d284550102538420683d31656243c48e80df12210206033812902fa032404181a501022f7a0d2cb1105860bc417d82e5125a245448c89170c4e1bacb3681dd124d06760be80c90252019c0ce81a5083a2c440f9938903620bc417d892d122a245c48d83bf211506c60f9845501020f54b2e41a5810605f4064812900ce00e453289890346106c22a8457073a0ddc1b789a713da189c46b81df14a506760be812900ce00e40848015033a262420d81a3069a11540bc8061034a46444b985bb04250696094806708ae0d0c22a817d007612a4253849b08ba53841ea875124cd068e17d8930833b05f40948067033a068c040965c833b0bec2cc891282fb020c09480670072298420e819d13ce0d8c9c489f712da07cc29b894b01be16644c140df82fa037c712419d8106067429b894a833b020c0588bd6830f12a401081c68107032409480670072117c0c38a61083a0674041845706ee06948cc89d0834b0324094803914c21074033845706de27a41bc894d011a2f1c1ac8455073a22144dc94e10d8d020e0648187033a04a4033849b002a006c25081a513460ddc17a82dd05d2020c0348b3c834b03240c3819d0072298409484a9004208740d281b1038f0bbc12241b1819224b20d2c45f2331067609480390192061c530841d00ce023422f86eb033a0b0c0d28453073a06c44d0836b0e56239441d81c72332273a0e3c92b05de26e4442906f13ce0d8c4fb41b18252019c01c8a61083a0234375819d0586069422984a900420b7479d41a588be2f1c849820b041a273c8078a54833b04a401c8a61083a019c046845508ae0e741bc836f178e252c4f3908b13720fa45c94187819204a40338039021200ec0c3837705ee2c4430f82dd08ae299452d89d50836105c19187150dd6083c4c489fd0c52101c38889ed06c24dbc0ed4187819204a40338187034a18540d889a3133e0674375871520fe02041ac837906de263449a898f041e0c2c39588e5065a16644ba41b18c2a06c41bc87f520fe0b0c17d892d0dd6052c84941b18c2a06c44a68369076212a4010907f08aa02041b7839d13a227a44428ba9137506c600d84a10dd60dac0e3828f0416082483f845506de08bc84982c5052606c404b42939236245c1f48b84845f0e741b7893b110a24dc206890e838f1bac0e382c305ca27341069092838f41fc22a836f073a02044e08939211626a41f480ad12b1020683f833f09520084b0086a30e9a560c124840d010106960c380c90252019c01c8a65134e06944f681c713aa0b943fa845506f20e744a8908b137e0fa4112c0ad12e5071e01c81870192299437580670212269c105909305860b1449889bf013219e475241a58072032453286eb007604a4033836f0e1e1fd419189d508ae082c1044187807603240948067007204240c38a65080e294c4d386eb034a1fd44ea820b038e27b4388832308ae08261619092838f077c0e381db8a5a25420e3d09111ed06965298a65134e0de41b7895113da23dc0ef88ed0c7e203c34f967913a9061e0d2812900ce03240848187018a02640e38ea4830f11541ce818706de24b448a89272086246a0d2c7850251061e3fa907f05e20bec4968915124e245c48c86eb03ba5982064c12900ce00e4084837b019214ac0c386250a6a101c83f82fb0195061e064852b02520dec38e8067007204240c38b6708a60d1420e91690e0214d420341878192) (ReplayFast.packedGroup 6 0xe1c10ac0ad0071032e056803904160c540568407019602042548021042a1d9417d818f0f2e06ac0d982f6842b1e640c740b18c86085431c40ad866a02c405682290c8602040468331083a0bd41134335815a08a40624331811a0ddc321431b89163a02114c45b08ba08a41bc80b1015a0c560fa820a845308a421580ad05f30ec40c742298e3e1d0418680ad05f208a44f3430d88be11741e142f9815a2972114c0b1015a082c11482dd03e90b1e109833084530d840e082c30da60d1419d8315015a12a4010818f0452255422840b1815a1c7c04080b10e820d8c19a833b068a070416189e7058e282c22887f907da2e6a163c0b1015a10ac1b181c1031e0ec421d85bf1afd08a622d845d076216642ca897b1406031c4458a010afa142a111d00f0489066616f824481bf019c04081b3083a0bbca7083d30ff225c40f989fb129e037c61340c59636063a058c06714be02b638f8081007602c420e82fb0ff2019c0568363129e298c06289eb06de066419a907f08a227ec399817b0336069c1ce89870b7225c2062c08100760d8c06284a9004205fc3a6822282ff0c6c04080c500ce26f45ab8b9521162692056c0b100ce020417d841d0ff203140bf89bd129e298c528836d11ee1bb44738827045227aca8980ad073a42ec4b842298102031417d84a900420664124417f810202c406280b3895200849c18244816300ec1058081061a02349c18b9f05ba0d8c2cc86e90e160dcc065876506ce10241b480b113ba28a44e380b312c605fc11489b305e619ec35e868d0d3a28ac10795bd120108a61638229201102ce1578ba5136502c610583690e16020423183b711ae02c40e883d1035e02cc19882af031a0be41a843698e160dac23189dd07660ed41b489b286d70edc1d983b5136e0da6157833086bb4c6482b92828663258c2318968861b00ec186836301190c36186820b0076281c231833114010c3601d820b061a0d740c78ab706c71c1c5cf435d807628fc2318a2706630b74046430d8076063c55b87a3173e1c2438380ca845b00ec1ae420b943a00ec116820b061a0cc41aec39f01190cc6105822d13fe285c1de8a1e861b27fc50b8a230f36063a116c20b010208b40c3830d083a1fe450e803b173e1c2437f8546861b061c116820b142e117c22e8a23143a00ec0c78797143e1c74319837b0c4a1bfc30d86e70e8e426c4f88a19132a12a4010801513b6080c0ef89551436288c0408021002a006c00f90bb25421ac44e2840307521a447d8429f80da02620c3c1870101071e17181c6830f0b8c0c380808417082c50e422d80ce2882112c1c10586115a105c29f132a082c50f836b0102063c0338a21044a2864376872b11da203c18683310cf61af431f869d14461e644ff83eb04590cc650f8995143226c4b3a89c50d3e18fa186c08105ce0bcc4e2906b1361082e4ca8081007616bc22f845d0e3a14e4312851f0662019c4a08a19142a1be4510836901861c6c26d86ff173e1b9c51187330e8e27c41868411066e27fc1ae82e705e627144d8820b252240621aec06714421c7401d845f08ba1bfc373874713e20d7433d886313620b2c1d08e5a86bb019c510871d0076117c22e86ff0dce1d1c4f8830d0e66189450c86bd0d1a186c20043378102126c00a82fb0366115404c83ed07d601b214fc29f0c66287a14fc61f01020be401d80671442089450c829f13fe06cc1bb84551732115c35e834f10c50a7e37680671442063c10e829f01020be401d83670f321cac51188e511ce4e0c5cf88b7104e2714385820f13b62404804868d136219ec35e4225810200ec24d87070cee0bc40c78b9f14461e644ff82fb036607bc04c94b108a9032e19b8a2e810324ac112835d0196248c495803b01021c245cf83630712063a1aec52b06b90cde50f8463149d032e276810906e208941c18539066e032a1c1c371044a0f5428f8383066e13b41b18109031e249c20384630f32287a1c1c59504490cde1b1818f070624ac0408707066d0f561b884ed125608941ae854287a32504231894686e30d8c11285350a6e0dc41b2836712990dc6040837107a21c1c49343d186c624ac0c783d10f32189c52743d1925600ec0408b9f0c4e294a1dbc7070e16278a1b8c6f906c624ac112808106e202cc0588933129a0abc395893711ce209c80443718b9624ac1128081004200541db89e9129a1c2c057896f055e0fcc577833306e208021dbc363031e1e641db818f06c61e641e843b7925600ec040893b076e25421e8c225010202bc498891112361d042c08aa287870c4c38586e687830ecc4d643bf8e821dea1dec7a3031d0896112818e867b108412442f188be116c33b8604844b089419e891f05e224921d8c95314150cf604086ff06790e6e1fa9096867b0cf44924363844a247a19ec225123e02043cd892b066f0cdc49842f18f4624b2112c36301020894491870905e20054010801b003e0d6c2be94e507360cf45db439b86c6020411289230e120bc40c7845106760dec5cf892d0f2e24c21b1cbab01010d6e22d845d0a150bde4c8845485e30b0c040810903820d8c3848b9f12620e6c49582f705e202041b1818f002a0d6c0108797125a14cc83d945117610e6e1cd8924875f24f4521439f8dfe2e7a1cdc225124602041c3c45b08ba0de62be88ac86c7)))) (q (q (ReplayFast.packedGroup 6 0x129c24d8021032a00ec31a862727060bcc16e86bd035e076c0fa877d035a16220fac71f0e820c3404082f3035e2d420edc0150e3e1d04186808105e607e41ef8c94835f020400a83f500be32520cac1ab0e8202b40ca86ff162a1ddc1fa852f0a6a59f20cac1ab03ea01840408aeb0126017c0ca819b03b651dc1f59134832b02b404081ab15d6063c38f8741061a0ec44b68529035e06520fac18f03561c7c3a0830d015a020416182ef03820ec416e853703ea1df41fa833a83eb063c04082ef0762128416c801b0b32021c2e08269012106b60f991788357126c0d582c30d7607041b18d6c835702b40d586350c6e07d40fb8537035907de38f8741061a12420d5c1ab03eb198c03b82dc835702b425384a1035614ec2928537035a1ad421485a4835b02040c783b1083a1fe20d5c4a908be008422e81ab0be219fc5e541ab83561c7c3a0830d0cc612a424d845f0942063403b91a1035a06542ce41ad8cf602041fa805f153a051c0d383bf05f106ae38f8741061a295c33180ad09121d4c04084a90936117c250807710c646840c781ab1f7a3e9473584f5024a10dc4b190bb140106ae729818b89ea48e42d88572815b06ac05685bf013a1bfc38e81ad22d2082c85480ad013a082c04084a709422acc2d4851903360fec312818a835b536c10541ab813a03ec37f820b29b62e7a0c5c1ab05e21d9207dc08d094e02b404081a7093606cc2c681ad013a116c22e806701f61c14285806707f103ee4b8809d13d607ec37d40ad813a020403380ad0072023411782fb14bd02b607d809d010212a401081f5015a0dec2ed40ad81f607d404e86ff0952126c056818b0e8208b434283450b061dda0c5c09d031e02b40fb86330c36062a0fbc34b0139062e056802101f607d400a82010416027437f818b0e3a020422f845d0c7a00ec373874704521d940fb83a30a3e109c51489970592077416582e7064508a61ac80fa815b03ec0fa809d0416189430b80ad04521bfc5cf8d79162908a60c783fb0a3e08a2056c71d07e602b46bc88628453203451c41f5831e027404083f5284608a40fa867f0c4a1df458a858107f508a61fa818f0a562c4c2c18741212e0fea0fac08107ea508c04e86ff031e082c3b281f5173e07dc157831483eb162c0e0418b813a082c299818b04520b1c33f867b03e90b1e0408039011a0bbc117422983160274254849b04521bfc380868884530b1c0c5809d0952126c29c85270452089425384a1173e168a163c18b013a14cc0c780fb011a1bfc29c8d79173e07dc31283fa8317027429980fb06260cdc0c58345058d062e04e853300ce1c74105845f08ba08943c486e7060e1bfc0c54345813a1c74105808d045a0c3418381f4866f1c74040845f08ba017c04c82c305de070404686ff0dcd0c4e04e853300ce03ec10580810dbe1b341638b9f011a062c117878905de0c1a163c09d0a7214cc0c780fb010200e485a81f70c4a0c1c056942307f507de01c818f0416020420381ab0f3607d43b283ed287503ee0c780fb007607041128d7f0876282a07dc337013a0c4c37f81f70e3a0204253845f08ba007c3738b9f0e8e03ec1a2876d015a0b1c1ad835107ed02b65d6830704f202b21adc18f013a0b1c1a5c3fb0a560c52163c09d0dfe082c24d801507d601b41ad82c6868b027418986ff173e0cdc0fb80810952117c250834506f6115442782fb05ea508c22986af060e0d2caa943458626027437f8b9f031e07dc1a28313066e027437f81f704160204ac58bef06a30bcc5754337813a0c4c37f81f70e3a082c22f845d0d161b9c431833706a21d1c33d83ad2b150d460c7809d06261bfc0fb8b9f066e0d161fd85390a560cee0ca896c866f1c7437f845f08ba1b9c3a3886315961152189c09d0e3a02041898039011a10741bd822f044a0bec5a18452866312a424d84a1042645d4572431383ee0274105808108be11740338039011a10741bd822f08a60bbc18383ff03161c0c83941f7813a0204254802106ea07dc01c808d12ae08ba0fbc09d06261c7422f845d06620e4c38e831308be117438286e70e8e07da198c3130e3a0204254849b10c653d447f8b4f248a0262178c79b080d08a634486250d0d02c61cc8142815b018404b8080813b02b4040801b0942063c0588b75066a06cc04e82f5168a0ddc113841b010e025a04ec0ad031e02c45ba8335010206cc112809d031e0cd40408b75036600e425484a1279208a422a82e325ae40a40be42298e0e117c22d8021002a0fac1f388630fc9089619d8345044902c604e80ad00721c1c0c7820b0952126c22d84a10cee0bc431480b121421df4114833122ea52c417b833704260c6c0759064866f56fc040433187360fcc9a640b18b7602c217bc97312de1e644af40b1813a02b401c87070c520bc40c7808109520054250822b05f622a405892d706862c3c950826d22bd08a63be947707ce4d3210ac299019700ac94f40b1815a063c115833100710276056809d04520bda04ec215015a020425484a1013a06cc19b864301622d14357409d842a032c0568081013a0d640d68081002a063c19a82fb0132025c8cf8454813b032c10a870908b61174285809d042a02b4198c18f06620cd61d78a6086630204253845f08ba128401d82fb20f211540cd85a885ef08ac0c742298196) (q (ReplayFast.packedGroup 6 0x1f6844807c833300d4a6b407d80fa08b400a8cc90966133c0008198845b01f471f8061031e38fc245822b1c4a390c6b792b48457005425c92be80fb08ac03e8e3b045a391a115c07d0cc6018471f407d80fa08ac01a92711c8908ae03e84bf1c8a38fc82c822a80fb38ec723807d1c8a586471f822d845a390ca028035045a390ca6b8e3d04ae50a443c90c5258a172c8e5422d802a12cc6648001045a50a42449011288a13349849216845b191c43c8877218a176487f8e2522b238f203ec4bf00fa08ac9938e3e8457005471c848b09b2463427a8e4280fb33240008079802a00cc831886f03922bc403e8079150e008c3a784e90bfd08a61399610844f141c19942258cae2a22111d21907222f52058c0b12431084632886bb099e4d94354860f035908361088f90841712e4ad241fb83f60552102d2eb114d080e0488d3483ff09f46f58d430d7608d4158841483f71fdc447850e838f4acc25c8283248a08d46a185f50caa071a0fcd59325c21be493b41f784be35ca0fad16f189d07ce75981f182ca450a0f7c5b11ccd076e27a84d8838f2a8c0ff41b389ea4b820d7c33306422b120d6c0150ca2133c25a8ccb24e906ae000963c834f15e42a49640833f05240b892311c49066e266931a83330aec32e84ad032f12cc01a848d243240443a592d6832b505c26a418f802a51c20c6c1651ae5062e2fa8af08313172c23b41878086391a0bfc09114e1052e2658512825b04b41c78da88213195c12540fb861e0c443d440f582ca501a06fc54f11c50316139904e817f022418b40b9848e0e6490c4003817e000c05c40c38082131c9168003258d02ce99f80c8815f206c15040ad804e2fe402c409d8096159c9ec408dab66092a040cbf9013e074a03dc25d15d9019e32380070cd900ee25f93c127f5006e391853c802b042400d8015011900e625f95a310d21212010c3bb0311007e43b816a802b019c00f801b002a298c297801b01f5005600d801f09da1c9404e803b0c6a14c44d2894f0072189c52884e311ca23b445b88af101e187452c820d0b8622c4262823d0036269452886ed0e4a02742448021002a27ac10181df11ae56642ee802f2ada4b847de4039803e1414392801b094e00e424d858d29de27ac01d845f08ba063c33a907302fd00ee39280af0073007c29585290139007e215801b0102007c20e803900f6061c05681b30076089c22a8067137a0dbc5e3839d14c6422c4f540af80360312056c07b003600e4062407b803e006c04084a90042071c0338a31083a020411787f9034e07c44a74039803e006c04084a701ea0bec03380390c4a18c4176403980ce006c254849b013a298c31a86270d121af435180388077037c22a4039934a28c44e989bd06161bbcb30401f8072006e056801b0076007c03d818e803f007c1f68081034e061c22a401f816602bc01d801b015a0204253849b002a063c19a83fb0e3a1bfc00f822522d214bc0368589066225b2059c0ad0c6202bc01d801b0102126c00a818f0456007c17d829e815f00ec00d80ad094e12842d4818f0102066c03dc3fb0c6208aa01dc0b300760fc4577818f016602b429a803b07e21c2c00d808109360dbc5ba82af05e619ec199914f2b7d00ee056801b016601ec06185370a52426c29a818f05ee00ec0578799050902be0578950818702cc05685370a52426c49f8a010a6a0cb428e8a030186426c4458a0c80f7006c0c780ad0b0202040d4853501661c2c14984a7094214742d6819700762dd41f9877d0c6a187435d809700f6062c72d818d029638ec21c8a0d0dde424a0c6c9a7032a268a0c5cff7031606344d381958f32264a0c6c2cb058a270a0c5ca0d0596268a059c0ad0036020425384a1016614740c585ad0952008419e418b8b020fd454e40b3815a14dc294819e807728cc51787991401007e1f59422803702b424480810936008400a801b09421c7c3a0830d035600ec0cc85af0b32007c0d981ef044a01b40f983630132081417a82e3031a021c6578ec31d263a84757814d2a79007e0cc8599007606ac38f8741061a007c059839d03ea1df480a85810f0102ce0cc81ab016600ec24d8015035a06bc3b9818b00da25b40f985bf0425062e0d681990b32129c00f83e101fa062c0ca41af8e3e1d04186845f08ba41cca87938e835b06ac3a080b30e3e0c343bc8e6f0e0e2c540d64195810206a42c08140831706640c780ad0b5e02cc01d81ab0e3e1d0418684890ea6126c00a806d0b021df49c7872f035e1c1ca20818b032a3a042eb8a4c831706b40c58e86835b293452e89e70bae235a0ccc0b3007606ac38f8741061a020424d801503b6066416180612b7e025c03681a108b212420ccc1db002a00ec38f8741061a008405681ad0c5e081404081ab093606640308e5b2b7e025c11d806d025629dc54981f4833302042548021033107d61d389ef0782275a0edc0ad035a18dc04080b3007606ac0d782f505f106be040849b002a0184adf8097026e01b20d6c03b03561d04040801503b606b437f8b9f0eee070463682c32b7d06b601d871f0e820c340d5934d035a02cc254845f004206ba0edc03b0e3e1d0418681ab269a06b405984a908be008458a81af844618ea0d6c45f08b6574a059c03b016506567de92b51e9900ee0d5871f0e820c3405680810952) (ReplayFast.packedGroup 6 0x3982052c4cb0629027626584bf00aa43343dc85af2c6d00fe04e816527220294246818d1c7200a4664809d02ca1ae425f803f00024ffc0cf84af0a064f5423985f700263d1478883351c7a3c14267832101220c2a0cfc18d1c720274052816524de391412f803f1c86067c048812306d255d4133814102fd0da67218e391c7a051c1b3c3210ec20d8e545955b14e9067e721818d013a02940b2926f1c8a097c0cf8e3d2aea099c71282fd013e0524621419f8246097c01480550f7240843e0884b06421d841e68381033e23ca1adc39104910d462d8957e83f70e4412341878082013425f942901624ddc43c8877053a23d43e288670a964c5c24180c703f5059604e8187014a00fc6fd8e111c8e012c0b28e450c8e476471c8029044e472412f8e430f72321c88184af0a0633ec2d791b882cb027493780a4813b38ec0c6809d014a05941a88e450bf600dc25f848d06b6126423a435184e2086a0d3c149051e47da0b2c1a7031a059405284bf00020d4425793d50a06332471c80270b9617dc2f38f45299e315c3e085af06c343849614351834e063425f8e391ade00a462b41a7814a069c9ea85f31c89069e0c68165013a029425f802700aa1efc81f81a706a23e6a0d3c4b10ca217cc35a92d51c861a0427681230ea6069a1adc35b0fd6390c6b7947e86b733240008e390052315c6b784af27aa17dc2f383599e8a0cd21a8c7bb10f2451c26b4015802a2cca1a5c01516c50d1600a8a86867b005481b433b802a4afa19bc01523190cd600a913e8663005495d432d802a43ea191c0150e890c5e00a9214842f005410b4315802a4c22189c01525b50c3e00a902e861b00542564023802a008a113c647009600a412f91c922061ee43dd961719f50276052818d013a089a182c027055f191c02584bf18ae0abca2e409d9c76391c3238165009612fc04e8e390fd6390c013947f274e0abe8818a7f0f7102760b28029299e315c3e087b921c24b1404e85cb27aa390a113c18d014a12fc7228e3b02ca089c71c917f09125602113c4bf299e1eec43c92d509ae140c6b741f182ba466c54740a5814a06340f8860b1c7d029672280a51c7d07ce3ba820c814b06340f880a503e6122c35b86511aaa23ac72141f183e20632106ccff1a6e0c120f8ce3b1c7e059465c40a59c7e02940c681f1272207ce2458187195d07c6015848b03e238ea0c6c03f1bf5029671f818d007e02941138e38814b3ae475780a5091612fc0ed8eb6831b12fc01f8001031a3acc6bd8f811ef23e347c28b0d29360c8410681f309120abc0d686b5012a0c2eabf830b15890abe00a8eb31ef2533c3dc87c51f1e2f4c8c68f0683e707cc7c0420d831a00fc7598f8529362c3425f820d2afd063625f803f091637ec01382af03190c2e2d782f8855f009c245914303e2096c72d418d831a3dd20d6c0150d6a194425a9037035a2fac367860f27de1722113ce3d04b632e2052c26b091612fc01886bb17864be203ed2950b6221dcad140678cae496a01fc03f014a47f4033803f014a01f425b904d097e12dc7088e3f1c7200bc245830d1c8e40f47228283061d029603380a52c7e01f47088041014a019ca028e3b05f6391a052c01500ce01f47088e3b1c7e0bc472380a528e239120d9c227158106ae42b923881c7122c88940b1994650a2033c03f00fa384472180b100ce06ac72340b19c22390c26182af1c7d0296245804105de4ddca5d8e3880cf02c471f8035209e09340338e3b014a1f6c18b8e4480cf33145e987c510ee50a424490110b9617cc0338e448163130c24582f11c7602941898e450fb600940d9403f80fa0c2c70880b1096e00fc13f94d3027a31b471c90df004a38fc18a80e305de391218ac48b0986391c81e830f1c8900fe058830b00fa384471e803f061a58fc71f430d81c60c5472240e3891612dc14186b724be0c342e59560807f02c425b830b00fa3844020804d0586391c1918035280a09a4981937b01fe389404f93531c8a50a49bb887910ee0a6c14e90c50a121fa4401884711ea1f148ec803f1c72038c12e8321078a34f4220921086470c2c72380b1096e01f470884c31c7e122c134802f061e391481e95931c72172c56e430f8cae1aec5e1868481630c2c03e8e110082130c72180b104fe456471280a51c8e4e4432e82cb1c7102968ac8e2504fe01042618cc900020c3c71f84b3006a476471c80a505950c3e245947b1c9102c61858e43199200041878e45062638fc2598035062e391c1348bd501624c0a0d5ccc903550c5e1898e3f1c7a1d8432391d91c72097433790e110fe2a3c72443139c7a1d841898e47062b0bbc9c88e388627122c323903d285238e443c8033046a431439e430f861649bc25c830b00fa38442618e3f0916071c35d8e391ada00c45e1430d89162bd2185c07d012d0c1e24584bf02d6564c43c81d700190bee14c937685f30ccca7a94ad0a0a151a17bc16b05eb493c43b42f197a61f3c0b542ef891640aa176c48b25690b76a29829111b22402165c02d24150b2600a84b325750b1e3b090ff092a049411e42c5897e0abe2459542853f095c3b08b188527399c3af85b1233a507211ec4bf047a1352142c16b09b2564c13ed3f310ed08f643c8877229643142bc93f30ce508ee25f848b0062564a117c425215a0b02116d6470491))) (q (ReplayFast.packedGroup 6 0xeec6ff83bf1bf212fc0b8957505fa38041268388877f00fc25f8c0d0a9e041c8a587a51c190eee2d984bf05864ee426b80991c0221e43f4865d057643cc89c80190292092c1c0838f1bf2041c48443b39d4e0e1c75043af875e0ec60218e0a875f37fc04c84bf2772380425f8e0b27b637e41c79128875b021405c8e068747021405c8e0887370dbc195439384ba0e263b085b3296a21e48a590c523e10e1e2eb8386854f45647914285903a3cb2111c4cb062a0d3210bc4cb066a0c5481d41eb891600c425f828482fb002c0f640b9807e00040f5839b0b660e2403780b9042e0a9c259803504460e4c1d1868d2c4651d443c90c5076e0ef466e817c874701bc1c9803f097e00041d193b9059200d42598d0302fa39921d1c4b3066239c21c9cb8d0262025c82d4223808256dc2d98001044638d4b11947510f221dc86287c5204a0a3c1de8e2904d2330c71580350966123490c94450cc21582111c03509660104adb84bf044638ac9dc8e2902864c0a111ccc3006a12cc037800104e6413c1118096854f00fc02095b70b6638b4153947510f2456486283bd1cd10a9e01f82a71cba0104adb8e2d1cf61ae413491591cd209743b0877d18b50a9e02095b71c5a12fc1d64217800200fc73c8cfd096600d41c982c91d1a588c731817d84d247f42af848d243219841cc824704920a9415382e705be007400c817d01fa1cc40b682168727010425f90f51c6502e602085b3097e393c72a95b71c4e0ec47258b8d1c9a1d8405c8e570c8e51d443c914b218a0e4a05cc4bf008256dc71383b11c9600d42598cd10cba09a415580b887273c9c371866a871300fc1cd85b303d612fc1c483a3075e4f6ca3a8879218a0ecc1c983bb1c2a383c5c68e17077b0974a6243bba18a010c7149159076f01eca628e5a872700fc2d9839328e90ece25f93db1c26389c0218e4b07634ee48ac8e4c875f00041d783b3076232f4b1e41978cba12cc2678196876b1d8489843b39cca422471043af807e12fc16193b9075e025c0628e16875f12fc01f85b309ae21e41d783b189660004267865d032f0aeca55819706690ebe8a584bf277216cc73891591c6a034c9f543a3874638621d6d3b90753456473443a3807e16cc25f94370746422472e43a3a29612fc9dc8e6922b238b4083854f0f4a39f21c4c1eb1cf2387c0008035096633f41c443a199fa58f21cdc1eb007e00041cd8e53074233d473b8e8707460e9eb1e8e88874700d425986470746122423a85cb074e032474543a790f221dc86287c50cda4ecc12e8e31171a39b21d1c0410c8e33bc679804d097e50a443c8877218a20dc3e288672766510c2428e3109be18245c68e6d04ba4b14a3485d50eae15421d0c06f012e398473b8e870966416c82782731cda0e7c744833102850e7e5e9829926650e6e0f5800119ea387473b84b3006a0e221c9c879218a094c99292c48713486426683148707387c1b9c0431d1907ae01f881d1ca605ac43c885d2a923a1a042c08506e607ac01f838307110dc61b88e0087131aec2d98001196e37f470195db091a17cc96a95f11c02051c08c850706420ccc97b8bb2870700fc40e837283d70e0c0f5438789164ebc018957c870712e4141925f0d6e4dd4383800106f719442f2837483d700fc25f86bb264e422440e8e7b1c9e07ac1bcca8f1cf907ae70c8cdf19c612e414182c310f221dc4868803108e1f147169025293e0a3c08c802d0cae45646b6927b03ce1a1c73485cb037e0e043a9832103d6342c1e44373810a0dcc703437589960c8c1a6437386e64c9c73b43738d7605ac245887910ba394c01884690b960daa1b8d34110f2452c08f86bf1c190db608f86be86d712e432b9034831b183c99640f3886a5852042c085031a03cc01f4369857609121a6c4cb0d5240cc18640f381e6381c2d986b50ca212fc70192d51aa213b43a981191a5e15ea079d3271cee4c9c25c84bf01e63864020833b21ea38b2079c119097212fc19e854901e616cc25c828b18aa1d4c697857686172a3c73342dd849e0c843af83ce831b021425f803f031a381ca5a80991c0e37fc43c914b0b66380c705848d096217cc96a962308ea13b46fb800f27d623820c6c03f264e39dc2d9818d28ea39ea0c6d3271cee397401f818d1cf6588c70c418d831a00fa0eed1591c59063643c914b0b6612e400082770cae33942668315061a15242af855b1c5a42940838a8c82cb2b4c749401fa52a007a042c165007e06346fe8e071bfe00c424593af10f2217423384690d6a026434681dd196e37dc26791a71c1a10ec56b808516a60d3455e85cd1541063601f82dd031a2074730418d903a05ac01886b5097219442458879108e217423485cb24b2455c126828b0ea6063473642dd903a394a169c5b71f8d07769d7887710ce1f14245804110f640942c882dd28410596017803f103a05920cfc04f2669063621a811722c905960b5887f110243c43ff8e0702ca06347448e6105e238747459159087656142db8e31051e04045708191003243920c6c16502d6381c43f90f110f2211c7298e6d1cc210d4a6a811706420a3c1e2838104ee079a0b2c16b1c0e22043ff887f21e2122c25f959302ca394c0ee8e891cc20bc470e8e8b22b210ec2db8e3105a6013c080809f051e0644183814924c105967298e6d049e) (q (ReplayFast.packedGroup 6 0x6b61888ee0829f0ea471640b9807e06b40a7801501720eba0d6c0150172381a0a7c0150172381c0a7803f1c1216cc26684bf22fe49a424484ed268221e48a593eb1bf2157c9a5414f802a02e470180150172381c40e803e817300fc05c814f093e12cc0d690890cc612fc030831d2772397218ec4bf0cc6018473d93db1cd2518c71641ad829e12cc05c81ad00863a220d6c66300c239da0a7c0b9029e00fa0c5c76117220ed20a7d53714f6198c0a78e77097e39ec72e93db277238b49db8e68829f0184b0c904c817302e4a9b818b1cf102e60c58372810b133c19a4015807e021405c8195035a053c00a803f010a02e40ca814f0002154c26585bb22320c7401f95fb079216ec25f8101093e4fe474a84cb0aa6198c3e2886727664c5c8128ea702920a3c2d2850d090e181c35686b9012a1ebc888828d15610c762578503091a4f5423985f700220b8e965918284c712bc1314015899e00042a985bb2232380c2578503091a4f5400a84730bce2fdc0088b1c835b063c7044165899e06b20a7c14f02ca16dc1778eca82cb568c43c885d2a9237f20a7c14f0b6e063c77a414f80020594346814f04f906b632886b50d5206b213ece091bee32dc0d6416589163b1c68886510d6a3b2c2db95a310ee06b40b241958172021401f827d05c6382c6fe831d0c8e06542468d8521c2383443f80c8832b15940ca8ecf0aa60f24a3a88770f8a4ecc98b90251d4e052414783d11db209741e08ee4863b0b8c7058dfd1c060c742db8e0c863b4f542e5963b04a637fc0218df685c7122c171903d1bf90b8e1778ec884fb02e4704808501720e4c1a7831d007e000413e83bd070e54b417183c98b6e3b92171d52d1a2e1aec25a85bb034a3b946aa8ed915f210e4648826b1ada0b8c34385e5048a1da400e8b1d21490ef625a829917a61f343e590f10ffa5354a968ed90eea04d47538ee50b761b040a685b7087603fc0c8434f869e3bca1c9c31d0172021401f8e0907260ef411d85cb05e20f0e25a92cf1bfd0ef60a785b71ded0e4e0378ec905e216ec75e8ecb0d7616dc0488af8826b156409a4387aa5a3b3a1a7d52d1dc50c7604280b906390ba632b8275299904d609a82e8863b0c741a78e9b2a5a3a521a7c4cd00020a74704431d800237dc266829d06230f0c779429d8b76154c14dd119096a0694186427daa5a3b020d2c4b50712069205cc08502f202e2131c553066907860b5959304fa4b820bcc4b70203197418b40b9817202140bc92ff007e04041ea81e127661f1443b95e883c315941ea8263032a0e4c71682690b7604cc91791590a0a39a4199825d0642045c5c341958c8e0104026825305322f4c1cf87c9218e52743e387cd03c2173c2ea81d50e2e431447a90f1001a51a439d958506221382080c3d502024bfc1c980431c3104061ea8263097e094c08080352a4a140ca1384890b960652080c03f07aa098c000829d020238643238ce5069e0a6c12984b7272e55747348753064210d4426429d84a60a74716429b89fa0a6a14ed1591cd20f0473e429b8a0a462a131d2ff1c9d05e605c80850aca12fc01f848b02f2013402083870c8e0bc4a14903d26ee21e443f8877053a0a6c862884711ea23543e288670d2e4ecca4f942109be143c448888d112a204c43686c50e6e1cfc41c866f04c610cc18e811707910e1e17785bb005e122c25f816b25c221dc27687c5245e4ecc7a741798916198c0bc903d0786384a0bcc6632b82388205cc085017205e41de4189a5fe3d8a0bcc179007e395401885bb2ab2122ca9e95a3029a21e4719885d0a4502e6042817903120e1c1eb8001050612dc97f86bb19ca195c1b586870bca1da453480b887af00fc1ea92ff00de0e4c04b829917a61b643e68e6921e253521ead2ff1cf5082e105823a870f122c0c484bf0002136427680b8829f122c02080312a7a568c01c814f10f221dc42e87c510ce119c23490252842174410788ab11b218320c4d2ff1c9e12dc25f800109160f5435d802f07120e1c0c4959287ab395c1788e4a8787010c03043ada5f60f3a0bcc179075a0ef697f8e78875b05e4ae08e1e86e70dcc03040f381e6399c21c8e5a869f12dc2a984cd061905e61d6817900020cdc05c85031c3105e6018848b097e000497480b98b7602e425b8389066e09dc32b955d245e1da48e2801d039e4b2c3738355069e05e4acd43ad866e384a1d1d3590b0d0e4e97f8e5c87131dbcb1943878b76154c25b9119061a06960d2929c84271dd414595a1027a00946a640b9896e1dd409e86c0810b00fc1c483ad010a02e41d183871bfa0104adb84bf0002084c1de865d061e12ec155839307a90ef602095b71bf1084e04280b907120e8c1d683871bfa010425f8213007e0ece2af85b3097e37fc9dc84d71c0221dc1c787c5077d084e01f95b70b663a8c12984d7042621e48a590c51d5a483424a87a4870f0e2401f83a3075a021405c83c3070e0ecc01f80412b6e16cc0008e0b28ea21e443b90c50f8a0ef4812828f07ab37e465b8e0104ce57ca1d9ce0b2c4637fa1c3c387008256dc2d983b31dc6588ca3a8ecf10f221dc2af90c50f8a0ef498b90251db2052414783d184ce0e3ca4843c3810a02e46fe43c1987603221dfd317204a052414783bb8b2e03f21c4c085017237dc01f83ad0746021405c83af007e) (ReplayFast.packedGroup 6 0x477c6e082a50dba1b3411a913d01530cbc1a080a90092008a11fcaa72ab62ae20edc10d013e153c16184811c9e39e4672802d016239ec0b08e19008209a4155865d2411019e0cd82830972014401c808f0fb6362400980668337066c00f80510072076ca9b8e5c83b7076c11f9537097e3d8c26a8879218a0c7477e804105250c76044916f290e3d94ae18f5885270bec9bb828f075d08fe11f8e2c83b712fc9fa81b38fd20c720cdc01f00a200e40cd81db02f639741498f491eaa0e1477c8089017e416c72d80ff03650e166ab8cd5030e58f47ab429389660a4c1c28f0d1f52022405f80b12c223eaa1c2c293021a33540d98e5b017e34c478f963d01623c820d9c48d288a141c1ce8321066606cc5d7808900be3c7c12e8c4485270a4c72d82cb826e57d2149c10d0a9e0a4a114c1372321082e32b82772415066e0288039003e082c0cd8e2d1c1e022405f8e2707ca38aa0cdc20b00a200e400f81db059612cc08683850726022405f904f045200d4259854f091a511428384ff033602c414f8fb0833701dc6d1918b03350e4e01a84b31a5a34ac78a9219091a02c436686db288a085c78b438589660e1404480bf2c220e4c1f2c32103650f1e19985070e1e4df20d9c48d036651121c9ce6f016239c21c2c4b3091a511480885070bce387c0588e21197a32ec10b42cb897e135470c88790fd248c48f38149070239e447980b11cf5082e0288039041612fc26a887710ce1f1402082fb02f60552105c3850596082c02082fb1d1a01dc1d0420b821a153c02082fb097e082a165c04105f612fc32b82770596086c72b4385803e0f04086854f00820bec25f8e79041713549bb887910ee0a4414a914b0fd2067c433923123ce192c32485912842183445c88bf107a224c1c294532775076e99383c0803f014401c864f0416007c0ed85e9037638720edc20b003e0104047904d093e09ec0ed401f8c9e007c176c6630725082e00f864f05de394a0f0c4bf005e07820edd56526ed055698b90250b225084209820f018e05549b387f6803f007c32781db2a423a1a0edc64f1d0e007c32784b925660a2482c81370112387473082f11d12194405283c6803f007c3278e5304163a1a00fc01f1c5239840f782ec803f007c03084b9171e02243278e531cda093c32b827703622ad48e28b591559007e25f801f03b6387200fc2f10c9e3a24743865109961ad400f43e385de453c72543dba24a38621ebd1b71cf50f5602880148783014401c83bd01124d1c0079270877b0ef41e08e18879304ac8bd43c1897e076e0ed8e12877b09dc32b864f1cba0ef45848e7a877b198c03b84b90d6a496462a85e50be20dd21dac253049e39ba1d9c2ab17aa405435543afa2ce3d921c9c06108c2398470e8e8705e20a14744434f8cba12fc2df834f070f135c2d88e7c869f010425f887f10ee225c3e28867262e40940a4828f036e47dc21587831cfa16c41a743739c2a018472e43719c322a6c709428586e20a147294371953639da188d0c5244e483c58b430f8aba0c3214ec647097e2f4c3e390c5033e570c0a741ff9e3240f478641f59bda453a0c9c4cd0325071e0e380cd896e29ec019827b26f608d4a6981c923ba44f42fc85572a820cbc1a0833f0092008c06680a909ca16ec2a041c7806612dca8b8097282902e62458e18808b133414e4039802a02e401c81f5007e071c02281ff27220104adb83b31bf107fe25f8e09043645fc9348287091213b41b840458082011433195b709760cc46fc40459c06419470496430ca21ad46fc8045061d07d601f81c7097e52d400a80b9007237dc00a80b9272200fc00a80b90072071c0fa84bf1bfe4ee4ab38e0083eb005405c80391bee005405c803903ea07fc70441f590f2452c01f81c70b66005405c803903ea382426786510d6a49a46a8928b09da1d4c57b41f5802a02e401c81f500c23b820fac01524f202e20e3c015017200e47034045893e12642458b37275d00e6022803f038e4e440fa803f008a00e41b9848b0b6612fc18884d686e7011401f8039097e4d0440e8311862245bc78c431190f21fa425f93b906220c768d1819e862345bc7918efd0cba518a022c0452a6e080c142c04129764dda022d5370089080e2458e76808b00e49c8804522de3caa022c66300c2387201cc03f008a00e40e3c4bf286254d201cd53726421a340e8956900823fa4245941d007221e443b885d0f8a4094107802f27ca13e42344045aa6e45bc01f8001008a4c841424045808a4c8479c4045aa6e4c847f48de90316586413d8044831701847f440b9802a00fc05c81c70316080c6fb8e071c16588c8ec8dfe8407381c40e8e02831700fca9b820300820c442d995b7063a588ca3a88792296431440e85b31cba08d4716910722b2172caf2818b1ce50d3e3ad87a6863b0c4440e8e7a8623080c0008e891cee0104026848b05e205ac9bb8e6119ea21e443b828f04f608d442e88f50f8a219c88390610a924ecca1085cb0bf2462c718850d08ca029c27542039c3a207470c41c7817200540e38203007e34847798eed1d36588c8ec8ed48407005405c81c7007e080c776881d1dc1080e00a80b9038e00fc1018df70122382cb118d351bfd080e7778e991dbe0bc41018ed2838f54dc188803f038e207473c43119d0e071e82c81c7012d))))) (q (q (q (ReplayFast.packedGroup 6 0x122c727802d04a601040268051007212fc73481250ec20c842df81891c5a153c04f88711cf619740ed87e9001a0c748f381bf00be45ca0edc48b097e065e43c838680bf001424584bf009a39a433181891c5a153c4388e7b024a1d84727832100a200e402f834f295a0a520c4c0510072122c73481250ec216fc331812b1cfa16c43be8bec817f0014244944509da404438684b3006a014401c84bf03b6065c15081ab017e0224199904f20b6093407f915d011205ec0c492711d1a39547378e33005a0c84027854f013e2b1405e86150c4a1f643e8919315862b1c87890211066227c8f3868f0af210fc16841ab8be6387a0cbd44509da40442e584bf035607bc66a8e4b1c2a38a405f810d013e396c5f281971cc907be80885cb09660b2c1638cf903de062415387ed1c6d07be707829f1c2d06ae80884b3006a457465d8cbd243258bc09581aa83b70014244944509da40440288039097e07bc03b82a104820b2c2f980411caa38cc737802d021a027c19081db017a2aa48184241808204ac12042a18be6398a120d0df09da1c34259803522b209dc7378cfd1caa0494b179219005a0c8427f824125123b3404d828f017a2aa403941ef83de0014244944520221c342e584b300a200e416582a119aa392c66b8e2900f61fb42f382171cc90a860f78005091240442e582a1058f01ec12b8e4c85430a8486382a79ce238d414fc54f053d0a8624482a1053e337466d963c853f049414f42a18a9e3304661963c83df0014244805100724044a22812b0cc61c348ac833303de392c72d8321024a1d8414ac77d177907be09590df049a40442e590c702565114808870d0bce0b246808d032c5e13fc37381ab873254a2032c00501a6014401c812b260d001606980510072457403280051c3901960d581ef00ca0014028803901a604ac957915d1c3e0bbc069915d011e04ac153825d024a5292142c77d151507be0d580d300a200e48ae8065000a07bc1e08e1e83df07bc1778f1883df2a6c70c41ab81a6014401c915d00ca001425f95431e1d0196002805100720194069812b22ba00d49588e1e80cb034c09590df049a457401a84b3097e135443c83111c4500160288039000a034c020812b011e09a49b98065093e004c54240c787320efa002c1ab01a604ac00280c721be392c730824d03de3994a14887922b243141db41ef81a612fc34681ef09a621e443b87c510ce409498b85910826083c1509159102e396c45d8761024a24048f740c78356392c1778e5c800b06ac069812b00820bec00280c721be3a241269159058e39c2063c005008206ac17d80c71fd62a6c7e240c7897e135443c885d00820bec0699159018e48e47dc40c780820bec54d8253058e3f7a002c1ab01a604ac14290df049a00147299159058e3932002c0d302560a1486f824d006a12cc25f81ab09aa21dc3e29317029235a44339421018e164443f90f110f2200c284888100824ddc14a829105f601341b28cf5069600121b2c0d30256437c1268035096612fc26a88770f8a4c5c0a48d6910ce1644a1080c710fe43c443c88030a1222040209377052a0a4417d804d22b20b1c0028cdd0697026c9449218850b06ac14284bf0356135443c885d01a645641a592391f5a095c163434b8356094c54d80d322b239a4163c4bf09aa21e4862804105f60b1a197c399164906ae0d580d302560cbc01a834b00824adc1c2432f865e06ac0208365070b0bec7464365808201bc17d83bd1d110d2e9588e628357034c164834b0932127425c8e87035639e21a5c33101a50cbe73083c11cc50c7e0c78044838705ec1ea40d38386007c25b803f02724744069418981125842069c18901a5040632c8c0481a7007c01f813901a6040425b83e31cb9078609c84b72726132c1a59184838705ec0e14101803e07840bd810083c300fc069801f03c20c7c72d80d31cc6567400f431f89ce4d5473741e183c200fa110cba71e3d078600f8139096e47441ce80d31cc6007c09c84b70cae09dc9588013238a46120e1c01f020301440e3801481a7007c08080d3038d062697f801e821729a4aae410187aa034e00f92ff01a5001638c802d0f521ec40e1860d118220e418f8221000a0b542e583652ac611e2069c0d3003e04e425b914f020245041b84101897e135443b88670f8a010417d93172842052428683d700820bec0f040d3803e042c06984610312007c08080d28217007c09c84b701a6453c03b8101059639bc085809f20ba395470f8cfd005a0c849c984ed0a0202f45578e8c82034174161962881a70b0c069810100c239e2080c0d3003e39e425b8e1f05e2040474640d3803e551400f8139065e386400f816b21a2034a197c01f04ee04e495880130cae2cc2109c65729d20892069d2b10026009413b86571a9a084c8e2401f80a200e400f920300ce38c4033801f01a612fc7308e5304de1354827887701121f1470e902517a60a3c8b38e8881a70b2c016809f097e39b4085832109aa21e428480d30179066e0449058803f019c00f8e7680cf014401c80672406066a18ec09f0a121fa442380b524620f3c067926a83b70e84746406780a200e4033819b003e076c7b190891dfa09a40bd81871eca48945ea86b9026e40540a541db8336019c00f81db0527023c826849f290e09ec01990890392) (q (ReplayFast.packedGroup 6 0x204a79948d097e135c2d8848900ee3a3c0668e4f2c4a076a066c6b50ca212c42f98d5108e211d43848013031a0dd2040c05b00ee001403780931c0638246fe8cb7096219442f986b51aa20204244847108ea13fc2838013031a1b9c3b581af1c0102060028e030d6a01bc049831880b712fc02d80ff0102033402d808101fe198c0028041097e096402b867d0f721eec24487c510ce21e4039931709ae0a3c082814901ae080c32e93ff01a60624aaf803e831333d42d787c5262e052425f804100e60a3c43391f70f1a1e2c0a7d35101b3494c29f40d78b5e16cc2d8803f1cfa001425f8d070cba4ffc8fb878d0f16494c29f935101a7073415f95c4810300140378093002a381c6fe8dff04a6020400285bf1c1a1d6c2d88afd07ea2ac2040cdff1bfa094c7038663051a38043b0923480b7016c01c803f097e045404080cd9cc2029e0538e4a8103045412c805700da1eec014887918ae52d4aaf405b800a12fc02d80811cc2392c39680a780520d447334081800a01bc0498041009a12fc12c806d239200a43e087b90f7a315c87887c5232616bc98b8149037206d421580cf05aa029c06680811c6103368e487c121e2096421582d50f7a464c3dc802919022fe40e9809f1c6d029e25f800500de024c03691c90052315c2d787b90f8a4c5c0a4855f22e222cc1c788ca80db394c091802700cf0d4472c405b800a01bc0498e0700b652246fc810d0b7e52f4540405b9bfa035c700404f804e001e12c8d72800b001400380cd00a2016c027405fac964c0a02dc00500a204e400a404f802a001c8df8004800f016c02f800709163972003c05f029e016c24580051cf6337c0278033038e0f6c09c85c125662c1c73c824d000d013e02d814f00be122c73d942f19ca00140289075032a04e42e0804f1cf249cc73e80672a8a02e2033c29917a61f348788b0100cb0ba4734404f80be016c002814f00a206542e0813920ea122c73d8cdf096e12fc3238253000e0dc4044915d1c5a013c9b58505057a0ccca158e68800f001425b804d000e2f4ca3487c70ea6378447a405f80b61224a92800480b7019400280d30266014402d92b30312001406980a700b7036402f805b04420014033806501b2017c06981c3007e45740ff8f2080cb01b4069818b007e01940e1418b80be036400280d30266156425b84bf22ba3c642e0858901f313b49f140d9800a034c09984b7229e053c069805101f2065406c800481f3016c0a780d300a203e40c4d15d0329016e00280d3026612dc8a7814f00a2001402d905d0329053e0bc800481f3017c1b88e1e80db0014069813320b6156425b806d010a025a036c00500da034a02fc00501a601bc02f80a7826612dc13b80a701b304cc13b90eb2365029e04b806a80b7001406981330ab2016a036c13323ad019e25b944d01a5017e00284b701a604cc8a7805e80cb5154002405f800a034c0998559097e010426a88770f8a01c40a480f700222c1c07c8051002a12dc2e090d90b11016e82d91d5012d007e0c58f38800b019402f801f00b60014028803902564acc743406580b60014244912d0405017e0028051003e017c01c808f025648da02fc05f00b60bb202fc0510072016c73b801f02564c1c002405b80b600140288039011e48dc095829280b7014401c805f00b60014032806d091602e40cd8e7880cb017c02d800500ca122c73c92b302560b82032c00500ca019a02fc051007201b402d8005097e122c72e80a71c5a036405c808900be521c73440d9813e153c08680410366481c3e3865d206239ea053c05b091603740ee818880db016c0028067025645748a7915903ea127c25e841f00da5924160913d220e0cfc159406d8256453c24f84bd073212740ac81f5039245740328033097e0ad40248023014e550c0fa914f093e12f420f93111a76081c669832728010196020812b26ee0a3c0fa405b800a44b42448064800b0014245805b1cee016c03693271d0d01b602880392406014401c82cb000a1224808944509da172c02d80510072394c6788e6d19ea398403d806d20b603fc0958e31013e2f941d3406d80b6001467884b319ea122480885e7288a1c342e580510072022470e90c7042e3a2202dc051000a00e4245805b011e480c0368e791b12023cb098e7880db023c245806d291609fc09b801300d6127c06c8e2d009e153c8449225049202e473d838103d21fbc8f340d989160e741d440d7824a0d9a05fc32106c501b6047848b1c9e39a4190825d0ec209a411f405b81ae016c05f8051000a00e42458e4f1cba39e405c84b9171e02248ae8e69049e0c8413b865700da2a9a06bc05b017e01440028039091612fc7278e5d0172094c044915d1c5a043402f8e69026e09cc538405f8a9e013c72e887129be39ea02dc0bf00a2001401c805f0082122c25f8e7900b60e7414582290026195ca95814f04920a3c086809f070201cc80f925080b712e42458e5d1c9e010425f8e69049e049419082770cae016c5388aa7025601b619986cd2795016e25c8e4f005a01bc13b865700da004c02d952b04922e1c20f832b06660cfc3879259058101b613b84b900da082c0958e2c80bf010405f8051000a00e42458e4f285e3974672802d00be0e741398137029e0a74086854f013e39ec32e834f2412035c06c405f800a) (ReplayFast.packedGroup 6 0x2840ec406d814e01b4a6787bb10f207c40d9805b03ea0754af4803e8417137496f41d584a212fc0148d73299e1ee43e28bd3017233840ea80451cf107562b28ce304a212fc0148d73299e1ee43e28bd301721eec43c94750f7a1f0446a90f121c2012c32393d9258a51a439b85cf0baa028453e87830d2611fc3d681d505aa1e8473e41f5a99e1eec43c83791ced07c60d9805b1cf506ce053806d00b606cc0f894cf0f7621e412884bf005235cc24487c121c2461c03b84af28ea16bc002850327aa54b4239801b0bee179c00880131e8a45442c381f5007e032474741f58a0654bc09d828d238a4b2c8c541f183e2094425f94cf0f721f145e987bb10f207d401f80c92aa23a2a0fac077299e1eec43c947504a200a46b984890f82235487881f519ea387474384b10be64b5423a800f00263a2c26695af062a0a3c92982d1265a1e6c34c41f584a200a46b98489299e1eec43c8a8f299e05ec03b87bf207e1ee481087c121e209447478e231a0e12c42f992d502461334949847509da4a2c00785490abe56bc2bc8e37051e479c16894d9074a0c920f8c251097e00a46b98489299e1eec43c94750f82235487890e10cc6191c11392c528d2172c0e9ce8b0d7a1e843c982d523861a4a0d9c0a700da016ca6787c121c2094401481d3036654b474641b39a06340425784bf18ae16bc28193d50b9617dc2f381b283a73a2425f94cf0f7621e4ab58e9080db393c053805b1cae074c036952d1ca901b625f806c83a709640e981f1007e4f542e592e483e34f54a9785cb17f24b8a0e9c259060a394a010c64704b2012c25f804117a60a6486387c70f9a527468687bb218a23d487884d700ae51a439d82d129b21e4c379802081771d848aa9100814f030405381a7002a016c05d41c78aaa161a05dc1b501760014a968e088177094c2578005196632dc28193d50b82172c2fb85e7258a3d1446491510b0e454c07f813b0ea6383405d8e00814f029c060c0051c05029e0e981a7002a016c00280a71c0e00140da807702f6382465b92d509da4a4c266928b0a92157c6fc80c110f2071a060c09f021a00b48a585090fd215e405b80bd2462479c1af80c101aa0c84855962c83bb43140cf90ff1bf2522470041d3800a381c02d80051bee00140da8bd30f8a21dc0e3ca8f1c1906d60028e0a832f43148a5876121fe04948aa40a784a600147058e0703e2383202dc0a703a6016c0cb8e5d1c3206d40008165007e12fc7278e790052578462b41b58b8200146708ce502ca071a0d5c1b51cd1065e0e980a71cba12fc72794cf1cee03363dd8196814f074c02d80a72a5a0334731848d095e140c239800f000a034c04c90f31c29034e66a848d095e140c239802527aa179c2fb85cb2a5a170400d8f4522a2161c07f813b0ea6014c7d78d46819b1234257850308e6009400793d50bce17dc2e58005019a034c04c90f30355034e03b848d095e140c9ea85e70bee54b42e0801b1e8a45442c3813b1c3e133c1918778819b12fca2e8c5704b21f042d790e1003619cc3a985871b9a3d12053c1d300b6029c03b80d303ba033401f85b31c2a398c267865125aa4a2c27693d283bb12346d98f1d03ba3f62066c077091a033403b80051b6a07d478f40d380b6074c05384bf0416034ca6787bb10f201dc24684d70b62033474740d380ee123406985b11f92369cb208be90552194435a92d5096215740098507031a0d32105c077091a3a1c67a8e1d03bb194435a92d5096217cc6a884cf03b9029e1058217007e398425f811d014d085e66a8663000a385466b81f4841712fc105802918ae085c279803e842f12fc0148c57000a085ca5581850b5e198c0e342179c3a3204711420b84b2198c00284bf1c26394c6668cd12aa200fca3f85af038d07fe267835883a7016c00281d31c050776191847503ba494a0fac5bf038d074e24681d300ee03340f7c0051c110776009818c83a7005400285bf0cc632dc6598df7038f059c32e8fff11e60064023836905720a341e9935107ba06da0e1ca690a7d06d619082f9188d06be25a85c10eea04ec9398680820b132c02087c510ce01cc98b828f02921ab48fa91b680b7016c0d781051cba4f5424685cb0bee179c15084af0a0611cc012801119aa392c8e4825f0f8243840da803f258e335c71492cb062506d628184af0b82006c0d9cf452585041608281b3031e39e20d9c105000a01bc0498041009a12fc3318e4f0cba533c01487b918ae1f142d78073262e0a3c0a48553099622cc2d28e7d0b6e00fc0d98e2d013e1ea40df8245225652fc14683df0a36357a0d9c12f2912232a082c4af0a0654b49ea848d0b9617dc2f3847300220094082807719fa0b8a082c041097e096462b945d0b5e1f043dc801b21c21f1433980730ea60414a2d41af80b60014b1f8e02834f00146fe419b822a009c169957e832b16c4643418b8a9e312c04f83811ae9031e2b180c682130e040df810881a712fca3f40bb886e459204ec5a50a8a1cbc05d408180821f144338073034e4c5a02dc05b00ee020472e8e63091a0332040c08100b601dc02084bf01a6394c67a8e771d0e533c0148251096217cc32886b50f721a043e28073051e4ffc04e848908e211d438484ff24a6004c0c4c7470d29035e32884b10be63544238875309da048c2bd40d380b6))) (q (ReplayFast.packedGroup 6 0x1ae424682c302a2134407d414f805201543dd8879029e02ce0598e8c829f00a425f8227029e522471a81110355053e73881270355028601f926f1d0e33d401480550f721f14812828f091a0b0c0a8804101423a2435c93ff0cba03ee2df84cb02961ab43c5878d0c22053a050ccf3005201543de919300961ee407d87c121c20284a8f948917f106368f986ac82df00c473b80c9897e032206bc1490abe2cba064d4c31cf902e61bb8452814f49bc743406d80da123400682c302a200c401480a702f602e402180c90d764b54276811500a61efc81f816f0b6615ec06b87531a064a4c6a8416f891a17cc258847500264b5435d82c302a233d47449293099e0ac419e818d15c5032600680a7019205ba0d5c3511d2106262668231047208120b7c4bf1d0e47243dd887902cb53b4745410585d6186430140b9801a00c403680a70586054401480b90d7617cc96a84b11c3a32f427692930d0204549ab85b30ea632c205cc00d006201b405380b9019300a425f929a81733ce48e484bf0f7621e4a768f3c814f00fc93782c302a206ec05340b3951e3a3a053ce1d1c3e47243dd8879097e574426b406d80620034053806d0586120401480b31c3239dc73d811d26ae16cc3dc87bf20421ff49b286110562339435d826b1a660bf41c0814912120644716842b02de08e417f40b382f600a40218f2b023a02cc797406d9cf201b48e440a7801a00fc161848103763862018c031001a02e412d825f007e00a406492c7014e12bca968503091a39bc7198473002242da053c25b04be093473c86bb014d03261268001007e032408284af0a06123423980132351041635c949502ca0412064c0c92a5a0e0a064c0c90d76041402186571aaa3f7a082d4991e4503267f780431e5902e601480550f7621e4018803f020a12d4a9680b9258e38b419d8e7d019239ea05cc1052a5a00a40188001007e003425f80b9219a16dc0c481651e5d0626a9681891e5d02e600080b90086084473d4105805201543dc87c5006200040068005020a12bc9ea8503091a179c239801103564c5c0a485530b765574965959b22a22fdc83c87472ba906ae257802900aa4f542e585e70bee1eec43c8001007e12fc0d594ed1c46341c0ff41ab805201543dd88790f82438401f84bf070653b49628e90820b00c4082803e8313010c7f9410580520154036c7bb10f212fcaf64031801a00c4937806d0062003435d8029020a450a036c031001a49bc00680310d7601b4082c24d04b6029eabd8e6880db0034018848919ca170435d82c3090209ac32b81af035500c6018800d014e01b2070c3210242000a053c48d014d01b6006803100da00a425f81f71cf101b6244806d014f12bc1618481005217049ea85030bee179c00d84731e8a004c8ea858701fe04ec02987b90f8a4094147801b0586120436881890ef101b62448041058612042b284bf0b8239e4672825f23921f043dc87bd21c21f148c99317029239f42a9806d1cf61ae426595c711f60414a8e86450d4a401c8b6866c80db097c6718cdf0096028469e8bf9291239a2018c00d0062363ca968e18806300346c782c30902170470c8e1f197a12bc9ea850304be47242e585f70bce1f047a28360801b00c400680a680b7122c73385b12b1100360368031001a016c24580e111d63e9a070c1a70157396c0908abe80db003402d802b009600c424584bf1f520184786961d283e565c0b592e100da199c43c94eb1f4d01b67d0824d283e0104025848b097e565c0b593770cce21e443b828f106e1f1479a931701c23d22006c05b001a01b40eb400d801a00c402d803f221a02ac73041d780b600c4006848b097e32e455f959709b2093412d80ff0b9613b472d943f1c2a39840888b291c5101b6a0f961d008200ac025848b00d9069e24581f28157122c25f820d0eea396c733825b219d003602d848b238e00c42308221001a5872036c4bf09b202ac183400d88c2122c8e38221283e0104015804b0476553c0eb885d001a02aca32403180da00c40d341b3805e06ca087c48b02d621dc43394210a1a1f1498b8149236d00c6087805b0062122c9bc806d000a12fc97081f5000a382c02d807703d609f2087c00500b601b4245937905e2043c25f803125c207c40fac4f51c0d07c600282f1066e37da087c0611d3501b602d806d021e07c408781f500da12fc02d848b0056001c0fc8cb9049a095455f959701fe172c72b8e531c9a496408893ad1c4d07d6087805b03ea32e20fcc0611e2907d612a824d097e122c0158007157e565c97080ff0b9639347898e5483e312fc245802b000e06ce24584bf02d621dc3e28867204a164414881f8821f12fc02d848b00562d1a036c4bf00b6122c015800700960bc46b98abf2b2e4b84126825104aa034c08781b31ca61be424584bf09de15b42b48ccf00d906ce25f848b00564b8427695970b962afc07f943f1c99034e0308e1e80db19349a2405b800a01b402d8dfe814f00146ff405b80da016c732806d1c9601b406980291cc2001439680a700a5034e0368e4b036601b4069803f27aa54b42e58e6303ab097c97240d3836601b4a978503095e335400280d3091a4f54a968db508e6179c00880132aba4b2caf78bf7051a1d0a0d9c06d1cb9029e3dd8879061502869ec92c528d21cdc2e785d50416) (q (ReplayFast.packedGroup 6 0x397412c80cd819a015a064c01f0cc6000425f848b0056018400388eb1e39007e064801f00020034628810f29023fa2087c1230001007e06482c5003e03ee006800129022fe2064c05b1cee032400040f9895e0cc2073ce5b025a00fa027c001097e013a060c5c119a623ec3c581c281531d74626407d84b219f202dcabf000100ee08a8bf92b9200fa01cc2d700190006054803b0002010401c800d000a419402d942926ee21dc14787c510ce4c5ca1081490a1a477c2dd90dc80b700ec07d80008077001403e8ee300b600e40008041091616ec2a9800d26ee00ec14792fc80b701f40028ed70072016c0008041091616ec2a9800d097e05ac9bb803b01f221e41478499094a474c2c394852216211c83080ff0ea63b741c0824d086a0f2a000c001015302c401c400181520004060866300fa016c0bd800507620182000c07d0072016c0bd8001000a37dc2dd8553035a133414d407d807202c4002906500fa132c073407d801a4e4403e40a9800a37da03ec0051bee02a4002807c81cf00e42a985bb007502a60068039096a00142fa925d00b605ec32880a908aa03cc93c80950d6a2b5a054c287299900e602d817b007101b62af964080cf4e44006405b80b600349c8806c80b700fc02d806d01ce043c06080b100b7001470380a901ce0014033811300b63b3a089c06d0cba0104346800d000a12fc832937709aa0a3c43c8877290a418486287c510ce3804126876121fe125411e811302a9019e05480e7000a37fc00280671dc201b4346800d03a206ca033c00d000a019c0c340a981ce00147038005032a37fc0068a6f0a0e13fc276806d19a60014054828f204a1f1c0cb8cb719662e5c70040a9801a072401b85fb091a11d424f849914de141c27f806d19a601bc46d9485214641cc35986af0e42187c30886e7231e3b340544195801a34840f74187801a12fc17a84d482cb053c92940e7800a37dc036800d19a600fc00280e70cc601f401b85fb091a29bc23a84ff0a0e32dc659849d0dce053e2df878b24ad039e036800d000a039c93c807c81cf3484704407d80c2380a036c1b5007e0034002807d029e01b4073848923564192073c5c1285221dc43387c5001a001425f80e71bee120c9bb93170a1a0a3c0a490dd23bd01b601f806d00fa053c0b281ee82df172c9604165800a059483280051c0e061c6fb4165a3b200320a7c00d020b08d4467407d80da00fc03e814f016200148328104829f01f40a78647000a12fc6fb8e071bfe2f4c0ee87c6829f001425f8eed1daa3a6c5e987c510ee55ac77a4105800a37dc5848dfe80fb01840028e0300fa02c63f5800c80fb01840068005097e07bc03e84891c0e37fc7018a6f006e17ec27f850708ea126424e849f02ce16fc2d48783196e32cc32381c903ba234499b8693051e181c34a81cb20e501f60f78005001a50a443c90c51c0e37fc05895c31bf25724700406d801a17d403684b5259e01f403684b5001a17d4138906310de195c174959081f7001470182f11bfd039e0208df6814f1954187407f8ca6072a03ec33700db00147058e07000a0034033942910f2217469092391c05019e244917f20c900c632b827528e500969539252802b039c98b400d804a00146fe80310916009400a800d058600141778e090d76363c6fb80671c0e01b47058651099601f4706406d800a0b0c1778e0900ce381c245947b1c19019e002823b0b960f0a018c00d004a00c40028b551c0500c60068025002a363c0128005006212347014031806200340128015000a380c0338e01004a0054006844b000a381c6fb8cb70586120413394891bf2153c0368e0b0d7246ec32e84cb05561584a998105060501b60268005297a56b2033c0051c0e0e743b0825d1c0e198c2df8e0d0efa16c462c8afd05e6329a018c00d0586009400a8481000a17040188e03196e0e7425793d50a0654bc2fb85e708e60c841998f450022004c2c392cb17ee462c3a391c504960b6416d8ac480630b0c24085c11c0632dc70084af014e4f52012c03121ce0034012848b195e443430587bb10f2568c2db8e8b0586070418f8e8e806300fc0068025091632bc30588eb00624e8407f8bf902b601fc74395792a3d00c6184802580620034033806d004a58e425f819a804b05ec0008005097e03ec0208553095e05ec24693d50a0616ec66885e708e655742c48011004a045496595ef20462fdc09f814925e503ee257817b0002384c9ea962719a217dc2f381ff1cad01b687384bf0f7621e4a768fba80cf00c40368165001a0b0c240803f01f612fc729814f02de098472694891c4e009c088806682df009c0ca8e5881f712bca9693d50a06123407d8e5519a2172c2fb84730242098400892e32596460c72b40fb895e4f542e08cd101f5029e2f380a682cb00341618481007e00c40dd8e12829f49bc72a40fb8bce3934053c13b1809028693992f880db393c018c16f001a01b40188029097e0284126825f04b603ec01f929b04be029a07dc0a724de12341618151009612fc67e8e6f0b7e522471992bd0a9e1ee43e28833204a19141478247048a15841c8838b039a073c9a8853e814300c405080fb097e554207dc02900aa1eec43c84bf02c90286036816f001a00c4050926f001a00fc01480550f721f1498b8149204a0a3c0a7865d27fe) (ReplayFast.packedGroup 6 0x48c00084f51c360204717854f013e479c9188b41017a02dc207835f014603543ee87f302ad020602792ad0b9623aca7394db09124e9c3e0884b0246014435a800101020944052815b099e157c2df92571d0a54740548087052e005c1c09557291e39aa054c6a725de1cc431c40a581322164894814707ba4a1a040c4cf0b963944104808102b61ad42af85bf1166547410383570e6259a2040c099273221648948dd3001e00640a3838d040e56c203bc5fd1ebd013e000804f1dce000425c8dd50d6a19441b585e50be2088a027c04500ee12e435a86510002132c05286a9061a4c9c2ad804e80ef12e4000822b1c5e153c086807680fb004c958407784ee13d435a937524b21d4c2e58b1e80cf10ec2da819080cb00049938e7480a70004728404f9b9242941b540458002381201fc029258d00ee95e93571c4900e60008f7b01863d32010c28f2042027c8f381090f59007e19d8f50801b0dbc0db40079c5e4e8c73a40059cd603cc4108f828003001c000800d003e00e40bb803b008a0014744802123b23982002c007001a4764003801f001a05dc0228a6f19ea33c46699253091200dc2fd8475093e0004013803b00de00e400284bf1cc2024c62b945d0b5e1ee41fe87c5204a4c5c063828f029238c40a2910b27660e5c465803e808b001c00f8489001a17ec2d584ed006e11d424f803b02ee00e400084bf274e1ee43df87bb0f8a40fc43c90252ad60a3ca42951f017639ca01dc00d000e007c0bb803b008a4764000800d000e007c0bb802700723a2432384890bf645fc25f8e6104b2517462b91030f8243c446a81d2808b003400391d9000e007c244800d006e17ec23a849d02ee00ec01c8001097e4e9c3dc80451c2a399432385d9220253c40738e28808b00e4000800d000e007c0bb803b024612fc013835104b20abc748403b801a4e4401c800d000e007c244917f00020014022887900761f04425804f1cc2387412c91372ace242c736951f070202a4745404f8002048c01384bf06a2007c2448007001a135ca7885af007e00dc2fd8475093a12642d58cd32232388c0c28164808b1eec01dc027274e51747304039801a001c00f848922fe00048d58e87274e1eec43c80b3001a001c00f848922fe46ac74380010bf64e9c3df903f0f7229bc0138123006e11d424f849d093233f403b84bf19a6494c3c580391c3e0104811808102920ab201cc78b09da053c01f85b327d60b3c719401f80724f7c43c87bb003e0004013900500a6093403e951e807302c4003401f803e00348ec8006803f512c000801f0072401413082591cb500e600f8001008a4014000800d04b200ec70a401f8002007cab89189001a0004003801f247e401200fc01f0002003402280392b96387a01cc039000d0116ab88000803f0004873803e800f007c000804b001a12fc0038ce119ca011402780651cf202bc73482610156019c73d864728ea16bc0e4826526e203043e39025051e477cae6849f0cbe29a49b5858701fe1d4c02b901d28d103061309016815f001c027804519ca338400f800d04f2019c73d83fd00fa51d42d780af051e477cb35849f0956197c5348c0507c2161a057c045001a000401390250f8e1eec8738053007e4cec5fc407d8002009c43c88770f761f14029902501fe2fe41478cd880cf019c0274065809e007c006805b896a54fa027c045000e007c000800d1cba013c73d80211cf217d403e8064809f001c72e804f008a0004006805b1cd201f473c90050f821ee442587c5204a0a3c46d83811cfa048405440ab998e000203ec045001a001c92190250f9a43c402782d1086e39f202dc0071cba013c0228001001a09b432e9061051e348a027c007003e0004006825504b239a473c85f505d101160038e19008a013c73d804319c206ea022c007008a39e40278e7b0002397412c805b1cd240143e090e11b3a39f202dc007009e011473c8e5d0002386400f800d097e09b41fe805b10f239f4a76803f14fa1e3c21182b722c1016e12c9016809f00349c880071c32011473c801f0002003425f8e5d04b2013c24490050f7621e473e820919ca3384a76803f14fa059c3c693510181013e00380451cf2013c72e4045800e386400f800d00b6001c00f8ce10089016e70c8ce519c249f2003c05b00fa0004b0e824d00de43b4a0f80ff0082122c0b5800710ee0bec3e28e63204a09841478e5b19b22fe2003c0010056122c00681d1097e05ac970959710ee1be43e28867204a4c5c2c88413041e49dc4808007015d01f602d82f70019016e000848b001a12fc02d807d01ca43b40338105070501f6015810f01a5016e2458001001a016c92a8cae80b7000400f81a70156000465c8001034e095419b8e16803f007c037800100b639dc1018caf0002507c015800d097e39840038e8720c60a3c94f825501f639b202dc01f01c6000473e948d00b62a3c73d405b81c6003402d93911cb9016e00080e3024612fc02d8e7900fa096402b87bb03b5016e071800d097e418c14790250f8a21dc1c3401f80b6007c16184811c3206ec0068043272239ea02dc2c50916007c00080e5001a229470e401f80b639dc000812300b6007c00084bf1cba39dc73482550199016e02d801f0191043e00383728193547c000401f8002032473b8123003e032473b8001097e)))) (q (q (ReplayFast.packedGroup 6 0xa7eaf184ab07a105f6264804d0c8e05f202ac1e500aa08c20bec86b26310486a4481f081c3096c68787c10f7a201c8c980e115e604820adc23101d6085a090c17d02b5026e04d809f236607c2001c121195e343c9558002816309ac058415b8052056a14ec26100b100feac18419007d001625b83330e161c4499140018002001214dc0010fa50a5600082a285270004673428b800233a2143c0011ff50a060008cec84fb00046b142798002375a139c0011cd509960008d18849b0004774424b80023e5a120c0011af908fe0008d80847b000475a423b80023aa211cc0011dd508ce0008d8284630004740422d80023efa115c0011ff908a60008f94844f00047ea422380023b9a110c0011fe908760008dd4843700047fc4217800239d2109c0011fc908460008fe2841f00047f3420d80023e22105c0011d0508260008f82840b00047c9420380023d7a0ffc0011ed507f60008f6c83f300047a641f7800235820fac0011ed107ce0008f6e83e3000471741ef80023d420f5c0011cfd07a60008e8483cf000472041e58002397a0eec00119d5076e0008fb283b300047d241d780023dea0e9c0011b3d072e0008d1c8347000470d40b587024452059c3d9016607f2005c14d2045000e190802b000602d4231800b034500ee27a803a834f2f8c0d341c384ce0e2c5ea41a78b52169c2ad81a6818b0b2c06241a78aba069a0dbc503095e13342a985bb2aba45449ca875301fe191487c40c5812e03120daca6f19a6494a0d9d5ab0b0d03060609296835f195cb0d4175a4f60b9c112415982ea0e548d9801d0b7a057cacd812f0aa6056493d82a526a20d5c22694fc81ab01ec2eb80d480f301e482c41ad827650620d5d1dd0466477a0bac15f02e9069e01b83b90bde145c23a419b891a4734238419782560cba0cac7610509064632b95dc831f051c54540f1839e091202fc26917aa017c0788334831709ac0f3403b813e00bc2a78107007647b490f818320bd062625c865704ee0dac34385cb0ea64f9c2354187ab860a6446688231bb105de9da931882d70004768416580023f3a0b0c54f02224f449d1415b8642048405a405584b203ec02a40c78eb600aca0391030f7e125481f80c682af0954824404b8702012a084c5d702110556a2b91ec829f048c3ad91eb033a1efc24a8de4807b00f481841138652538a05ec579016f02f41d5854f013e48c48f38579016e02f4b16835f107e1f849cd410f8892110c1ab410989ea21848f64105a74203ee53687b881e700a442240e784a20852072c0011fad038e323835c81ab56a498c40d386920d1c024832c819b1f1c03a40c9893e4ae2063c123255a13d433240c1867e0b0205fc0bd25ea15e205dc0291bb502e625a8775050235546d783a281670ca4b24404f9716013c5b040878a22021a025c255009502c625a821280f34b4403c40a58dca0292051c6dd0145021e2668086815f12ac116401f8cc2007a055c4b5071101fe2f6807e8153428c2b040a58dae2c72051c6d51d99027602681e8810f059c8fd408198062dcc6004077a09e437c095809680db004c239404f83022c2a01fc33f089d00ee8f688a1255100e627a8b1e803f09d41ad4007800e12e400f828317e61adc92f8707058612041bd4007803e4e44022801f009e55d400f86510d6e013c14082c30902000400384cb0d52386c1589365265e18443c68189088e0812003c007003e194435b804f1aaa0a04000806f098e010401f8039005200ec3dc87bf0f8a219c81f9317204a0a3c0a484cb0d5a181c243850d01220c0430c868326c21d4c2d285af1b8e38ba01fc0011f263ef401f8f68800f007c32886b7009e3554140821b0586120400080771c3639fc03687b9000d013e02280010102013c00f8e1b02e209ac17e4081809e020400f806f0d6e0aac1358bd5072a02448a480b9060502060008e6b024201b43dc9570809f013c00f4077899e1aa40b0406d90ce1f1400f86b70ca2132c35482c30902131c0209295262e40942448149051e1ab499786070c22183c3c684870a1a16fc9a8809c809f1adc155826b07662f5480a851306fa51f49c5959e803f063c00f404b824e523a010c1691165007e0008e7f009e012c000806d008201dc9d380270f721ef43e2902501023f3c01084b1003d0206036804f00ee4e9c3dc87c5204a0a3c0138123008201bc028804b0d6a194400080930102021c0e8825103163d7c10d8d5104ea1d4c7358145017d021e0138041009619448318fb31e9a086c126818a810301dc000833b096239d203bc04f00ee013c015806d0082131c037805100961ad4328800102464e9c47592ad09ea408c3e087b90f7a12242e58149100e1f148c99025051e024c8318e5104a207640c5809b001638bc0408aff1cd60c840f2821d0c862a54562408180a20cec2af912701fa051c2c283dd0d0501b602786b50ca2000409193a70f7e40fc0368f1b099e02040518fce810301b40278077867223aa036c04f274e1efc81f81230d6a1944000808100da01dc7948eff1aa2153c3a9808680ef013c9d387bf207e1ee481081230d6a194400084cf014601da036c081000202940368f28814b133c02793a70f7e40fc35a8651000239d409180a39aa24a2c3a98549010f506c2bc4081809e4e9c3df903f0f7a464c3dc9021004e) (q (ReplayFast.packedGroup 6 0x40fc0b68051028a20b42df800700de123401b800d01f21d842a7857909da006c03188df00cd018e049806280cf4ffc2df84cb0d7254cc0a586110f1a1e2c033400d80de017402b816d0042017c00a8051105a051401b827304c202b43dc87c50b7e001c0fa81f90ec20c840069316806f123413985bf0996001c01b8a6f0bf611d424e911b01a606d43c585a30efa086c28c8bed010207a2010c02100ba015c00a8051012a04a412c825f03b2074c0484095812a00541ce816d00be030c056409185560242061c7bf207e1ee481087c3009a07ac14981dd03d204442a791e72462131c3ad88750af2054c324864b09ee13c48f1409580be07c2048d3ff0cba16fc13381c303f60a8c033d35101b1008602e805700de00dc2df84cb091a29bc2fd8475093a446c0698163004206d4103878b0b46146c28c863f0c22043c1bf8356801b05243be800c802b011402e803500ae16fc02f806f25fe034cb1e827904fa566c04f810d0a9e0052031c28d14e100560a4801480bf001c02b805d2a5e040c02f84cb0b7e21f40af855f2b3616a43c580630442039411593a70f82212ca4481b504e60a8411640638d1a015c02e952f0206017c26585bf277e14340f281eb052607740f4825921c6131c02080c7033a1ee427b84f10c92192c3e28867109201cc24388b90522183202fc05d00ae132c2df815f0abe4efc0658091223a16a4288878b0586054424686b927fe4734aeb9672801b2ef419594ad0019015e0f3809500be001c265805d00ae07fc061826303d5015e04a805700be001c02e81e504b257ac32e930500ce018a04ac1e7000e08c402f80f9023a15942af805100ae01bc04a800701fe0964a6e94830f7205243e29025051e041c139800108aa1df478440ff80ae079207cc05d0cba4c140f54067918a07ca031c221044e07d407f82592bbd017e02e80630206017c02e8067006a03e2033c10300ae001c02f824d02d608ec0a680670471040e02e82c9008903e602084c7020603e487a81f6820743d413e40f98cb60172048c55f02e5018e1198d7f029d017e02e816d044609e410e963c80af015c0318e2502da08142a7805f000e08a4026804105564e440eb91c904be0b1c3dc406380be015c02e805100de03e41028007045255d413981270ec2051c048405780be056c081827300a20a6c0bb80070462098402b87b900ba1f141618151276609f403181f48207017c0ad810302ef030c0f84103800e08c4081805d01fe05da081c05d058605442658149029a09f40fa84af0b76154c281955d0b4a1dcc288918281ff03fc08181f5095e4bb20bbc2c52905024604880070509056e02f805100de0244aba827302b604742b2800702ee1df4115875f031d05de02f805100de0244aba827302b604742b280070ec21df40c7415b83d603e402e405f80ba0b0c0a8805f0466053eb1e823c80bf056c02f8b3f03e1017e0a7805d0966132c02f414f80de0244003824d02b6159408c9575029d056e02e82c302a2056c0b6c4cb04c601720adc22304f258f20a7c147032a09ca080cc4915922a5c5de404b809609ca06ac1e50462079c0f588c503d101ee139807b04ae076202ec00700b9018e2a987c52616018a065c16d2a39031e12c814e80bb085c118805d01aa00aca2e87bd10be1ee43e287c11096438412c82c301964c5c1478291029207a408080c703d504060f4865d0082131c43384cb00560144346804d0aa616ec2d2850d090e04040f3809b0f5206fc2e282450c1a22e40e281d1043e0a32080c051258e04540f8911104e6443c1c08da081ab0ad402e802b05020794263804102b6079c87392c7022a408c3dc87bf03e2052481f855f03d2018c16c81ea80c7132c2dd818d11665474803405d809a0114140828b098e0b3c0bc81e7020207ac32e805d03e2153c0868063097a0e0424b91e680c70a04145817903ce04040f582cf09ea01740f8810d0a9e014c168817680bb0a04145810103d613d42df84cb0abe04ac0af833129120b6c9df960b0efa03dc031805d04e6144406a9651003a014c9148236820316fc25b813903c2040416542db82564564900827305af04240294179859e079402084c702f605e40f5811921ea0b5c0f842cf859e079c16d81eb272248940298137021209ca16dc4e703c10b3e0bc81eb09ea04649c8805303d20b3c98c42d7a2b20b5c139418d8996154c2dd93c109121ae40c642d989ea4c3a0c6c7c5262e05249e484cb0aa616ec2d4818d0b4a1e2c32c86a50a221b9c3978640831b010426387c510ce4c5c8128149051e063216bc257086a09cc3be845504361fea16ac5cb02a90b4e026854f029a48ca168c75b03d10b3e450930e859712dc18b421b8eba1d8410d42c584be0b12163c027013e312c90d87a8820f0e3c1dd4067820e579c44e8066858b4e4402940b390de418c0e480b301810afeaff94e2807f2aac01f8aa4857b45640f742b78f8e40c215ac1c119c107ee13381fa852b09cc14a94108567228423542af833e1f1c9a140c18cae09c4437906303924ae420f80c0855b45640f8417d82fa014a154c5d7263209748f442a782b601120d8c65704ee06c46e0417584d605d2150c4370541029636e80a481471b7c05142a3839a4a920d7c4b9035d021e2ad808681b3123406c42a1824a0b7211bc2370401) (ReplayFast.packedGroup 6 0x191c14c84c903ce013c156406780be019c0388131026e07bc036820880e301c400d820880e3076402f92b301ca191c26482d3057901b62a7809f2ae61fbc011809d01c9019e01181d100be01bc0729159018a07bc0b2854f09ea05f2028d1591576441c89e80ed0e1e155c847877f14d62b6c0c08a98806300fc0338273030e047c3b08647007200c42b2806f00da4044a2285cb09da01c403b826f00a101ce8c580f10dcd01c68ec83c723b209cc3318053064209743be810080db191c0f2806d046a441c2e582730ec2055410b406d84e60b5c10b405183b200b40284067a2b200e201fc231004700c401c805f0046019c2b2806f007e050c024c277097243a40358013009100fe01881e700be008c01f40658532322201fc0310072019c1398277001a01bc029806503ca025c14c824f086a00fa032c06704e6014c1908039023e157c1a28065005a09dc27a86bb28fa06242e591ed0ad6216c0c1933080cf00e426482770cae4564033804122b2132487a81f080cf00c40eb8e25005a174a011c039001a01bc01180638512416495980330cae458c43780b307b20b7c89e404982ea025a011c039006200342b2806f2566050c14490590066195c8b1886f039202cc15282df01de4a5c0118341009101569228096809f05340cf80cc809b0acc1b6403980060112018c003008a006e00d81e5007200342df8031011e013c00d81c1009a0154a3681fe80ab16fc047800d006200e4027801b0382017c0268273021207e48268499093a058c24f80330ec2191c13e82d50355013600685bf006209f40478137089609fc03581b9037a127c0b482a326a100e62a7805f0992013c2df804d09ea00bc086805504e61f5c27a90a90ebe15e401c889b0b9620cc3228647063612e435d82830d090156086809f011e04dc22581b9037a052406787e68063023c0af812b164a00c42118be28037013c006820b00820adc862805503e2541400d812104e501563f48509229600bc27a854f013e04342ba80bd23cd0146139807b0ec204941908671118e464c4029098809f085c0018045009e4c9c118404f8516003410584c90006011401a84b30502013490181e52a6e123490c80532022094c2e588350a9e065c0f8403182564f0c1e4401181564a72001c0110006015401887c70f76013c07a820c809f4b24018c00300172f4c02f4003801a082c001801103cd000e001800b21ce1ee43e2924d00a5000e0f2806303a2439c3e0884b00160454008805100de00c4139825b0642013c001806d04d6195c033406daaee439a033c1490302465c124801d1b0d013e08a801100a201bc09f826b170e0caca5690c106de013a018c031004e4b1c0f84031a1ce1ee43e284c900620a3c06b807480c7002c2648055004e059403181db258e080c03393a7052a04d410840678cae09ac02a8027258e080c0208115002201443e087b9100e212c3e2902500e20a3c0a4927b031600c42af801d037e0e0413980f704b60c840a381ed079a12d49954063a4864a32005c055004e002c0b290e70f721f149639025262e080c1478149053e09cc03182128017010411890e70f82438426487b90f8a0454039802720460524036800b051e019c139829f051e4b9c0ec406d8c8e5162033c08303d1002e264800b03e1018e041820e80ab0154690804100a600440f3805f099201542588027022a002c031850303e204d4139829504b60c843e081e9109610e41d6406380be019c246806280cf017c264800b00ce07c2005c115004e002a033c05504ea195c02f84c928e60a3c03987c70f764e9c0f5406380aa195c08a84c909620044013805104e6051c14a825b064203843e087b910961f1481090b9206201c4039814903020a3c1e28381031602340f7405d801a2f4c143405584620034105805d004e018c0338055002201449d387b90f8a15940a0924b071e099c16184812bc6090c24f866100260a0490c406780c601740918011004e0154028806f23b2099c0bf825f00a5018e02e8027244209ca02ec23103d6003400893d50fd6172c10581e703aa014a02bc6cd014500960918b208023019c031805700ba085c258828b0502001c037865704ea01b400885f3247611d400982bf002611bc00f802480230a04258828b08e611c40088013003e4b2c2f5406d84ea195c258952b015201b2033c05d091a085a031c05d042e015c690827300ae001c105805300c6079407d8d0e80c7015c02e926f042d015e02f8231004e1a3402b82c30902017410b828100c607ac28185c1095e07a40418273027631ec3b691510aaa066a031c05f0462018c029825f23d61f04870815d03d1018e02e805f004e1a3402b91d9042d017e006820a80bb017c075823100be01bc657848900be0b0c2408027009a1aec140805d03d6170406880b900a609cc687809b0f7201043d481bf02b202c202ec48902464e843dc90210f8a4ab42e5856500be1aec230805d204a0a3c93d818b04d6073c0e683810d06184c8f387470c7204843bd405f83ca017c10a825500ce018c139805f29022fe4082406788c20174013805680c7017c073805280bf118402e820a80af01541054043ac4e082a01bc0430415008613b814300fa02ba00dc2312b86082a00ac08b27890036003823100be005402e8057004209cc13080ad0f7e))) (q (ReplayFast.packedGroup 6 0x14004819904e5002e00283370001002600681e50016085c004805300023414021400d8016085c004805305020004161843500c201e48318045051e0032005c00900a61fac00240098012002c0008005066e000403092ff042d0026004800b808a00b41ce817b052a1f04425801304b60c8408b800103d24a14005823080270c8408b81d1073a05ec0f28099086a004c09f8a75073629e2009c1170002004c00580450052096c118829d0f82212c190928503d1004e022802904b600040f28059086a1f044258321078a0e0489440018002068a006c11b02ad001600081eb0346001410b800d00c208c4844804509760a9c01581e700860474162808500b215243df903f0f4a07a2006c0010346001c145800d037607942df81eb002607c48ae896b008a4e9c3e0884b291209cc0f48423054221bc0294013800200340d184cd01ba004c25c8089171e029c0d84013800a085c0f58045013e153c086802f09ea4e9c0b080250f721ef43df9021232640fc05b91e4801b00040d184cd03d6001410b81e7001600340f880130972029c01d85cb013e153c0f28119005e13d4140828b068a01e413b81af0ab6008402987530ee215e405f807303d2228c0f181df051e10ec87882cc8027027c0f38119005e13d402293a702c2037c3de81830fa9003600081a3001613340b8855f001a005c07e9127068a5762006c0010346157c2669399068a0262005c007006d0026000908903450016000828b0346001400581e5041607ac0048045001a08c43238259033a07a2006c0010516068c002800b0012011401381eb024607942668d212696014c2a4855f04a203cc0f887b90f7a1efc04f8c4b2042464c81f92d509da15e405b934e801706ec01b4009800200d425981a3099a0a041459222800b00040d181eb000a002400581f10a9e0114003823103ca096406a816711e60e04625400b80020114003823103ca09640d181eb0abe03540f491eb0f82212c09682bb0096443a004c001000a01140038231034607ac85882b1058a079c08e8009052e064c0f48381003253743e0884b1b423c441394009800207ac0028045034642c40f3811d000e08c416281f1272207a402980bb2bcd001614582812c79000e0a480b48003001401c80010006154c2dd8273027a454410b400180060004b2782168003000c02f92ff001200041cf820c8007017c25b80090002002c09c939309da038c001400b80be0034139800b03cd0036004800100be534c9cb84ed01c6014a005c009073e0002004c1e5000200e4002805f001200cc13d937b046a01042a985bb099200340f481f100164d0c3e391dd218a05ba006c039000a002401991bd03cd002600080130012014c2eb82168013014c00980050b7600e425b805f001209cc09e93970d8213b43a982170002191ca2b93188013004c01c80050002017c323800d0036079c25b8139272600248c2401b807200148e0820c802700e497f8004801b0004a6881e8801712dc3a9875d0b1a04f4139400989da1d4c1544003a29e014a000c039000600041184005801207aa000c00903d612e4006806f000a000413b8657256201ac8758013012e0914aff82c106a646cc2e0865704ee4ac400992d10972128c00d91c52329000609e800b04e604cc002800d000207f40f7824f086a0192000c13d04e60c8401681d1003a002c0998139000a053400f84550002304200fc00d00de08bc57081bf2455007694c955b035d002e09e827302720014006824b0412093c0008064800b4d54002801d026604f41198283001a0b0c24084b90d76069434286870bca002c112401d800a4d5414182c3090208cc00e85bb0141007614184b900d62bec0098b7c80170074005400580de007c35d8bff0009007e0e89327027a04cc25c946d02ea00740e7800b035e064405588fc80170b0c24093550ede1da42c08583014a1b9c1aa834301b64fc2002c273022e0c8414193550972074457d806b00260124002927b05ce2ee2001c05304620034004800300de00c41118265039612d432b82710016007c01e80230bea1a2201ec5c120c621bc20f81c904e21b8403f85ed003641040898219025e0b9c1728db0803f0024001803104460034831806f003e01fc02d8112803f00c400180090446002c0e58265004616ec00f402384e2195c3b787692c1e1b9c5348cf6803f21bc13884b5232a008c1cc813e8017072425a81cb04ca1dd400f800b021500c6006806f0062018c1394031a0b200cc006806f073a00c404780c080634164037865709720152011ca69038e29a42ff81b280371b6c32f8dc080171b8436785ed1925002601c801b03ce017c0058009007d002e0f8800b04d2456413981e7004600fc10b802f09ea04240298033039208d410085cb009a07a2011c1e70062017a004c54f0c8e1324157809d00121fbcab9400b8046006c02782730016014403383b5118623243e2915300ba21cc3e2805f0ec2061c4828241047e049419082a1079e0f34218842d29f600f44834051803601bc04b800b009e09cc072810902ca017c00d82090aca416c0a18031891a00c2005c04f04e6006c00580e50ec2017c32381d904121324006856500de025c16981ef006609bc0e4920100d20324028400b80ce230c3e2800a80cf017cae1803e809f00fc033801b00be) (q (ReplayFast.packedGroup 3 0xa2c04385032aba004423c81ad2359002e005828b03760792005c2c3000a085c19b8060801329f40024007a9be0aeca6490f700320614a55800d002e001c2af805721de06840d48008800f43dc00c8ddf000e09b40c2816711e652ac00684cd202a16fc0d34007800e002a006c0072162018410b400ba162059c2df959b1ffe23cc0c28019008e377c15c828d07a60f749a88c8e80134ffc06c4003801a0004005800904e6001400a8043056208c402282c501d21ee4810801303e2099c32e82fd0006091a009c273000a32d4000400d801608c4000800503ca018410b800d008a096401381b6801b002c0008061042e) (ReplayFast.packedGroup 1 0x181e70002002438f8007099a002c0028553272a1d243c79117001e12bc2a984cd272a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41114 : (runProg 6 (evenMask 217) (s41114,get4 s41114 0) p41114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h35 h38 h47 h56 h68 h74 h85 h104 h108 h111 h116 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s41114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3479,(R Z7841 u128 128),(R u1 Z3 1)⟩,⟨Z932,Z4520,Z932,Z932⟩,⟨Z1552,Z5190,Z1552,Z1552⟩,⟨Z2586,(R (R Z6720 u4 4) u68 68),Z2586,Z2586⟩⟩,⟨⟨(R Z348 u69 69),Z3696,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1136,(R Z4761 u8 8),Z1136,Z1136⟩,⟨(R u35 (R Z1786 u33 33) 35),(R Z5648 u56 56),(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨Z2800,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u10 Z672 10),Z3879,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1250,(R Z4891 u8 8),Z1250,Z1250⟩,⟨Z2148,(R (R Z6022 u4 4) u68 68),Z2148,Z2148⟩,⟨(R u121 Z2974 121),(R Z7067 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z783,Z4232,Z783,Z783⟩,⟨Z1447,Z5083,Z1447,Z1447⟩,⟨Z2371,(R Z6319 u104 104),Z2371,Z2371⟩,⟨(R Z3210 u128 128),Z7424,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1000,Z4584,Z1000,Z1000⟩,⟨(R u91 Z1591 91),Z5295,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2681 116),(R (R Z6746 u4 4) u68 68),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3746,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1170 u21 21),(R (R Z4795 u8 8) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1894 101),Z5788,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2840,Z6918,Z2840,Z2840⟩⟩,⟨⟨(R u10 Z688 10),(R Z4012 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u10 Z1324 10),Z4931,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2256 108),Z6094,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7116,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z814,(R Z4300 u56 56),Z814,Z814⟩,⟨Z1502,Z5109,Z1502,Z1502⟩,⟨(R u111 Z2428 111),Z6377,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3280,Z7501,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3594,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 Z1073 85),Z4656,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1631,Z5431,Z1631,Z1631⟩,⟨(R u116 Z2698 116),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3792,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1199,(R Z4828 u8 8),Z1199,Z1199⟩,⟨(R u37 Z1961 37),(R (R Z5966 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2923 57),Z6949,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4084,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1381 91),Z4994,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2272 108),(R Z6140 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3132 121),Z7296,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4372,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1519,Z5128,Z1519,Z1519⟩,⟨(R u108 Z2474 108),Z6509,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3378,(R (R Z7545 u104 104) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z288,Z3637,Z288,Z288⟩,⟨Z1115,(R Z4720 u56 56),Z1115,Z1115⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6823 u4 4) u68 68),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z622,Z3841,Z622,Z622⟩,⟨Z1234,(R (R Z4864 u8 8) u56 56),Z1234,Z1234⟩,⟨(R u57 Z2083 57),(R (R Z5990 u4 4) u68 68),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2942 121),Z6998,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z755,Z4152,Z755,Z755⟩,⟨(R u27 Z1398 27),Z5058,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),(R Z6262 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,Z7356,Z3178,Z3178⟩⟩,⟨⟨Z899,Z4444,Z899,Z899⟩,⟨Z1536,Z5163,Z1536,Z1536⟩,⟨(R Z2565 u52 52),(R (R Z6625 u104 104) u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3434,(R Z7696 u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3508,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨(R u27 Z1559 27),Z5196,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u35 Z2606 35),(R (R Z6728 u4 4) u68 68),(R u35 Z2606 35),(R u35 Z2606 35)⟩⟩,⟨⟨Z381,Z3715,Z381,Z381⟩,⟨Z1140,(R Z4765 u8 8),Z1140,Z1140⟩,⟨Z1818,(R Z5694 u56 56),Z1818,Z1818⟩,⟨Z2804,(R (R Z6872 u4 4) u68 68),Z2804,Z2804⟩⟩,⟨⟨(R u10 Z676 10),Z3886,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1254,Z4905,Z1254,Z1254⟩,⟨Z2160,Z6030,Z2160,Z2160⟩,⟨(R u121 Z2978 121),(R Z7074 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z793,Z4252,Z793,Z793⟩,⟨(R Z1472 u21 21),Z5090,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2377,Z6342,Z2377,Z2377⟩,⟨(R Z3234 u47 47),(R Z7445 u104 104),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4600,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u91 Z1598 91),Z5327,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2686 116),(R (R Z6767 u4 4) u68 68),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3760,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1177 85),(R Z4801 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1899 101),Z5854,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2853,(R Z6924 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z695,(R Z4032 u8 8),Z695,Z695⟩,⟨Z1351,Z4940,Z1351,Z1351⟩,⟨(R u108 Z2260 108),Z6110,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R Z3074 u52 52),(R Z7129 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z818,Z4316,Z818,Z818⟩,⟨Z1506,Z5114,Z1506,Z1506⟩,⟨(R u111 Z2432 111),Z6449,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3317,Z7509,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3602,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4672,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1644,Z5441,Z1644,Z1644⟩,⟨(R u37 Z2706 37),(R (R (R Z6792 u4 4) u68 68) u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3814,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1206,(R Z4836 u8 8),Z1206,Z1206⟩,⟨(R u37 Z1974 37),(R (R Z5972 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2929 57),Z6957,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,⟨(R u91 Z1385 91),Z4999,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z6164,Z2276,Z2276⟩,⟨(R u121 Z3142 121),Z7308,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4396,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1523,Z5132,Z1523,Z1523⟩,⟨Z2537,(R Z6538 u104 104),Z2537,Z2537⟩,⟨Z3385,(R Z7565 u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3645,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1124 85),(R Z4740 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1735 u33 33) u38 38),Z5572,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2771,(R (R Z6829 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨Z642,Z3860,Z642,Z642⟩,⟨Z1238,(R Z4870 u8 8),Z1238,Z1238⟩,⟨(R u121 Z2109 121),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,(R Z7013 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u111 Z760 111),Z4168,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u27 Z1402 27),Z5066,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2336,Z6286,Z2336,Z2336⟩,⟨Z3192,(R Z7371 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z906,Z4460,Z906,Z906⟩,⟨Z1540,(R Z5174 u56 56),Z1540,Z1540⟩,⟨(R u116 Z2571 116),Z6664,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3443,Z7756,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3515,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4552,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1566 27),Z5236,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2627 116),(R (R Z6733 u4 4) u68 68),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3721,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1154,(R Z4769 u8 8),Z1154,Z1154⟩,⟨(R u37 Z1880 37),(R Z5734 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,(R (R (R Z6883 u4 4) u68 68) u128 128),Z2824,Z2824⟩⟩,⟨⟨Z680,(R Z3980 u8 8),Z680,Z680⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4913,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6048,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,⟨(R u121 Z2982 121),(R Z7087 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4268,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1482 85),Z5096,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2381,Z6357,Z2381,Z2381⟩,⟨Z3265,(R Z7452 u128 128),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1022 116),Z4616,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1617,Z5347,Z1617,Z1617⟩,⟨(R u116 Z2690 116),(R (R Z6773 u4 4) u68 68),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u10 Z475 10),Z3778,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1184,(R Z4806 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1937 101),(R (R Z5953 u4 4) u68 68),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2857,Z6935,Z2857,Z2857⟩⟩,⟨⟨Z705,(R Z4048 u8 8),Z705,Z705⟩,⟨(R Z1357 u74 74),Z4967,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2264 108),Z6124,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7146 u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z822,Z4332,Z822,Z822⟩,⟨Z1510,Z5119,Z1510,Z1510⟩,⟨Z2449,Z6469,Z2449,Z2449⟩,⟨Z3327,Z7520,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z247,Z3614,Z247,Z247⟩,⟨Z1107,Z4688,Z1107,Z1107⟩,⟨(R Z1654 u128 128),Z5463,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u101 Z2729 101),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 Z566 10),Z3820,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4846 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z5976 u4 4) u68 68),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2933 121),(R Z6974 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z735,Z4120,Z735,Z735⟩,⟨(R u91 Z1390 91),Z5030,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2299 u47 47),Z6234,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3155,(R Z7335 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z883,Z4412,Z883,Z883⟩,⟨Z1527,Z5137,Z1527,Z1527⟩,⟨Z2551,(R Z6568 u128 128),Z2551,Z2551⟩,⟨Z3412,Z7646,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3666,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1128 85),(R Z4753 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1759,Z5592,Z1759,Z1759⟩,⟨(R Z2778 u38 38),(R (R Z6837 u4 4) u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z654,Z3864,Z654,Z654⟩,⟨Z1242,(R Z4880 u8 8),Z1242,Z1242⟩,⟨(R u10 Z2124 10),(R (R Z6006 u4 4) u68 68),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2950 57),(R Z7026 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u111 Z765 111),Z4184,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u91 Z1422 91),Z5071,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,Z6296,Z2348,Z2348⟩,⟨Z3202,Z7385,Z3202,Z3202⟩⟩,⟨⟨Z918,Z4476,Z918,Z918⟩,⟨Z1544,Z5178,Z1544,Z1544⟩,⟨(R u116 Z2578 116),(R Z6672 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3456,(R Z7767 u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z4568,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1584 91),Z5244,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2677 116),(R (R Z6738 u4 4) u68 68),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z3739,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨Z1158,(R Z4782 u8 8),Z1158,Z1158⟩,⟨(R u101 Z1889 101),Z5767,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2831 u56 56),Z6895,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u10 Z684 10),(R Z3996 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4919,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2252 108),(R Z6070 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7108,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z809,Z4284,Z809,Z809⟩,⟨(R u85 Z1493 85),Z5103,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u111 Z2418 111),Z6364,(R u111 Z2418 111),(R u111 Z2418 111)⟩,⟨Z3271,(R (R Z7467 u104 104) u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3579,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u116 Z1033 116),(R Z4636 u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1622,Z5398,Z1622,Z1622⟩,⟨(R u116 Z2694 116),(R (R Z6779 u4 4) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u10 Z482 10),Z3786,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1189 85),(R Z4811 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1941 101),(R (R Z5957 u4 4) u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u116 Z2892 116),Z6943,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z712,Z4068,Z712,Z712⟩,⟨(R u27 Z1377 27),Z4986,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2268 108),Z6130,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3112 57),Z7160,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z827,(R Z4356 u56 56),Z827,Z827⟩,⟨Z1514,(R Z5123 u56 56),Z1514,Z1514⟩,⟨(R (R Z2458 u44 44) u47 47),Z6493,(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,⟨Z3372,Z7529,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3620,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1111,Z4704,Z1111,Z1111⟩,⟨(R Z1658 u128 128),Z5492,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u101 Z2738 101),(R (R (R Z6805 u4 4) u68 68) u128 128),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u108 Z610 108),Z3833,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1230,(R Z4856 u8 8),Z1230,Z1230⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z5985 u4 4) u68 68),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2938 121),Z6982,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z751,Z4136,Z751,Z751⟩,⟨Z1394,Z5042,Z1394,Z1394⟩,⟨(R u101 Z2311 101),Z6250,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3169,Z7343,Z3169,Z3169⟩⟩,⟨⟨Z892,Z4428,Z892,Z892⟩,⟨Z1532,Z5158,Z1532,Z1532⟩,⟨Z2561,(R Z6617 u104 104),Z2561,Z2561⟩,⟨Z3418,Z7675,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z332,Z3690,Z332,Z332⟩,⟨Z1132,(R Z4757 u8 8),Z1132,Z1132⟩,⟨Z1763,Z5616,Z1763,Z1763⟩,⟨Z2792,(R (R Z6845 u4 4) u68 68),Z2792,Z2792⟩⟩,⟨⟨(R Z668 u69 69),Z3874,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1246,(R (R Z4885 u8 8) u56 56),Z1246,Z1246⟩,⟨(R u10 Z2137 10),(R (R Z6018 u4 4) u68 68),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u57 Z2954 57),Z7056,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z771,Z4208,Z771,Z771⟩,⟨(R u91 Z1426 91),Z5076,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2354 u38 38),Z6310,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3206 u128 128),Z7401,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z927,Z4504,Z927,Z927⟩,⟨Z1548,Z5182,Z1548,Z1548⟩,⟨(R u116 Z2582 116),(R (R Z6715 u4 4) u68 68),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3465,(R (R Z7807 u104 104) u128 128),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7842 u128 128),(R u1 Z5 1)⟩,⟨Z933,Z4524,Z933,Z933⟩,⟨Z1553,Z5191,Z1553,Z1553⟩,⟨Z2587,(R (R Z6721 u4 4) u68 68),Z2587,Z2587⟩⟩,⟨⟨(R Z349 u69 69),Z3707,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1137,(R Z4762 u8 8),Z1137,Z1137⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5650,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨Z2801,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z673,Z3880,Z673,Z673⟩,⟨Z1251,(R Z4892 u8 8),Z1251,Z1251⟩,⟨(R u108 Z2154 108),(R (R Z6024 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2975 121),Z7068,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z784,(R Z4240 u56 56),Z784,Z784⟩,⟨(R Z1468 u21 21),Z5085,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2374,(R Z6320 u104 104),Z2374,Z2374⟩,⟨Z3211,(R Z7426 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3551,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1011 u52 52),Z4588,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u91 Z1592 91),Z5298,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2682 116),(R (R (R Z6747 u4 4) u68 68) u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3747,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1174 u21 21),(R Z4797 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1895 101),(R Z5819 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2841,Z6920,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z689 10),(R Z4016 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1329,Z4934,Z1329,Z1329⟩,⟨(R u108 Z2257 108),(R Z6098 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7118,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z815,Z4304,Z815,Z815⟩,⟨Z1503,Z5110,Z1503,Z1503⟩,⟨(R u111 Z2429 111),Z6392,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3283,Z7502,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3595,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4660 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1635,Z5432,Z1635,Z1635⟩,⟨(R u116 Z2699 116),(R (R Z6787 u4 4) u68 68),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3810,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,(R Z4833 u8 8),Z1201,Z1201⟩,⟨(R u37 Z1962 37),(R (R Z5968 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2924 57),(R Z6951 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4088,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1382 91),Z4995,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2273 108),Z6145,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3136 121),Z7297,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4380,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1520,Z5129,Z1520,Z1520⟩,⟨(R u57 Z2490 57),Z6510,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3380,Z7554,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z289,Z3639,Z289,Z289⟩,⟨(R Z1116 u21 21),Z4724,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1726,Z5529,Z1726,Z1726⟩,⟨Z2753,(R (R Z6826 u4 4) u68 68),Z2753,Z2753⟩⟩,⟨⟨Z634,Z3854,Z634,Z634⟩,⟨Z1235,(R Z4866 u8 8),Z1235,Z1235⟩,⟨(R u121 Z2096 121),(R (R Z5991 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),Z6999,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u111 Z757 111),Z4156,(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u27 Z1399 27),Z5059,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R Z6264 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,Z7359,Z3180,Z3180⟩⟩,⟨⟨Z901,Z4448,Z901,Z901⟩,⟨Z1537,Z5169,Z1537,Z1537⟩,⟨(R Z2567 u52 52),(R (R Z6626 u104 104) u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3436,(R Z7742 u104 104),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3509,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),(R Z4540 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1560 27),Z5203,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u35 Z2613 35),(R (R Z6729 u4 4) u68 68),(R u35 Z2613 35),(R u35 Z2613 35)⟩⟩,⟨⟨Z382,Z3716,Z382,Z382⟩,⟨Z1141,(R Z4766 u8 8),Z1141,Z1141⟩,⟨(R u35 Z1819 35),Z5695,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2805,(R (R (R Z6873 u4 4) u68 68) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u10 Z677 10),Z3888,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4906,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2168 u74 74),Z6038,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2979 121),(R Z7081 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z796,Z4256,Z796,Z796⟩,⟨(R u85 Z1475 85),Z5091,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2378,(R Z6345 u128 128),Z2378,Z2378⟩,⟨(R u111 Z3251 111),Z7447,(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4604,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1606,Z5328,Z1606,Z1606⟩,⟨(R u116 Z2687 116),(R (R Z6768 u4 4) u68 68),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u10 Z466 10),Z3763,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u85 Z1178 85),(R Z4802 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1901 101),(R Z5858 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2854,Z6926,Z2854,Z2854⟩⟩,⟨⟨Z699,(R (R Z4036 u8 8) u56 56),Z699,Z699⟩,⟨(R Z1354 u74 74),Z4945,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2261 108),Z6114,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7131,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z819,Z4320,Z819,Z819⟩,⟨Z1507,Z5115,Z1507,Z1507⟩,⟨(R u111 Z2433 111),Z6454,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3319,Z7510,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3603,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4676,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1646,Z5443,Z1646,Z1646⟩,⟨(R u37 Z2708 37),(R (R Z6794 u4 4) u68 68),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z548 91),Z3816,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1212,(R Z4838 u8 8),Z1212,Z1212⟩,⟨(R u111 (R u101 Z1998 101) 111),(R (R Z5973 u4 4) u68 68),(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u121 Z2930 121),(R Z6958 u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z725,(R Z4108 u56 56),Z725,Z725⟩,⟨(R u91 Z1387 91),Z5000,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2281 37),(R Z6166 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3143 121),Z7310,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4400,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1524,Z5133,Z1524,Z1524⟩,⟨Z2541,Z6558,Z2541,Z2541⟩,⟨Z3386,Z7633,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3661,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1125 85),(R Z4749 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z1737 u33 33) u38 38),Z5579,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z6831 u4 4) u68 68) u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z643,Z3861,Z643,Z643⟩,⟨Z1239,(R Z4873 u8 8),Z1239,Z1239⟩,⟨Z2112,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2112,Z2112⟩,⟨(R u57 Z2947 57),(R (R Z7015 u104 104) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z761,Z4172,Z761,Z761⟩,⟨(R u27 Z1403 27),Z5067,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2341,Z6288,Z2341,Z2341⟩,⟨Z3193,(R Z7374 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z907,Z4464,Z907,Z907⟩,⟨Z1541,Z5175,Z1541,Z1541⟩,⟨Z2573,Z6666,Z2573,Z2573⟩,⟨Z3445,Z7757,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4556,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1570 27),Z5240,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2646 u99 99),(R (R Z6734 u4 4) u68 68),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z3722,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨Z1155,(R Z4777 u8 8),Z1155,Z1155⟩,⟨(R u37 Z1881 37),(R Z5748 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2827 u56 56),Z6887,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z681,(R Z3984 u8 8),Z681,Z681⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4915,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6058,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,⟨Z2998,Z7089,Z2998,Z2998⟩⟩,⟨⟨(R Z803 u8 8),Z4272,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1483,Z5099,Z1483,Z1483⟩,⟨(R u111 Z2411 111),Z6358,(R u111 Z2411 111),(R u111 Z2411 111)⟩,⟨Z3267,(R Z7462 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1026,Z4620,Z1026,Z1026⟩,⟨Z1618,Z5349,Z1618,Z1618⟩,⟨(R u116 Z2691 116),(R (R Z6776 u4 4) u68 68),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u10 Z478 10),Z3780,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1186 85),(R Z4807 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1938 101),(R (R Z5954 u4 4) u68 68),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2858,Z6936,Z2858,Z2858⟩⟩,⟨⟨Z706,Z4052,Z706,Z706⟩,⟨(R Z1358 u74 74),Z4979,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2265 108),Z6125,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3105,(R Z7149 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z823,Z4336,Z823,Z823⟩,⟨Z1511,Z5120,Z1511,Z1511⟩,⟨Z2450,Z6472,Z2450,Z2450⟩,⟨Z3337,(R Z7523 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3615,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1108,Z4692,Z1108,Z1108⟩,⟨(R Z1655 u128 128),Z5472,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u101 Z2732 101),(R (R Z6800 u4 4) u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 Z577 10),Z3823,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4847 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z5981 u4 4) u68 68),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z6976,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z738,Z4124,Z738,Z738⟩,⟨(R u91 Z1391 91),Z5037,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6237,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨Z3158,Z7337,Z3158,Z3158⟩⟩,⟨⟨Z885,Z4416,Z885,Z885⟩,⟨Z1528,(R Z5144 u56 56),Z1528,Z1528⟩,⟨Z2558,(R Z6605 u104 104),Z2558,Z2558⟩,⟨Z3413,Z7649,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3668,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1129 85),(R Z4754 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1760,Z5593,Z1760,Z1760⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z6838 u4 4) u68 68) u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z660,Z3866,Z660,Z660⟩,⟨Z1243,(R Z4881 u8 8),Z1243,Z1243⟩,⟨(R u10 Z2126 10),(R (R Z6007 u4 4) u68 68),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2951 57),Z7034,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u111 Z766 111),Z4188,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u91 Z1423 91),Z5073,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2350 u38 38),Z6301,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3203,(R Z7387 u128 128),Z3203,Z3203⟩⟩,⟨⟨Z920,Z4480,Z920,Z920⟩,⟨Z1545,(R Z5179 u56 56),Z1545,Z1545⟩,⟨(R u116 Z2579 116),Z6702,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3460,(R Z7768 u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z4572,Z985,Z985⟩,⟨(R u91 Z1585 91),Z5245,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2678 116),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z406,Z3742,Z406,Z406⟩,⟨Z1167,(R Z4788 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1890 101),Z5778,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2834,Z6898,Z2834,Z2834⟩⟩,⟨⟨Z685,(R Z4000 u8 8),Z685,Z685⟩,⟨Z1307,Z4921,Z1307,Z1307⟩,⟨(R u108 Z2253 108),(R Z6071 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7110 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z811,Z4288,Z811,Z811⟩,⟨Z1496,Z5106,Z1496,Z1496⟩,⟨(R u111 Z2420 111),(R Z6369 u104 104),(R u111 Z2420 111),(R u111 Z2420 111)⟩,⟨Z3274,Z7476,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R Z1036 u68 68),Z4640,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1626,(R Z5399 u56 56),Z1626,Z1626⟩,⟨(R u116 Z2695 116),(R (R Z6781 u4 4) u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u10 Z483 10),Z3787,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u85 Z1190 85),(R Z4815 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z1957 u104 104),(R (R Z5958 u4 4) u68 68),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u116 Z2898 116),(R Z6945 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z713,Z4072,Z713,Z713⟩,⟨(R u91 Z1378 91),Z4989,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2269 108),Z6132,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3117 57),Z7161,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z828,Z4360,Z828,Z828⟩,⟨Z1516,Z5124,Z1516,Z1516⟩,⟨(R u111 (R u108 Z2462 108) 111),Z6494,(R u111 (R u108 Z2462 108) 111),(R u111 (R u108 Z2462 108) 111)⟩,⟨Z3373,(R Z7530 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z284,Z3632,Z284,Z284⟩,⟨Z1112,Z4708,Z1112,Z1112⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5504 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2740 101),(R (R Z6818 u4 4) u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3835,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1231,(R Z4857 u8 8),Z1231,Z1231⟩,⟨(R u57 Z2067 57),(R (R Z5986 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),Z6986,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z752,Z4140,Z752,Z752⟩,⟨(R u27 Z1395 27),Z5048,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6254,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨Z3172,Z7347,Z3172,Z3172⟩⟩,⟨⟨Z894,Z4432,Z894,Z894⟩,⟨Z1533,Z5159,Z1533,Z1533⟩,⟨(R Z2562 u52 52),(R Z6619 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3420,(R Z7677 u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z334,Z3691,Z334,Z334⟩,⟨Z1133,(R Z4758 u8 8),Z1133,Z1133⟩,⟨(R u35 Z1772 35),(R Z5639 u56 56),(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨Z2794,(R (R Z6846 u4 4) u68 68),Z2794,Z2794⟩⟩,⟨⟨(R Z669 u69 69),Z3875,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1247,(R Z4886 u8 8),Z1247,Z1247⟩,⟨(R Z2138 u44 44),(R (R Z6019 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2955 57),Z7057,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z777,Z4212,Z777,Z777⟩,⟨(R u91 Z1427 91),Z5079,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2355 u38 38),Z6312,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3207 u128 128),(R Z7403 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z929,Z4508,Z929,Z929⟩,⟨Z1549,Z5184,Z1549,Z1549⟩,⟨(R u116 Z2583 116),(R (R Z6716 u4 4) u68 68),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3470,(R Z7815 u104 104),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,Z4528,Z934,Z934⟩,⟨(R u27 Z1554 27),Z5192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2592,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2592,Z2592⟩⟩,⟨⟨(R Z350 u69 69),Z3708,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1138,(R Z4763 u8 8),Z1138,Z1138⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5671,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨Z2802,(R (R (R (R Z6862 u4 4) u68 68) u104 104) u128 128),Z2802,Z2802⟩⟩,⟨⟨Z674,Z3881,Z674,Z674⟩,⟨Z1252,(R (R Z4899 u8 8) u56 56),Z1252,Z1252⟩,⟨(R u108 Z2155 108),(R (R (R Z6026 u4 4) u68 68) u128 128),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2976 121),Z7071,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z787,Z4244,Z787,Z787⟩,⟨(R Z1469 u21 21),Z5086,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2375,Z6325,Z2375,Z2375⟩,⟨Z3213,Z7434,Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨(R (R Z1012 u4 4) u52 52),Z4592,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u91 Z1596 91),Z5304,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2684 116),(R (R Z6764 u4 4) u68 68),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3749,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1175 85),(R Z4799 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1896 101),Z5829,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2843,Z6921,Z2843,Z2843⟩⟩,⟨⟨(R u10 Z690 10),(R Z4024 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1344,Z4935,Z1344,Z1344⟩,⟨(R u108 Z2258 108),Z6105,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3052,Z7122,Z3052,Z3052⟩⟩,⟨⟨Z816,Z4308,Z816,Z816⟩,⟨Z1504,Z5112,Z1504,Z1504⟩,⟨(R u111 Z2430 111),(R Z6398 u128 128),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3286 u56 56),(R Z7504 u104 104),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4664,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1640,Z5433,Z1640,Z1640⟩,⟨Z2700,(R (R Z6790 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z529 27),Z3811,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1202,(R (R Z4834 u8 8) u56 56),Z1202,Z1202⟩,⟨(R u37 (R u35 Z1970 35) 37),(R (R Z5969 u4 4) u68 68),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2925 57),Z6953,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4096,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1383 91),Z4996,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2274 108),Z6146,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3137 121),(R Z7299 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z852 u21 21),Z4384,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1521,Z5130,Z1521,Z1521⟩,⟨(R u57 Z2503 57),Z6512,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3382,Z7555,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3641,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1122 85),Z4728,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1733 u33 33) u38 38),Z5550,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨Z2758,(R (R Z6827 u4 4) u68 68),Z2758,Z2758⟩⟩,⟨⟨Z639,Z3858,Z639,Z639⟩,⟨Z1236,(R Z4867 u8 8),Z1236,Z1236⟩,⟨(R u121 Z2100 121),(R (R Z5992 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2944 121),(R Z7000 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z758,Z4160,Z758,Z758⟩,⟨(R u27 Z1400 27),Z5060,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,Z6269,Z2329,Z2329⟩,⟨Z3181,Z7360,Z3181,Z3181⟩⟩,⟨⟨Z904,Z4452,Z904,Z904⟩,⟨Z1538,Z5172,Z1538,Z1538⟩,⟨(R u116 Z2568 116),(R (R Z6627 u104 104) u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3437,(R Z7745 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3510,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u27 Z945 27),Z4544,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1564 27),Z5209,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2616 u52 52),(R (R (R Z6730 u4 4) u68 68) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z387,Z3718,Z387,Z387⟩,⟨Z1147,(R Z4767 u8 8),Z1147,Z1147⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5696,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2806,(R (R Z6881 u4 4) u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u10 Z678 10),Z3891,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4908,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z6042,Z2170,Z2170⟩,⟨(R u121 Z2980 121),Z7083,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4260,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1476,Z5093,Z1476,Z1476⟩,⟨Z2379,(R Z6346 u128 128),Z2379,Z2379⟩,⟨(R u111 Z3257 111),Z7450,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3570,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1016,(R Z4608 u56 56),Z1016,Z1016⟩,⟨Z1608,Z5333,Z1608,Z1608⟩,⟨(R u116 Z2688 116),(R (R Z6769 u4 4) u68 68),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u10 Z471 10),Z3775,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1180,(R Z4803 u8 8),Z1180,Z1180⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z5874 u4 4) u68 68),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2855,(R Z6931 u128 128),Z2855,Z2855⟩⟩,⟨⟨Z700,(R Z4040 u8 8),Z700,Z700⟩,⟨Z1355,Z4947,Z1355,Z1355⟩,⟨(R u108 Z2262 108),Z6116,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7134,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z820,Z4324,Z820,Z820⟩,⟨Z1508,Z5116,Z1508,Z1508⟩,⟨(R u111 Z2434 111),Z6456,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3321,Z7512,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3604,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1095,(R Z4680 u56 56),Z1095,Z1095⟩,⟨Z1649,(R Z5460 u56 56),Z1649,Z1649⟩,⟨(R u37 Z2712 37),(R (R Z6795 u4 4) u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3817,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1223 u56 56),(R Z4842 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u111 (R u101 Z1999 101) 111),(R (R Z5974 u4 4) u68 68),(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,⟨(R u121 Z2931 121),Z6971,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z726,Z4112,Z726,Z726⟩,⟨(R u91 Z1388 91),Z5020,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2284 37),(R Z6168 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3144 121),(R Z7312 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4404,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1525,Z5135,Z1525,Z1525⟩,⟨Z2547,Z6562,Z2547,Z2547⟩,⟨Z3388,Z7640,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3663,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1126 85),(R Z4751 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1755,Z5587,Z1755,Z1755⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6833 u4 4) u68 68),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z647,Z3862,Z647,Z647⟩,⟨Z1240,(R Z4874 u8 8),Z1240,Z1240⟩,⟨Z2117,(R (R (R Z6000 u4 4) u68 68) u104 104),Z2117,Z2117⟩,⟨(R u57 Z2948 57),Z7024,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u111 Z763 111),(R Z4176 u56 56),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u27 Z1404 27),Z5068,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2342,(R Z6289 u128 128),Z2342,Z2342⟩,⟨Z3194,(R Z7375 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z908,Z4468,Z908,Z908⟩,⟨Z1542,Z5176,Z1542,Z1542⟩,⟨Z2574,(R Z6669 u128 128),Z2574,Z2574⟩,⟨Z3446,(R Z7758 u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4560,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1572 27),Z5241,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2674 116),(R (R Z6736 u4 4) u68 68),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z403 u104 104),Z3724,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1156,(R Z4778 u8 8),Z1156,Z1156⟩,⟨(R u37 Z1885 37),(R Z5749 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2829 u56 56),Z6891,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 Z682 10),(R Z3988 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4916,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),Z6062,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7092,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z804,Z4276,Z804,Z804⟩,⟨(R u85 Z1487 85),Z5100,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u111 Z2414 111),Z6361,(R u111 Z2414 111),(R u111 Z2414 111)⟩,⟨Z3268,(R Z7465 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1028 116),Z4624,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1620,Z5360,Z1620,Z1620⟩,⟨(R u116 Z2692 116),(R (R Z6777 u4 4) u68 68),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u10 Z480 10),Z3783,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1187 85),(R (R Z4809 u8 8) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1939 101),(R (R Z5955 u4 4) u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u116 Z2886 116),(R Z6938 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z707,Z4060,Z707,Z707⟩,⟨(R u27 Z1363 27),Z4983,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2266 108),Z6126,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3106 57),(R Z7150 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z825,Z4344,Z825,Z825⟩,⟨Z1512,Z5121,Z1512,Z1512⟩,⟨Z2451,Z6484,Z2451,Z2451⟩,⟨Z3339,Z7525,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3616,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1109,(R Z4696 u56 56),Z1109,Z1109⟩,⟨(R Z1656 u128 128),Z5474,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u101 Z2734 101),(R (R Z6803 u4 4) u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3824,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4853 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z5982 u4 4) u68 68),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2935 121),Z6979,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z747 u47 47),Z4128,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1392 91),(R Z5038 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),Z6245,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3160,Z7340,Z3160,Z3160⟩⟩,⟨⟨Z887,Z4420,Z887,Z887⟩,⟨Z1529,Z5146,Z1529,Z1529⟩,⟨Z2559,(R Z6606 u104 104),Z2559,Z2559⟩,⟨Z3415,(R Z7661 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3670,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1130 85),(R Z4755 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1761,Z5595,Z1761,Z1761⟩,⟨Z2781,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z665 u69 69),Z3868,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1244,(R Z4883 u8 8),Z1244,Z1244⟩,⟨(R u10 Z2135 10),(R (R Z6008 u4 4) u68 68),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2952 57),(R Z7035 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u111 Z768 111),Z4192,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u91 Z1424 91),Z5074,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2351 u38 38),Z6305,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3204,Z7399,Z3204,Z3204⟩⟩,⟨⟨Z922,Z4488,Z922,Z922⟩,⟨Z1546,Z5180,Z1546,Z1546⟩,⟨(R u116 Z2580 116),(R Z6712 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3462,(R Z7805 u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z4576 u56 56),Z989,Z989⟩,⟨(R u91 Z1586 91),Z5276,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2679 116),(R (R Z6742 u4 4) u68 68),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3743,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1168,(R Z4791 u8 8),Z1168,Z1168⟩,⟨(R u101 Z1891 101),Z5782,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,(R Z6900 u128 128),Z2837,Z2837⟩⟩,⟨⟨Z686,(R Z4004 u8 8),Z686,Z686⟩,⟨(R u10 Z1319 10),Z4925,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2254 108),(R Z6072 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7112,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z812,Z4292,Z812,Z812⟩,⟨Z1500,Z5107,Z1500,Z1500⟩,⟨(R u111 Z2424 111),(R Z6370 u104 104),(R u111 Z2424 111),(R u111 Z2424 111)⟩,⟨Z3276,(R Z7487 u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1070 85),Z4644,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1627,Z5406,Z1627,Z1627⟩,⟨(R u116 Z2696 116),(R (R Z6782 u4 4) u68 68),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u10 Z484 10),Z3789,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1193,(R Z4824 u8 8),Z1193,Z1193⟩,⟨Z1958,(R (R Z5960 u4 4) u68 68),Z1958,Z1958⟩,⟨(R (R Z2909 u104 104) u128 128),Z6947,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z717,Z4076,Z717,Z717⟩,⟨(R u91 Z1379 91),Z4992,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2270 108),(R Z6137 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3118 57),(R Z7162 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z829,Z4364,Z829,Z829⟩,⟨Z1517,Z5125,Z1517,Z1517⟩,⟨(R u111 Z2465 111),Z6495,(R u111 Z2465 111),(R u111 Z2465 111)⟩,⟨Z3375,(R Z7540 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z286,Z3633,Z286,Z286⟩,⟨Z1113,(R Z4712 u56 56),Z1113,Z1113⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5509,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6819 u4 4) u68 68),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,⟨Z1232,(R Z4858 u8 8),Z1232,Z1232⟩,⟨(R u57 Z2070 57),(R (R Z5988 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2940 121),Z6990,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z753,Z4144,Z753,Z753⟩,⟨(R u27 Z1396 27),Z5049,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6256,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨Z3173,Z7351,Z3173,Z3173⟩⟩,⟨⟨Z896,Z4436,Z896,Z896⟩,⟨Z1534,(R Z5161 u56 56),Z1534,Z1534⟩,⟨(R Z2563 u52 52),(R Z6622 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3432,Z7691,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z336,Z3692,Z336,Z336⟩,⟨Z1134,(R Z4759 u8 8),Z1134,Z1134⟩,⟨(R u35 Z1773 35),Z5641,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2795,(R (R (R Z6847 u4 4) u68 68) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z670 u69 69),Z3876,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1248,(R Z4887 u8 8),Z1248,Z1248⟩,⟨(R u108 Z2144 108),(R (R Z6020 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2956 57),Z7058,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z778,Z4220,Z778,Z778⟩,⟨(R u91 Z1428 91),Z5081,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R Z6317 u104 104),Z2367,Z2367⟩,⟨(R Z3208 u128 128),Z7405,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z930,Z4512,Z930,Z930⟩,⟨Z1550,Z5185,Z1550,Z1550⟩,⟨Z2584,(R (R Z6717 u4 4) u68 68),Z2584,Z2584⟩,⟨Z3472,(R (R Z7816 u104 104) u128 128),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,Z4532,Z935,Z935⟩,⟨(R u27 Z1558 27),Z5195,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,(R (R Z6725 u4 4) u68 68),Z2594,Z2594⟩⟩,⟨⟨(R Z352 u69 69),Z3713,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1139,(R (R Z4764 u8 8) u56 56),Z1139,Z1139⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5690,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2803,(R (R Z6871 u4 4) u68 68),Z2803,Z2803⟩⟩,⟨⟨Z675,Z3883,Z675,Z675⟩,⟨Z1253,(R Z4901 u8 8),Z1253,Z1253⟩,⟨(R u108 Z2157 108),(R (R (R Z6028 u4 4) u68 68) u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2977 121),Z7072,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z790,Z4248,Z790,Z790⟩,⟨Z1470,Z5089,Z1470,Z1470⟩,⟨Z2376,Z6326,Z2376,Z2376⟩,⟨Z3233,Z7438,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3564,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4596,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u91 Z1597 91),Z5305,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2685 116),(R (R Z6765 u4 4) u68 68),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3756,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1176 85),(R Z4800 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1898 101),(R Z5848 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2850,Z6922,Z2850,Z2850⟩⟩,⟨⟨Z691,(R Z4028 u8 8),Z691,Z691⟩,⟨Z1348,Z4939,Z1348,Z1348⟩,⟨(R u108 Z2259 108),Z6109,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7126,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z817,Z4312,Z817,Z817⟩,⟨Z1505,Z5113,Z1505,Z1505⟩,⟨(R u111 Z2431 111),(R Z6400 u128 128),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨(R Z3288 u56 56),Z7506,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3599,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4668,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1643,(R Z5439 u56 56),Z1643,Z1643⟩,⟨(R u37 Z2703 37),(R (R Z6791 u4 4) u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3813,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1203,(R Z4835 u8 8),Z1203,Z1203⟩,⟨(R u37 (R u35 Z1971 35) 37),(R (R Z5970 u4 4) u68 68),(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u57 Z2926 57),Z6956,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4100,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1384 91),Z4997,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2275 108),Z6162,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3138 121),Z7301,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4388,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1522,Z5131,Z1522,Z1522⟩,⟨(R u121 Z2516 121),Z6525,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3384,(R Z7556 u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3642,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1123 85),Z4732,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z1734 u33 33) u38 38),Z5567,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨Z2760,(R (R (R Z6828 u4 4) u68 68) u128 128),Z2760,Z2760⟩⟩,⟨⟨Z640,Z3859,Z640,Z640⟩,⟨Z1237,(R Z4869 u8 8),Z1237,Z1237⟩,⟨(R u121 Z2106 121),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),(R Z7010 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u111 Z759 111),Z4164,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u27 Z1401 27),Z5061,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,Z6270,Z2332,Z2332⟩,⟨Z3183,(R Z7361 u128 128),Z3183,Z3183⟩⟩,⟨⟨Z905,(R Z4456 u56 56),Z905,Z905⟩,⟨Z1539,Z5173,Z1539,Z1539⟩,⟨(R u116 Z2570 116),(R (R Z6628 u104 104) u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3441,(R (R Z7747 u104 104) u128 128),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z4548,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1565 27),Z5235,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2621 116),(R (R Z6732 u4 4) u68 68),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z393,Z3719,Z393,Z393⟩,⟨Z1148,(R Z4768 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1879 37),(R Z5703 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2819,(R (R (R Z6882 u4 4) u68 68) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z679,(R Z3976 u8 8),Z679,Z679⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4909,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6046,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨(R u121 Z2981 121),Z7085,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4264,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1481 85),Z5095,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2380,Z6353,Z2380,Z2380⟩,⟨(R Z3259 u128 128),Z7451,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3572,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u116 Z1019 116),Z4612,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1615,Z5340,Z1615,Z1615⟩,⟨(R u116 Z2689 116),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u10 Z472 10),Z3776,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1182,(R Z4804 u8 8),Z1182,Z1182⟩,⟨(R u101 Z1936 101),Z5910,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2856,Z6932,Z2856,Z2856⟩⟩,⟨⟨Z701,(R Z4044 u8 8),Z701,Z701⟩,⟨(R Z1356 u74 74),Z4949,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2263 108),Z6121,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7136 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z821,Z4328,Z821,Z821⟩,⟨Z1509,Z5117,Z1509,Z1509⟩,⟨Z2435,(R Z6461 u104 104),Z2435,Z2435⟩,⟨Z3322,Z7519,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3613,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1106,Z4684,Z1106,Z1106⟩,⟨Z1653,Z5462,Z1653,Z1653⟩,⟨(R u37 Z2714 37),(R (R Z6796 u4 4) u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z565,Z3818,Z565,Z565⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4843 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2000 101),(R (R Z5975 u4 4) u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2932 121),Z6972,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z729,Z4116,Z729,Z729⟩,⟨(R u91 Z1389 91),Z5021,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z6233,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3150 121),Z7318,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4408 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1526,Z5136,Z1526,Z1526⟩,⟨Z2548,(R Z6566 u128 128),Z2548,Z2548⟩,⟨Z3390,(R Z7644 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z300,Z3665,Z300,Z300⟩,⟨(R u85 Z1127 85),(R Z4752 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1758,Z5591,Z1758,Z1758⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6836 u4 4) u68 68),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z650,Z3863,Z650,Z650⟩,⟨Z1241,(R Z4876 u8 8),Z1241,Z1241⟩,⟨Z2122,(R (R Z6005 u4 4) u68 68),Z2122,Z2122⟩,⟨(R u57 Z2949 57),Z7025,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z764,Z4180,Z764,Z764⟩,⟨(R u91 Z1421 91),Z5070,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2345,Z6293,Z2345,Z2345⟩,⟨Z3201,(R (R Z7376 u104 104) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z909,Z4472,Z909,Z909⟩,⟨Z1543,Z5177,Z1543,Z1543⟩,⟨Z2577,(R Z6670 u128 128),Z2577,Z2577⟩,⟨Z3449,Z7766,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4564,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1580 91),Z5242,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2675 116),(R (R Z6737 u4 4) u68 68),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z3735,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨Z1157,(R Z4781 u8 8),Z1157,Z1157⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5760,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R Z2830 u56 56),(R Z6893 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 Z683 10),(R Z3992 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4918,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2251 108),Z6064,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7093,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z806,Z4280,Z806,Z806⟩,⟨(R u85 Z1488 85),Z5101,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u111 Z2416 111),Z6362,(R u111 Z2416 111),(R u111 Z2416 111)⟩,⟨Z3270,(R Z7466 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1030 116),Z4628,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1621,Z5381,Z1621,Z1621⟩,⟨(R u116 Z2693 116),(R (R (R Z6778 u4 4) u68 68) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u10 Z481 10),Z3784,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1188 85),(R Z4810 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1940 101),(R (R Z5956 u4 4) u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2889,Z6940,Z2889,Z2889⟩⟩,⟨⟨Z711,Z4064,Z711,Z711⟩,⟨(R u27 Z1364 27),Z4985,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2267 108),Z6128,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3111 57),(R (R Z7151 u104 104) u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z826,Z4348,Z826,Z826⟩,⟨Z1513,Z5122,Z1513,Z1513⟩,⟨Z2455,(R Z6489 u128 128),Z2455,Z2455⟩,⟨Z3341,Z7528,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3619,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1110,Z4700,Z1110,Z1110⟩,⟨(R Z1657 u128 128),Z5479,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6804 u4 4) u68 68),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u108 Z598 108),Z3830,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1229,(R (R Z4855 u8 8) u56 56),Z1229,Z1229⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5984 u4 4) u68 68),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2937 121),Z6980,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z749 u47 47),Z4132,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1393 91),Z5039,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),Z6248,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3167,Z7341,Z3167,Z3167⟩⟩,⟨⟨Z890,Z4424,Z890,Z890⟩,⟨Z1530,Z5156,Z1530,Z1530⟩,⟨Z2560,(R Z6608 u104 104),Z2560,Z2560⟩,⟨Z3417,(R Z7664 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z331,Z3689,Z331,Z331⟩,⟨(R u85 Z1131 85),(R Z4756 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1762,Z5596,Z1762,Z1762⟩,⟨Z2790,(R (R Z6842 u4 4) u68 68),Z2790,Z2790⟩⟩,⟨⟨(R Z666 u69 69),Z3873,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1245,(R Z4884 u8 8),Z1245,Z1245⟩,⟨(R u10 Z2136 10),(R (R Z6017 u4 4) u68 68),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 Z2953 57),(R Z7036 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u111 Z770 111),Z4204,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u91 Z1425 91),Z5075,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2353 u38 38),Z6306,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3205 u128 128),Z7400,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z924,(R Z4500 u56 56),Z924,Z924⟩,⟨Z1547,Z5181,Z1547,Z1547⟩,⟨(R u116 Z2581 116),(R (R Z6713 u4 4) u68 68),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3463,(R Z7806 u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z4580,Z990,Z990⟩,⟨(R u91 Z1590 91),Z5293,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2680 116),(R (R Z6745 u4 4) u68 68),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3745,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1169 u21 21),(R Z4792 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1892 101),(R Z5785 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,Z6917,Z2839,Z2839⟩⟩,⟨⟨Z687,(R Z4008 u8 8),Z687,Z687⟩,⟨(R u10 Z1321 10),Z4930,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2255 108),Z6080,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7115,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z813,Z4296,Z813,Z813⟩,⟨Z1501,Z5108,Z1501,Z1501⟩,⟨(R u111 Z2427 111),(R Z6372 u104 104),(R u111 Z2427 111),(R u111 Z2427 111)⟩,⟨Z3277,(R Z7488 u128 128),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1072 85),Z4652,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1629,Z5409,Z1629,Z1629⟩,⟨(R u116 Z2697 116),(R (R Z6783 u4 4) u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u10 Z485 10),Z3791,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1194,(R Z4827 u8 8),Z1194,Z1194⟩,⟨(R u37 (R u35 Z1959 35) 37),(R (R Z5965 u4 4) u68 68),(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨(R u57 Z2916 57),Z6948,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4080,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1380 91),Z4993,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2271 108),(R Z6138 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3124 57),Z7293,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z830,Z4368,Z830,Z830⟩,⟨Z1518,Z5127,Z1518,Z1518⟩,⟨(R u111 (R u108 Z2468 108) 111),Z6496,(R u111 (R u108 Z2468 108) 111),(R u111 (R u108 Z2468 108) 111)⟩,⟨Z3376,(R Z7543 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z287,Z3635,Z287,Z287⟩,⟨Z1114,(R Z4716 u56 56),Z1114,Z1114⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5516,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z621,Z3840,Z621,Z621⟩,⟨Z1233,(R Z4861 u8 8),Z1233,Z1233⟩,⟨(R u57 Z2076 57),(R (R Z5989 u4 4) u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2941 121),Z6995,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 Z754 111),Z4148,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u27 Z1397 27),Z5057,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u111 (R u101 Z2317 101) 111),(R Z6261 u104 104),(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨Z3174,(R Z7354 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z898,Z4440,Z898,Z898⟩,⟨Z1535,Z5162,Z1535,Z1535⟩,⟨(R Z2564 u52 52),(R Z6624 u104 104),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3433,Z7695,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3694,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1135,(R Z4760 u8 8),Z1135,Z1135⟩,⟨(R u35 Z1775 35),Z5644,(R u35 Z1775 35),(R u35 Z1775 35)⟩,⟨Z2797,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z671,Z3877,Z671,Z671⟩,⟨Z1249,(R Z4888 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2145 108),(R (R Z6021 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2973 121),(R Z7060 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z780,Z4228,Z780,Z780⟩,⟨Z1446,Z5082,Z1446,Z1446⟩,⟨Z2368,(R Z6318 u104 104),Z2368,Z2368⟩,⟨Z3209,(R Z7410 u128 128),Z3209,Z3209⟩⟩,⟨⟨Z931,Z4516,Z931,Z931⟩,⟨Z1551,(R Z5188 u56 56),Z1551,Z1551⟩,⟨Z2585,(R (R Z6719 u4 4) u68 68),Z2585,Z2585⟩,⟨Z3475,(R (R Z7817 u104 104) u128 128),Z3475,Z3475⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41114 ok41114)
