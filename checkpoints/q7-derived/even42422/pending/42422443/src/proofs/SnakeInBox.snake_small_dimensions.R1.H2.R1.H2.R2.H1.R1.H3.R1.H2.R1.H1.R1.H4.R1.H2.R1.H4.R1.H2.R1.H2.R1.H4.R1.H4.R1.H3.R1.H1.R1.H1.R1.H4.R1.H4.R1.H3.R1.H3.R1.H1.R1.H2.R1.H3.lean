import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s13103 : Store4 := (node (node (node (node (node (lf 286727) (lf 11879702695) (lf 15101305041) (lf 1135014320024813612)) (node (lf 14295474329) (lf 4362543145) (lf 8121131109) (lf 138551887888496)) (node (lf 14832345243) (lf 8523341855) (lf 3514795) (lf 13959790604)) (node (lf 8412526040113556504708) (lf 14430150867) (lf 3506553) (lf 8412526040113556504708))) (node (node (lf 11074117765) (lf 97318524526737) (lf 15906676933) (lf 1026927929907249210)) (node (lf 14429659287) (lf 105016045559963) (lf 974951) (lf 114361223086112)) (node (lf 122606352326807) (lf 12953575613) (lf 3522841) (lf 1062963871604375578)) (node (lf 10920724719606218145800) (lf 14430052505) (lf 107213927612460) (lf 10920724719606218145800))) (node (node (lf 7379454317793297612932) (lf 1532083) (lf 1941613) (lf 117660831318102)) (node (lf 12416393353) (lf 68723839311917) (lf 2072701) (lf 1112518865097424988)) (node (lf 106113677893777) (lf 21743960133) (lf 3309885) (lf 8707709969688055742500)) (node (lf 12483657890) (lf 16846119067) (lf 878300893584719896) (lf 12483657890))) (node (node (lf 114909770817677) (lf 93696104730989123072213014) (lf 2080942) (lf 1144008873016803372)) (node (lf 18143888236557) (lf 139101174472877) (lf 9335178535360133824700) (lf 990906276358357000)) (node (lf 29140078370853) (lf 15906513101) (lf 3375457) (lf 14899707964)) (node (lf 12684992677) (lf 1144037465621479638) (lf 1135014318951071772) (lf 12684992677)))) (node (node (node (lf 1597573) (lf 1564847) (lf 1843361) (lf 1135014320159031342)) (node (lf 810733705035399300) (lf 8120639529) (lf 8389566549) (lf 1112518859460280328)) (node (lf 14832378013) (lf 17114341567) (lf 3227913) (lf 990906276626792460)) (node (lf 6912598055) (lf 1745107) (lf 3391869) (lf 6912598055))) (node (node (lf 73735) (lf 106114751766697) (lf 1892455) (lf 1026927930309902400)) (node (lf 14429708439) (lf 9224227824150620029082) (lf 2023639) (lf 1112518861070893088)) (node (lf 999903581619609750) (lf 106115557105825) (lf 3309861) (lf 8707601881097975398432)) (node (lf 11342766217) (lf 15101141145) (lf 107215269789760) (lf 11342766217))) (node (node (lf 17985404941) (lf 11363716799950966136882) (lf 68726792429613) (lf 125357412712548)) (node (lf 12416458905) (lf 68723570745373) (lf 14020088513050675216444) (lf 936833394015420424)) (node (lf 123708011454609) (lf 1646789) (lf 3547567) (lf 129753378816036)) (node (lf 26941055082509) (lf 68725987057693) (lf 1135014318682636312) (lf 26941055082509))) (node (node (lf 114910844690577) (lf 2023609) (lf 958547) (lf 139647641436280)) (node (lf 51129237069837) (lf 139100905971869) (lf 2089183) (lf 6936669403027247153164)) (node (lf 10773348923201055662114) (lf 13758931085) (lf 3408231) (lf 14765654108)) (node (lf 15906349229) (lf 193520556802080) (lf 107212987826206) (lf 15906349229)))) (node (node (node (lf 1335443) (lf 62125695688745) (lf 15369789603) (lf 1008913530995081268)) (node (lf 954862087519223940) (lf 12416622745) (lf 16980549861) (lf 12013633548)) (node (lf 14832607389) (lf 12819226783) (lf 3244301) (lf 8707583863400931000346)) (node (lf 11745419427) (lf 2007253) (lf 3383707) (lf 11745419427))) (node (node (lf 1122313) (lf 7084346957107568115856) (lf 15504023753) (lf 117661167542358)) (node (lf 31338296188937) (lf 68723839311931) (lf 2056315) (lf 2023632)) (node (lf 53328528793625) (lf 12953526433) (lf 3359023) (lf 13959954464)) (node (lf 11342749833) (lf 14967087323) (lf 123158389719136) (lf 11342749833))) (node (node (lf 774704907479523460) (lf 12416622757) (lf 138554371768524) (lf 138551552344176)) (node (lf 1270046982769180699) (lf 106115557187757) (lf 139105067049149) (lf 8707583853505326350344)) (node (lf 8265006124671624741008) (lf 14027399305) (lf 3293509) (lf 103365904662576)) (node (lf 59926672416781) (lf 139103322218653) (lf 878300893853155356) (lf 59926672416781))) (node (node (lf 936845490254913676) (lf 1564839) (lf 2007219) (lf 9297969755648862617644)) (node (lf 51131384602653) (lf 4362592303) (lf 17114833089) (lf 6936696424625011425292)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 3457393) (lf 15839510636)) (node (lf 130304007577765) (lf 15101321425) (lf 1135014319756378152) (lf 130304007577765)))) (node (node (node (lf 9463472261) (lf 62126769446957) (lf 13134604257418382426148) (lf 1135014320561684532)) (node (lf 5838725143) (lf 864792845361676440) (lf 16443547829) (lf 135804585345036)) (node (lf 10551816850933027127318) (lf 11806208975238779568176) (lf 3162383) (lf 103364428267546)) (node (lf 1384489) (lf 1108007568553951382) (lf 107212585435160) (lf 1384489))) (node (node (lf 92919001391241) (lf 864788446778294416) (lf 15436906696) (lf 13423370352)) (node (lf 10268893321) (lf 68723570860061) (lf 17114833147) (lf 129756332187756)) (node (lf 53330676293657) (lf 1728707) (lf 3522871) (lf 8707854082677108604960)) (node (lf 6789194545579406164104) (lf 14967070931) (lf 13087408248) (lf 6789194545579406164104))) (node (node (lf 148437157003270) (lf 9002857885867424759972) (lf 17114652847) (lf 837764098355052588)) (node (lf 981871590655615122) (lf 106115557138605) (lf 16980484285) (lf 8117306057544056471560)) (node (lf 15235063971) (lf 1794243) (lf 3490135) (lf 129754184122416)) (node (lf 11879686309) (lf 9298167940976811344028) (lf 1008913529384468508) (lf 11879686309))) (node (node (lf 1269907) (lf 9076653869361316282518) (lf 1728691) (lf 7084387492795500675124)) (node (lf 88521223397517) (lf 4228341791) (lf 17047716032) (lf 103363488743436)) (node (lf 6641602578041397330052) (lf 1008921229187940496) (lf 3408249) (lf 6641602578041397330052)) (node (lf 130304812884109) (lf 123710025113761) (lf 109964250415148) (lf 130304812884109))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 123709890896033) (lf 109964250431534)) (node (lf 12147957893) (lf 4362543129) (lf 8121131093) (lf 135803645788168)) (node (lf 103914386186381) (lf 12953575611) (lf 3547567) (lf 120955675049996)) (node (lf 8412526040113757855876) (lf 8043744303020015894674) (lf 3539321) (lf 8412526040113757855876))) (node (node (lf 1351813) (lf 106114751783081) (lf 15906676901) (lf 107214866874426)) (node (lf 10671546515) (lf 12685107355) (lf 974935) (lf 1112510064977739808)) (node (lf 122608365609119) (lf 12953575601) (lf 3162395) (lf 8707854079378573721626)) (node (lf 92919941079177) (lf 15101239497) (lf 107214061830190) (lf 92919941079177))) (node (node (lf 7379454317793767399558) (lf 1466531) (lf 68727060930661) (lf 1135024766928781398)) (node (lf 1253513) (lf 68723839311901) (lf 68726792364093) (lf 135805525540972)) (node (lf 123705863938193) (lf 21744091205) (lf 3350935) (lf 8707745998485074772004)) (node (lf 12483674274) (lf 1810525) (lf 109964250251288) (lf 12483674274))) (node (node (lf 114910844559501) (lf 1515699) (lf 202317723697200) (lf 13422952560)) (node (lf 33537319477275) (lf 139101174472861) (lf 1720444884832141374) (lf 1062963870396416008)) (node (lf 55528357437477) (lf 14027432077) (lf 3440993) (lf 129754989428796)) (node (lf 11611185293) (lf 1008928926708973726) (lf 878296495940796446) (lf 11611185293)))) (node (node (node (lf 1204359) (lf 1450033) (lf 15101206689) (lf 878304193998700596)) (node (lf 954848893111255172) (lf 8120639513) (lf 8389566517) (lf 1112477078286237708)) (node (lf 103914654638221) (lf 12819325103) (lf 3326217) (lf 1062963870664851468)) (node (lf 11342766243) (lf 14832804051) (lf 3416479) (lf 11342766243))) (node (node (lf 10134560903) (lf 97318390276241) (lf 1612353544697692198) (lf 107215269527616)) (node (lf 14429642887) (lf 1548349) (lf 206716307161204) (lf 12013928496)) (node (lf 1318945) (lf 12953559217) (lf 3375401) (lf 8707655924293503942688)) (node (lf 11879653541) (lf 123159665344664) (lf 13423370384) (lf 11879653541))) (node (node (lf 17985536013) (lf 11363716797751741530148) (lf 1639378441399468076) (lf 125357412778084)) (node (lf 12416393353) (lf 95509714830349899919622172) (lf 16980599021) (lf 8117261021547782684680)) (node (lf 7084274890716363292816) (lf 13490495625) (lf 3178821) (lf 1062963872275464228)) (node (lf 59926672416805) (lf 68725718556701) (lf 878294296783290396) (lf 59926672416805))) (node (node (lf 792721505079361672) (lf 1564851) (lf 1007699) (lf 109961632677916)) (node (lf 51131384569883) (lf 139100905906333) (lf 17114587327) (lf 84671790792716)) (node (lf 95119098552483) (lf 15906611405) (lf 3309933) (lf 1818832)) (node (lf 15906218125) (lf 23623114784) (lf 109964250382376) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 62126769446959) (lf 1035953273856082082) (lf 1026927929504596020)) (node (lf 954862087519273092) (lf 12953526441) (lf 16980549845) (lf 114361222922252)) (node (lf 8117414157133615939724) (lf 17114325167) (lf 3260685) (lf 90170288537626)) (node (lf 15503515811) (lf 1540295949585891350) (lf 3441023) (lf 15503515811))) (node (node (lf 145137145552902) (lf 864788446912544936) (lf 15504023721) (lf 123158725681248)) (node (lf 1261038684137005078) (lf 33539064504365) (lf 8523849851) (lf 15838576691)) (node (lf 53330676293663) (lf 12953460897) (lf 3391797) (lf 129753110380576)) (node (lf 12416589993) (lf 14832853203) (lf 125357412974692) (lf 12416589993))) (node (node (lf 918820095555379332) (lf 12685058213) (lf 138554371768492) (lf 138551552344184)) (node (lf 102815008792731) (lf 106115557187741) (lf 16980549869) (lf 6936714436824497684488)) (node (lf 8265006124671490523280) (lf 1646729) (lf 3342661) (lf 8707709976285125509168)) (node (lf 33538124849165) (lf 139103053717661) (lf 878304192388087836) (lf 33538124849165))) (node (node (lf 936845490254913672) (lf 2023615) (lf 2056439) (lf 7084387488397454164012)) (node (lf 51131384569869) (lf 4362592287) (lf 17114603713) (lf 8117288045344570212364)) (node (lf 99517145063557) (lf 123709085556881) (lf 3482023) (lf 1062970472298020956)) (node (lf 130304812916909) (lf 1843423) (lf 878300894926897196) (lf 130304812916909)))) (node (node (node (lf 1122437) (lf 62126769446953) (lf 15906676963) (lf 878307492936286266)) (node (lf 10268893331) (lf 11585104751533025091634) (lf 16443416757) (lf 806234503990509600)) (node (lf 88521357615255) (lf 11806208975238779502624) (lf 3211535) (lf 8117414153830718210074)) (node (lf 26940786663433) (lf 14430150857) (lf 107212853870620) (lf 26940786663433))) (node (node (lf 110512261177481) (lf 434227) (lf 15436906664) (lf 13423370360)) (node (lf 10805780617) (lf 35738221977645) (lf 16980598971) (lf 135804586000476)) (node (lf 106113677910173) (lf 1859779) (lf 3359035) (lf 6936768495413189017636)) (node (lf 12550791341) (lf 16846151899) (lf 138551552508028) (lf 12550791341))) (node (node (lf 88520417976457) (lf 516153) (lf 2080998) (lf 954857688666898476)) (node (lf 981886983818403986) (lf 106115557138589) (lf 16980353213) (lf 103363220307976)) (node (lf 1368227) (lf 14631403714) (lf 3195229) (lf 1062963873080770608)) (node (lf 12685025453) (lf 9298167940976811278492) (lf 1026927927893983260) (lf 12685025453))) (node (node (lf 1728659) (lf 4362543157) (lf 9224480056518695862450) (lf 9297996781644673400884)) (node (lf 103914654638235) (lf 8523341883) (lf 17047486656) (lf 8117414146134136815628)) (node (lf 8412526040113757855906) (lf 123159329734800) (lf 3424633) (lf 8412526040113757855906)) (node (lf 8707709976289488437388) (lf 15101321377) (lf 1026927928967725100) (lf 8707709976289488437388))))) (node (node (node (node (lf 1204357) (lf 1450159) (lf 1843409) (lf 1026927929101942830)) (node (lf 14295670937) (lf 8120705081) (lf 8121131061) (lf 990890333439754248)) (node (lf 10805813389) (lf 12953575599) (lf 3383707) (lf 14899314700)) (node (lf 3154452519) (lf 1744981) (lf 3187075) (lf 3154452519))) (node (node (lf 1613957) (lf 97318524493969) (lf 16443547813) (lf 1144021520219095098)) (node (lf 14429642899) (lf 138001394393243) (lf 2089207) (lf 135804585508896)) (node (lf 122606218076311) (lf 12953575585) (lf 3490077) (lf 90170691190816)) (node (lf 11342766245) (lf 15101239449) (lf 107214464483380) (lf 11342766245))) (node (node (lf 7379454317793767399556) (lf 1466515) (lf 62129722662957) (lf 1026943873429831776)) (node (lf 1515673) (lf 68723570810925) (lf 14020088513050675347548) (lf 936825697433911304)) (node (lf 123708011454621) (lf 7822338331541218279556) (lf 3440961) (lf 13959987236)) (node (lf 1417261) (lf 68725987057749) (lf 1026927927625547800) (lf 1417261))) (node (node (lf 114909770817673) (lf 1564857) (lf 24696987696) (lf 138551888052348)) (node (lf 51129505521691) (lf 103915996946589) (lf 210015244697662) (lf 8707854069482969071624)) (node (lf 55528894308389) (lf 14832738501) (lf 3514795) (lf 13960249412)) (node (lf 15906218149) (lf 1144037465621479582) (lf 109964250300446) (lf 15906218149)))) (node (node (node (lf 1335431) (lf 62125695688749) (lf 6913040483) (lf 878307492533633076)) (node (lf 954862087519273106) (lf 12953526453) (lf 7852564533) (lf 846775145632071692)) (node (lf 12684861581) (lf 12819325087) (lf 3178765) (lf 6936696432321592819738)) (node (lf 11745435815) (lf 1810645) (lf 3539325) (lf 11745435815))) (node (node (lf 11208302727) (lf 106114751766673) (lf 1892579) (lf 1135014321366990912)) (node (lf 7895918115861830975622) (lf 35738222026805) (lf 1693419988264583224) (lf 1112510066856788028)) (node (lf 18144022470681) (lf 12953559201) (lf 3424553) (lf 103364830920736)) (node (lf 101716168319113) (lf 123159665246360) (lf 116561319952468) (lf 101716168319113))) (node (node (lf 147337511141389) (lf 103916265447589) (lf 139104127590605) (lf 1135032463510175844)) (node (lf 1269787) (lf 95509714830349899516968988) (lf 16980599005) (lf 8707556831907562078216)) (node (lf 8264866511433774596240) (lf 1712329) (lf 3195205) (lf 999920074561912868)) (node (lf 33538393350157) (lf 1567320846489067548) (lf 878296495806578716) (lf 33538393350157))) (node (node (lf 936836693155217544) (lf 1466535) (lf 2023669) (lf 6862999537914772619308)) (node (lf 33537319477261) (lf 7084401006900703232156) (lf 17114587327) (lf 936833394283855884)) (node (lf 99517413531813) (lf 14832738445) (lf 3285391) (lf 15839395948)) (node (lf 103915728511141) (lf 15101321437) (lf 1026927928699289640) (lf 103915728511141)))) (node (node (node (lf 1597603) (lf 35737416605737) (lf 1876069) (lf 107214464221236)) (node (lf 2080579607) (lf 12953526425) (lf 16980549813) (lf 135803645820940)) (node (lf 1302559) (lf 17114325151) (lf 3293453) (lf 8707601877799440515098)) (node (lf 11745419399) (lf 14967038163) (lf 3506559) (lf 11745419399))) (node (node (lf 145138219294726) (lf 797232803100295312) (lf 15503794345) (lf 125357748936804)) (node (lf 1261038683667218440) (lf 68723570860085) (lf 8389615675) (lf 120960239165532)) (node (lf 53328528777241) (lf 7121298999747529801888) (lf 3506485) (lf 990906277968969760)) (node (lf 11879653513) (lf 16846135515) (lf 126456924602470) (lf 11879653513))) (node (node (lf 918828891648401540) (lf 16443220149) (lf 130307430383788) (lf 774704907478728732)) (node (lf 120409073901723) (lf 139101174472891) (lf 16980549853) (lf 90169080578056)) (node (lf 11208532131) (lf 1679555) (lf 3391829) (lf 13960085552)) (node (lf 59926403915789) (lf 9298167940976811344076) (lf 109964250284060) (lf 59926403915789))) (node (node (lf 7674638256168252833928) (lf 1368215) (lf 2056419) (lf 9297996777246626889772)) (node (lf 10478164998020239958042) (lf 8523358271) (lf 16980385985) (lf 8707601870102859120652)) (node (lf 125906229469349) (lf 123709085524113) (lf 3252619) (lf 1062971572614955100)) (node (lf 130304007577741) (lf 15101321377) (lf 878304193461829676) (lf 130304007577741)))) (node (node (node (lf 11074084997) (lf 97318524526761) (lf 15369789605) (lf 109964250529850)) (node (lf 10671562903) (lf 94905178124558541550665754) (lf 991351) (lf 1112479278651703328)) (node (lf 105014166282395) (lf 11806208975238511067168) (lf 3375385) (lf 13959905306)) (node (lf 26940786647049) (lf 14430150809) (lf 107212988088350) (lf 26940786647049))) (node (node (lf 6198790635083801870468) (lf 483379) (lf 15436677288) (lf 138551888470140)) (node (lf 12416458905) (lf 35738221977629) (lf 17114816699) (lf 1062970470351863900)) (node (lf 106113677910161) (lf 1613893) (lf 3506491) (lf 8707655926492527198244)) (node (lf 11678351522) (lf 14967070875) (lf 139651064135806) (lf 11678351522))) (node (node (lf 114908697043081) (lf 466983) (lf 17047535790) (lf 1008900884195442732)) (node (lf 981886983952621714) (lf 139101174472885) (lf 139104664395965) (lf 13959757832)) (node (lf 1859747) (lf 14027432133) (lf 3277149) (lf 13960183868)) (node (lf 11879686285) (lf 9298167940976408625308) (lf 107212853608476) (lf 11879686285))) (node (node (lf 14161240211) (lf 3825639449) (lf 2007157) (lf 9298023803242437673012)) (node (lf 10537361549) (lf 4228243487) (lf 16913268928) (lf 107761535320076)) (node (lf 8412490009117514285188) (lf 123159329702032) (lf 3449251) (lf 8412490009117514285188)) (node (lf 1433647) (lf 15101305041) (lf 107213927350316) (lf 1433647))))) (node (node (node (node (lf 1335429) (lf 1433767) (lf 15101206689) (lf 107214061568046)) (node (lf 14295670941) (lf 3825541145) (lf 8389566565) (lf 1112510063367127048)) (node (lf 12684894365) (lf 12953575583) (lf 3211529) (lf 129751768203276)) (node (lf 6912548903) (lf 1531287651155091538) (lf 3219847) (lf 6912548903))) (node (node (lf 1105927) (lf 106114751783057) (lf 9003074083391570215076) (lf 109964250579008)) (node (lf 10671546503) (lf 16845856923) (lf 2023655) (lf 1062947929088426016)) (node (lf 855771900802187414) (lf 106115557171361) (lf 3490079) (lf 8117306070738196004896)) (node (lf 11879653543) (lf 14295834777) (lf 107214867136570) (lf 11879653543))) (node (node (lf 1155085) (lf 93091568025198314593337380) (lf 68727060930605) (lf 1135030264486920288)) (node (lf 10805780617) (lf 68723570810909) (lf 14020088513050675347516) (lf 6051225685288554807304)) (node (lf 106113677861009) (lf 14027399365) (lf 3522881) (lf 14899511332)) (node (lf 33538393350181) (lf 53332555767837) (lf 107212585173016) (lf 33538393350181))) (node (node (lf 114910844559497) (lf 1515671) (lf 1007733) (lf 123154966970464)) (node (lf 33537051025421) (lf 139100905971885) (lf 2089211) (lf 5903651734897633214476)) (node (lf 55528894341157) (lf 15906480325) (lf 3391845) (lf 14899773508)) (node (lf 12684992653) (lf 1144037465621446814) (lf 1026927928028200990) (lf 12684992653)))) (node (node (node (lf 1597575) (lf 35737416622121) (lf 15504023779) (lf 109964250480692)) (node (lf 954862087250788484) (lf 12416622761) (lf 7852433461) (lf 1112492471449255948)) (node (lf 14832345229) (lf 17114325179) (lf 3195149) (lf 8117288053041151606810)) (node (lf 15503532199) (lf 1745093) (lf 3359103) (lf 15503532199))) (node (node (lf 91269532549255) (lf 106114751733905) (lf 1892519) (lf 116561655914580)) (node (lf 1253401) (lf 35738222026797) (lf 206716307161144) (lf 1704115)) (node (lf 35736342749209) (lf 12953526449) (lf 3457321) (lf 8117414157129253093408)) (node (lf 12416524453) (lf 123159531028632) (lf 117660831580246) (lf 12416524453))) (node (node (lf 95118293082253) (lf 12685090997) (lf 139104127590573) (lf 13087211632)) (node (lf 32437673631771) (lf 106115557187765) (lf 16980598973) (lf 6051252706886319079432)) (node (lf 8265006124671624773784) (lf 14027399305) (lf 3227973) (lf 8707854084876131860516)) (node (lf 59927477755949) (lf 1567320846287667228) (lf 878297595318222876) (lf 59927477755949))) (node (node (lf 936845489248239752) (lf 1466519) (lf 2056437) (lf 7084360466799689891884)) (node (lf 51129505521677) (lf 4362592315) (lf 17114833121) (lf 8117261023746805940236)) (node (lf 95119098552453) (lf 15906480269) (lf 3441009) (lf 14899970140)) (node (lf 97318390243469) (lf 15101321437) (lf 107213658914856) (lf 97318390243469)))) (node (node (node (lf 873787397950718084) (lf 62125695672361) (lf 59930162274341) (lf 107214464286772)) (node (lf 5838675991) (lf 12416524441) (lf 16443547861) (lf 1112510063635562508)) (node (lf 2214846491) (lf 1581121) (lf 3326221) (lf 8707655920994969059354)) (node (lf 15503581351) (lf 14967038103) (lf 3539327) (lf 15503581351))) (node (node (lf 145138219417609) (lf 864788446912512144) (lf 15369576617) (lf 126457260564582)) (node (lf 10805780631) (lf 68723570860077) (lf 8523833403) (lf 135804451684444)) (node (lf 53330676293661) (lf 1614019) (lf 3359031) (lf 1062963872007028768)) (node (lf 12416524425) (lf 14832853147) (lf 13087408240) (lf 12416524425))) (node (node (lf 918828892453707908) (lf 16443154597) (lf 138554371571884) (lf 85771571626012)) (node (lf 837756402579759250) (lf 139100906021021) (lf 16980549821) (lf 936838891573641224)) (node (lf 1351843) (lf 1794253) (lf 3359063) (lf 120958090969136)) (node (lf 59927477723149) (lf 8265136760400524181660) (lf 963877533110681628) (lf 59927477723149))) (node (node (lf 1237139) (lf 2023575) (lf 2056371) (lf 9298023798844391161900)) (node (lf 10805813403) (lf 4228341807) (lf 17047716064) (lf 8707655913298387664908)) (node (lf 125906229502117) (lf 123159329734856) (lf 3375481) (lf 125906229502117)) (node (lf 103915460010125) (lf 15101321425) (lf 878307491996762156) (lf 103915460010125)))) (node (node (node (lf 1155205) (lf 106114751783085) (lf 16443613413) (lf 1008913531397734458)) (node (lf 10268893319) (lf 12819341499) (lf 1040503) (lf 1112492472791433248)) (node (lf 122606352326811) (lf 11806208974138999439392) (lf 3490073) (lf 990906277566316570)) (node (lf 10920724719606218145828) (lf 15101255881) (lf 107213659177000) (lf 10920724719606218145828))) (node (node (lf 7379382255801213173892) (lf 1482931) (lf 15302459560) (lf 139651400097918)) (node (lf 1319065) (lf 68723839311925) (lf 16846119099) (lf 1062970466325332060)) (node (lf 106113677893785) (lf 178127595274309) (lf 3522875) (lf 103365099356196)) (node (lf 12483674284) (lf 14698569883) (lf 878287699444989976) (lf 12483674284))) (node (node (lf 97317584773261) (lf 516135) (lf 1884334) (lf 94567664648236)) (node (lf 1286173) (lf 106115557073053) (lf 139104127525053) (lf 129751499767816)) (node (lf 1351717) (lf 14832771277) (lf 3318163) (lf 120958896275516)) (node (lf 15906250925) (lf 140202699612319) (lf 107212853674012) (lf 15906250925))) (node (node (lf 12147990681) (lf 8120639541) (lf 8389599349) (lf 9298023806540972556346)) (node (lf 12684861595) (lf 8523341871) (lf 3252619) (lf 999906878811570188)) (node (lf 8412526037914533249156) (lf 5839167571) (lf 3473785) (lf 8412526037914533249156)) (node (lf 1360121175547961382) (lf 1843421) (lf 107213927415852) (lf 1360121175547961382))))))
set_option maxRecDepth 524288 in
private def p13103 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12240a8475389520eaa052c0a5002d1cee0eb81d50e751d063a0875303a61cf23a0c1cd03921d020e3c1c70de920b6014805890171214405456f8af615ba3d5c35307590d063d583409057129c252845a905300a401a482786ae015c00381c0904b008c04447f380ee0222298c023011a022c11f87f28a57142c02043dd8032016c01f41ff833e07fc298852a87b30f641ab83dc90470304127808890430d5c15180db103f00440e0481d80f20a8c06d4191802e1ee40c882788fd31214256448986061fa21e5c4890796132240dc4890506206615f82488553034c154481786c20dda40ac1d5009507be0f78056901320243c44813895a15f418c481181de012208fc0f7023d203e3ff847a8017002c020480d893220320b5c1ad034605ac3f9c07704f1000600080348dd3030c374452989761fa21b4c36f0fe505a62948168868b007c1b48344867f105c19f480d82ee09621a2c3490689202e13f84ac90130c3406d48038ace131a0dbc1a9036d032e065880282fb055c0be4807820201e406d40438086141a402c42908791e5600d87948acb04042b24803817209e2400c07900360e34061808a872b0e541c143b582ae0ed2019c029006513fe27f804883d70dbc0f58056840308040de47ff8112126c04547fd89760aa23fdc38d01191fe620a83428fef0f0415380da8127077c22a408d81260014046417d83ca05f23fac0c902a515a61df847a883315a42af84188fe707ac02a436783be0d9a3f8c4d308f516162c2804c8f4f107c3d3442188461152185c30b0fd10d9e1b3842108a91c6e20483ae814f12fc15440a384f2028c053801683bb077438d800700a11c6e0ee871a868b0e3c1a247b380421eca3f5c50b00791ece0f18050882706ac11c415982b2104a3d2c40907591dee10284608b230d4c1d7458b81ee1e222c4c0230fd51076274845a817b02dc05e82788827107421684128acb01e4045454989521dea123c485048d139620287a48947006c3d9442b894210aa1c9c4a307250dfe251837e895f127425744ad893a12b224fc49f09c9092e11d824a82df0bbc0b7453f8a9214fa290c5490a4115662b285588a4b159429245678b1616222afc58b0acd14c62c885308a83157c2a0477785fe163a1c1c33907050d1619b8344891b12343bb44138676104a1ccc4a907311fbe0f2878e8fdb07643c747eb84f202f41288088876b07640be43b3876a0eca397c02302f9150e0ea84170ad9143e25d81c08a1700ac0168278808b150c28540438a1e0122001c0430006011238dc20503791c361a683ac830706bc13c417b8306001c0bd46fb89221382378c335052b0a3414a808887670ecc23d46e986a600fa29cc1130ca906de0db827884c309842a4853886bb0cdc1ae834481cb1c3437886e901ca1bea386c70d01c203bc38d470d8e5e03a438645878a0e143e2c3850e880310041bb470f87e20dda187c241061d1bce09e84fa8ddf102c3ee42a984820c3415446e78dce03b407180f10ddd1b9e37980f301d61b9a379c6f301ce1c3a3f4c24105510536082814c8fcf078c3f2c15703811f8e1fd87ce8fc30e0423d45278aca149a3efc7d108b604840cb87ba8fbb0d341be45638af6158a3edc15702fd1f6627483f309ed1f2627487c8829b02fc0a647d7851a0cd23eac3bb06b501861b180610f0d1ef61fd87bc8fa7102c1a8837c8fa313a423047cf89d213ea3e6c33b08f51f2e0f1878e88070a5419a43ef86be100c1bd436d800a036a087c3b106da043c1f787ca8f7f070c3df81be8ab7161c2ad47cb871a0f5a3e4c3f307c91f1e1d884e90f8d1e3603c878c8f8f0fb41f247c586ae1f0e25484a507c11f0604582db011d1efe0ab81fa8f7b13a41f244cf899e135c23d47bb864a0cc413c47b9848a090c00b47b789d20f823dac36f00ad1ece0db80c1008115ae2af856a8b1f12cc271c49f09c515d60258511006a14262ba85088ae715cc2c7429d847a033c14e47b1847a0a723d7c26704ca049a3d6c5910b1d1eae28b804a8a9b161c2a647a980920d0428bc5170a86154a29dc5910a751e9e20d847a8a8f151c12447a5869a0dda3d1c0c7007d053e063814e848f127413f82468f4302fc044479f810a0f5a2abc49d09060dfc25685730aad092611d82488aab162c2aa40b58f3a02d22b9c5910aed06863cd81a08a5f15cc297457d8a8a15ee2be857a8f3b14042c0479b8a5e15cc2bf4247895a091c2a3c5330af114de1c680908a07140c2a345338b1614ca282c5050a6e0982296c57d0a5915c62b985708f3311dc13c46c9885e09e228fc6c901d21b82280c5010a3d1e5e12084a5097a11ea12cc23f04b11e5606180408f2712d414dc23d05351e462c885568f1f055c0de478d876e03623c5c49309c1047e08f878980f203623c3c1050f0b007c0294783865e0c8c13c454f8aea153a2b6c04b09ff144427f854f068515762b6855c8f03105c1a1455182ba11ea05dc0bb011114a62a8855f0a510a861dc847a823b0a8408e80d68eff0ef41ad406380c607743bf45858a1a14662c285188a471614291477f86c601521bfc37f0725063e253818f04f10c3e18784bd05511df6179813306391dee1cc80a1075d1de620684188eef09ec11d81670576091a0d9c1b3034e09e20b7c27b055a0c620b5c16b02de005a255c49d0955) (ReplayFast.packedGroup 6 0x37c07080ef03e61c7c35b86b50aa10f361e6866309fd0f3607080ef0e42219c3b9436b81c203bc36688670dc904c609883cc86531b5c27f41db877e1e9a0a5c4230769035e06b875c81f70dac04940d78a8603ec0a580d70e61052e0ea87370686154c022854b0a3207140ea81070652052c37140fb808e01b426f80d783e60d0c27f83290aa601140e280d703b60664414851e81af0ca40838553008a152c28c80fb01ae1a0c08a856c8daf105441b46638e961b8c0b180428adb00a4416803503fa06641194543838a105441b84df83aa1db219ec35310950756373833d0ada105426f81d4867b150c0eb81d5036a110419e875d00ce0d4433146d58ada105426fc1b509bd1b4e07f87888d9f08fc121817888270cac20946c7869e212a340c4a70879198e44586628ccb019c1a881b51095198e33184470cc919ae16a81be8a8707540ffc1b50656076a0eac6e70cd607540ff8543009a14442a787810da9150e0ff888701da150c36386d28cd707fc3f441d583fe1b5c44381c503aa075c36986c709fe11142248205069a19ac34082d7037d1b1e36780e101de1b1c43386d88e2700a4019812d00b110ae11f842a83ff1b5c0ff8036868308140e14037809614442848341070a15b420a834d006d07fe37381fe85ef05ec129878d082a00441a188250aa602bc022803283ff075c2a1873f04161c940e28543108e010c024850d0a2214642918509006602c438980d1822e0344416818505ee07fa423c0e10e27211c3894885869a10fa392c6e7110e150c39247b787e61eda3fcc4e90ef50a96152847a8fd3221c2a186ce8e5f06ac39746d78fd2221c023806d040a150c36b81ab11251fa6023888700da08143f488890052012c2888509006a066444947e98fd222222a6c54d0ff11fa60e281d708260cac3ae40e781e6039c38f423185121fa20edc20503b608ca0a5c029006600d4057819902962214118445d894a117207dc81d06b203ea44ac23f04820bb2449c1d9046922460ec81c087cf0e5c09083e68b0f10541da41ed8096161c019417b83da05ea447c4150ad9223625284fa81bb15a406e472f82ae0764397488b881e124421f48898a861d12207c43f087a103c21348878fba150c3738744910b04540fe882c9107089422f47dd881601a43ee488183fa045402c487f86aa0dea062c0c510fb0e441d7486f84a621ba01bc405006d0f6608883d8905f04444174395817e0e341ca47ab87e60e5c3d5487b8922109a438c57309c500de1d78037087d10ae1468278885310a422d4299836210fa0c1c18305311066082808884af0e4412b808e84a30944046429984a20a621cac1090115072e057808c82d310b422d40018f02105c0e5819d0aa605a4022800080f70e2403d8394881b103420c842a818303044384879860e0b7c19a4877848a08fc047487589d20fcc27d41a3835a068c13c487381fe036a438c251104921861a988608fb7055c3ed486d83620d4c3ca4827817201dc05647db83c21e3200ec01d035a21b21b6c1e10fb506a60d4842f0879060e0d281828207079c15181031042209c1b6805690df01e407f882486f30ef41bc486d84a205e2435c3070669201e1db88068e6b03b40798734849f0d5c22b41f383e6093a01bc0af033200da434c2450482036a433c3b7103915a61e085688617070418581bc8fb7008c12987da8aa320842a84865801200540bc486389320962054c4a9015209e22a8c07901fe15420bdc25302f5204e10d881290471204256473b83a21cea40fc01b1045091e11d824682ab00740aa439587720e5240ac2dd10292006194823889bf0d4c21f437d86c206d4033835104720df427a84568843040440043f987f21082127c36b09bd000e0d8800281af0a8c40f80d681f701e407d832901ee0a8c0ed885f03820bb40df811b001a001c12781908dd3006c3744847840a21022a8c81d0546115c22a87f7077e070424885508f1b008c423411d82021e3207dc0fb02391e8e00d87a290c3032c02047cd802a06f2210c36106f507c60f88420823f0ce43e640d5877a047a053c0d5014d05a60b4834286f301e406e405d80ba0d441bc485f80f2035a3f6c39707c51b9e10287ec81cb1b9c0724855851619c217dc2fb10a9217604b80b28f2714ec3c9481385021214409485b88fe12b242cc48b049120561468517892a0962264c4ad0992159c2bc433f902a145c19f40438052010c01a4857882a13fa42ac4b709c5136626c845689bf137c22b48538b62005a428c0ef0099093600e824d035a05e226ec4dd08f5207607f881c909f09340d781788f0b03f43c241f7804207dc02b484d84ea06e21bcc36306f1212e06180029093079c0858050908f094c0bc484583c21e3a0aac1a302aa05e2130c35708a908f611e82f904c1210e180849e90830a8c0df437987e20de2200c35f080120fe1f887dc907b10141be483b8846114a41cc405075d1c3e1b0870e906f1364229437f81320dfa41ac34f1067030c1d747e9833e1e6c25647db82ae060233bc7db03f5092e12585330af21fa233ac227037919ce0b187288ce3120c2564537847e091429b466f8e821bda336c66d0cee19c415686748cdb19b433982b50cdd19b615882bf0cd9027e18784608137027c04d80169063081c1048278905f136c1ec41518552)) (q (ReplayFast.packedGroup 6 0x2f420140a581560292127c2d70a5103ee07d86aa848b0e8c27e40bb847e091405d411d84fe090a078c2fd012a1412010c02105ba03c408e824e84e30cec0d04093877a024a0d0c33706aa115c213415b83ba0a240d040f180420c84195829102b610ac12980f107521a020adc02105b20b3c0ad424f85b20b3c190842b02b7056c0e0418f887e063c21c40ef8b6e168c108859e81070be414e402180420a44077827101050806255856307d1005e2ed801683f3175400b41f1834e0dda0ecc7ad05f506ce25581938ae60bea077c0ef03261182078c0c30371038e071876301e203ac38840e38ec61ce40718722834f0d5c1f2419380420a4418280828043069c148825908da08fc3c1832310c600840d9843b014e064c0e141a7804207e2094c1850461047625284f6813302642ab40ef894a0c2421540a7860a129c0cb842a80430c0c1488021010702fc19a402186060a44010825908da10ac43181a7085e10ea026c06908fe1e6c2554021860602fc0108129009a0fcc041404d85220c0c05f8335009a10aa041c303017e008405387c3025100860108291060602fc19a804d82ae0764100402185220c0c05f83350856010c244807f023a1e240ec808306ae0ef43c7802104460ed420a81f109ea093c07787610d321aec36181d7098601320f8c4a508da13dc0f884e081df03bc345869701e21a3a077c0ef0d5a03b435140ef81de03cc34f432989761222152c36309c908160fe87d0837f08140df416d82da0a9217fc2ff095a15cc24f431f83620cf218dc38f10650c2e275831107c90bde242880b100615e2176c4bf06150b962378475084d0b4e16984ac84cb09c413281b885a715bc23242a5851e145a12dc31f04b60c6a151c2c5056e19e212bc2a70385090e2428547101508e615782c1057619ea0eac40903a908d61a688388467008c12b4203827621e20ffc0791011072e1b781ca83f3055c44841f38056209a0eec28910b5017e02f810503b9075619887f480c7007c0314025804a07520e9c3fd06be0e340e941ef83c21f920f6c2d30381076e39d874080cb01943e941d5868e0e3c1ae41d3876e04041eb41cb83f21362026c04d0a2a15ac22540f5849203d42928534836b12dc14d4021804207ba084c109017e1fea0cac23f048a1e8205dc01b0175064611f8245003e10620bdc47904de058e1cc87a482970d2438d4131889e109a096c2430482070207dc24304820d0206bc38d0036030c43b40b1893211ea057c0790225024e03c887280d30a240cf4067819600fa022c4d109b9010e2398798806b0b9404740338322065413c40118a1e0c2a003c011000e1b52008c007111e004401a8011000e011c019804300da1b740ef804b0a22153c1a184150a1220a40cc85130aba143428c81ed08a608d426081fd0e621da441680ef0261010e19988750ed500de1a6870e806b0d840494033800e012c288854f0686105407d8011802206d426f80670d8d004600384df006e075436f4007806600440038033006a0d8402180ed0471010e019803506c2001c02180f30471010e019803506c2024c20d841f00660d840e2800703a6010c102869b0d3a1c9c0de83b3002a0d6a021c069079a1d3201ac00703a61d12019c00703a6075401980ed09fe105439787488067137c00381d3006a00cc0ea87dd0e5100d626f800703a603cc37381d50e520f343a74033804606ac2c384fe800f035c02181c506fa010c06b803503fe0ca40038011804606ac0a54007838a0d840498457082a0d0c2a585530a32011436d80df00661c4c057812d03fa15b40de88150022001c0444043806a07543b14035806a199406b403583fe035c0b1819900860d8401a81ca8087075436f80d703fe058c0cc81ab00860344058416381ae07fc0b1836102f6072e11c80df01c203bc0f986cb0d0e1a1403c81da82f707fc06b8361047207141b0809308ae10541a1854b0aa61464022871303fa19ac119416383fe07140ea81630046094c367878d02f600442088415084a13fc06f80e101de0bdc04886cd0dca1a241c582a5100d058e0ff80d703aa058c1b584ff082a22120b1c1d501ae07fc06880b109fe010c0b18748816304ac0e281d50416037c07080ef0e461af43608203016103461a6840081631b9440e81cb0a1a144428c85230a12153c4148033068602c40b1874f0e2a03bc06841cb902201240708722806b00a41b081cb006907fe15181ff0e590a8e3ee80d680d301a41fc41ff81ae199406b81ff06c2071426c41ff83aa07fc06f81070da2010c27f8199082a058c0bd872883ff07540ff84130332010c3ee86d083ff0fbc0e281d503fe0f0403c881d10820a8c41087f7077e089411181c105da0dec44a815d04aa11ec20586a8878307543ee873901d21c420ffc3ef038a07540ff87390d4e1aa40748711103a080e42082a300f20efc1e083bd0406217c0e08129000e057404e880e882707140ea81ff0da20bdc021867309fd0fbe0ea8733079b01a41f741db83b62072194c3610473215c04941db8fee076c04941ff80d220020e5c5070a9a024a06bc0d703fe1d7206bc0d70eba011c095806d038a104c023812b00da07140ea83cd039607cc37080ef0651072e0e2851f09fe01243d48043082a14441c2819908a6142411c803305c60b740e5451f838a) (q (ReplayFast.packedGroup 6 0x16e42d2811d01e200fc2cf85b7042e168407785a50b760ad40dd85a681e300fc0d5817104be057c2cf85bb0b6e16e42d2816101e2166411d82ab02fe100415a83930606169a11dc5b9023a1692078c03f0b3e16ec0ee85770afe15c42d082890b4a16ac218811d0b6a169411d85bb055605fc15a85a701e2110423140f1866e0b9415481bb0b3a03c42d1425f807e167c2dd85b90b4a202c2bb87ad04be013213ac485049505fe2dd85a5058e166a0b8c03f002a00240bf835508a206ac0b880b90e79088e2f884430bdd05c601f81658b3e16940b285b2817311242dd40678b3e16dc10d85a8807f16ec033803f0172019c0f485ba817305c4224403f80ce11042dd833b066e00fc2388427089100fe13a842f04460c14033844106760cdc004800f0536109c21b846d007e02e40db429b8b7611240334275853616ec0338441091e09d214dc42f0b76019c0dd81e98b6e111c2d04017802a00240078013002e110c2ee40ab86760cdc233406786aa019c228845703d202ac147880c815710bc1aa806708ae06ec2dd831d015609d20f4c35503d2019a058c33b067208fc0584067815606ac03385b70b52168412ec2190eb1019e03382ab015609742dd842f037616a42d384b5053614fc2c6848f098d019e0338763015609742dd842f03560d54004828f05ee06ec02a81c70bee0afc2f9406788e61ae403342f788f2106a033c00f085e06340d5825d037202ac206800909f20c4c1a9806684eb09d42d440ab885e06ac12e829304460c142dd83550012003c1ee845108ae10dc2dc803f0156169423282ab05a20bdc25a85a688cb0c1400787a306690f761498223060a003c232841307ba0cd2232c46503f60aac16c82d10b4a169c25a82f70b71119600a85a10382071c16785a508ca16e20e3c76303b6071c3374465858a047212ec5bb02be09740b881750b7216842d282c5048d103625284f884bb057c2dd85b3084a121c2da87790b7210342af825d0af212ba224c5b3088616da21ec4b710e2202a217c45f084b10d42d543bf802a10ba125c27f04950cbe14584ac863b122c23f861682730054004800f002616a442981390b310a6e25a82ef05620a6a13ac5b90b4e0a1425682ef05620efa11bc285063a15142bd84ad08fe120432642298452180423285fc8453112422384450c9906ae11b820b06760cdc2dd85b7035616e423f84ab0afe160c2b8850304ea0cbc2208447084e168424c8229043a16942d485a304f60afc1c3432f841616ec2dc847f095615fc2b884630b6d09d62db85b30886118a12fc25f030e163c2de42378b76167c10585b70b7207742bb857f0f5a15c413a823709f216f43bb85a3043e16842238462846f167c2db85b903ba160c28185790a660cec19c84f30b5208dc1e084590b4e10f421d879707520e8c24c85990b5a206c2d242758b76167c2db85b903ba11fc10580150012003c009885309fa13dc195832f0b56061c118815f084a10c42d981650b4a096424d85ad078a09d2212c5bb09fa13dc2dc847f0416167c0c3823108be057c2cf835506760cdc10f84590b42115c21d8161084a109a0c3c185030e168c22c85b4891f0cec19b847d090e11fc213864a891318ec30e860f056a047223cc2bf0562182a1e0c28105de0ac41e0447585de0ac418c4473880a21fa1a5c48f04910c06113830086370d2c18d446f85162172151c2c10545020e15c808288d70054164c22d03790ade15b85cd057217d215bc2c9056e174a234c469028a05242cd4469802a002400780130bb2050442941e783ce0c3a094c20f0251119e24c84268857005400484910855119622185fa889b0d54004844c88931924224865088a70b3c0e0444d80ae050402a444b85aa0b840e0442f8606070a08fc4a50972047a215c49502fd01d61a98074842b086410a8639086e17ba212c4990b49106e30682b50c35106620a85f70566183220ac2af055a17ca209c3550012015416f8052882300240f5440b8b4a0ab42d344018b5216ec15f85a487bb031c1a983dc816b025c14580b509590eae204814707550ffe10481c3037a0a7c0fd42758af2159c2aa844304ea13121fec28510460fe62be838687df0c1411383cc833f086c0cf825f06390fa61458242879b051c201424d82ae0784126432389761382111c22306450f0610d8318877f1e4c2bb43b3889e1bea186c285095d034e069830d049d05b6173816c872704fc201438f852608a419a438b82ce091a1c3c2f106310dfe14682d906690df618282e1043e0cd21bdc285063a15f4411436f8516025c42e851d0a421e442c1839308d212b2148c1e700dd046625a8290819f033c08c436d84fa21620c4c5cb0ba205942ed40f189420624078429187920a4211ec09504790dae3d7886a832f116c0cb846086c307642b0435f89520eb21aec42306d90d261c683ff105d052e05f838f029503d61e380f4868f11341ad4035806a022a0f4c1e908ad0d0e00a8303060a070a1a0c35509c90be626584d3023d01a60c2821100d1046617c87b10232149c29e4083896a020a191c293031a06e2180c13d00d501de3ed807703450bf61b084e485bb0e5c09342d783621f6a14ec0b30f3a202a148c28b08fe1322051c311014509d6233846b070d02f6180837f0b1e15642ca40ab847e008416c827504ee) (ReplayFast.packedGroup 6 0x13c04081f9092e0f2c3174081866e078c2074053807a0524004800f05560f340208072807f17ac144863906760ce410d80fb007e18f424884ef0c7e0bd425785830a060c6434082f908f61334155849100a6183c05583230bf20abc30e40538556124415682bb0c3a17e42278322807f0c5c144863906760ce426081dd081a13e42bc85830a66140c1e0861d097a1e5c05884970c1e18bc15f834a807b00fc01e84ef0852014c2dc4055847e125423d40538b6e16d4253805300aa02cc01f803d09de0cec19c85bd0b4a167c17a880b102615fc15d840b0a5e168412084bb037611ec2d1849102ca01a202ac05300aa129c059803f007a13bc19d83390866118407d84cf010216942d985a105760e2a040c0b303760874205875080ab02cc01f803d09de033408e85bd0b4a0bbc21e4053807e00f427780b3094e125419d8339047e11ec25d80f50962014c2bb87ad09c616f2029c30d016500fe01f85a900a600f405c83d30b5a0cec19c84d5099a01542d2827b01020ab42d3824101a611ec2ce84a90b5e02642dc4081807a014c26d80808173014c01e859b09b601542d282bd010321fc3ae407f857617d202ac03d00a6133426a833b067208fc23d8055071a1d4a02ac35906aa01fc3cf4053810200540098009001e214c01f803d10fe03bc01f85a9017200f4004835500aa014c175811d01e30ab43ae4081810200540098009001e214c01f820b007a02e4077c5a5047e125407840b9807e16a42dc8285007a202c2c185030efa05bc2ce85a701a6166c09b82bd04b5020601f80810b51021619181c0810321fc042803d01720bac3ae80850172020409580ef023a00f417585a70976034c1d9859d0b660bcc1bd85b8823b169c2db81bb0426168a077c03f111a00f415680ef023a0be411f85a4823b00f404280b905d6138425c85b7007a021405c82eb03f6057c1568081025616f42d282fb00fe05b42c985970b32167c29685030506067a05cc03f111a00f419d8339019a03ec26782f9023a125419180b8823b02040958085019a0ce401f888d007a0cec07d84cf0ea2105417c8015001213ec08f84910302047409c85fb02660bcc1bd41398576071c30a84450c2504ce2fa80d30bc5047630b82bb0bfd03d617a82ef0c49020604085b8819b168410c85b681731d442d082af0b4d020605c803f007a020406680f1823e13ea040c085007e04e4040807f0b6216a401e8285026616b42d286710b3a120c2bc80d30a66169c1568248817302e4077c03d092a169205cc5b9007a134c26b849108fa00fc405824b04fe15e40af853303f6092405c85fb057618a205cc1670b4102160048013010a1ffc01f80850272054c066803d06b2166c05c87c30d4902e619d8339099e02e423d40cd90fe1a82059c03f0b510216042803f002a002400780130b52166c4298137016621fc0ca86a0816700540098009001e214c01f85a90b3604dc01e835906760ce426787c3017e1a92042c03f007a0d6400a8009001e004c05980cd10d21fdc2d4859b10a604dc04285a504f60af4077847d092603d42d640ef86b20cec19c847b0f861d82042c015002600240078853007a0d6419d8339010a12542d6847b078e1f0c35d40b3817e03942cd404d8012004c14a403f809a16b401f812b016602142cc85b906de16bc1cd85aa816702cc01f800900261e8201fc03d009a16b424980b30b3603bc1aa800900a60054225833b067202e4078847b04c600fa078c26904e60cd2077c355001202cc029804d007a0cec19c820b06660cac07d85ad0b36124c07880b986b2004c25d84cd01b60392059c0b9016603bc043811d0b7216642d285a70b420a2c1598242823b00f4077849306720cec12084bb01e320ac23d40b9809a02e2059c04d016602e604085ac8167047402680b3043e16b42cc85b90b46021c14582ff090a1692059c03d05c602cc078813b023a0cec19c8343066a0dfc134826305f207ec215847b097602e209dc2e305260e3c1be83be823b00f427885bc81e300f417183550f0a03bc04384f1065216f405cc5a50b4e064c05c40ef809a16b2059c13b027e04ac02685ad0b32167404380950b4a09f405985210b0602e640585b8809b01340cc803d06aa0cec19b8009067213c42db85bd0b720a2424182ff0366168c2d38241097606ec02a85a11056085c17c847b0922125421585b302ca11143a1873d000e1bd2026c59f009a109422d404d89e200f201fc26b066900f601f833b067203c401e804d0b3e16ec2db85a9050213e42dc84af0afe160c2b885030782169c3cb84990172118a055c1770155038600b85e0809b0d54078804d05b2115c167801306b20b6c06d8413007a06ac19685bb03d2166c39586f701c21c5a026c04d01e20a340d583430669013607787cd007e03c4077828d023a00f40d5814503f6167c2dd85a302be061402685b8828b0d543c340ef81e20a340d5830501de0cd208ec35508a2203422b40ef807a03c401f859f0b76102427b85b9030e1164026843b02be218a033c443002e0ae4310403d807e167c2dd80f1007e019c14681ab06b20d54004800f0b6e03bc10b83050b420dfc16c880d08a211242d981bb0ec6121c2d382b9096a166c234808704060e4c0a285ad0b3a00f42cc83d5078a0a1c37284c50d7e066c11e858c81e3)))) (q (q (ReplayFast.packedGroup 6 0xa2c09a829c807300e40368309010200f4004801300760152040c03900da0c2401e80150012004c0a383cd010202142298090810b00f40a3803900da0c241e68081002a07b2040c00900260dfc16f809080ff171c22185c480d300f41aa84e500d101b6036803f807a00841ba8149007d01560048013011e01543eb406d801e13da02ac00900261f0201dc1410115003e1a08055007613ec007803d0282008401fc03900d1003e02a803b007a005427d803f001e008401e806986a601ca021c26301f6082c19a400f8026008400783a100120e6c045400f80aa00ec03f808100da01a41aa800900ae015401d803d001e004c27d814707560cc419282e1015a1e2c0cb804281031044034407f8de600f2036c00900260e52034c055007601a419984fa80ab004c02a808100410156036807f007a050c027808504d2026402a4085807a01b403f804f05ce050c0b684950012096440683b500e101fe03f8021002602061d480090746022a03fc06d092a0f441748015010a08fc1aa82f908aa09a4211886280db00841d4800900260e8c04740698042025401e40538ba217742ef85cb0312173c405879b00d100ee03684a509720154010803d06aa00540048081007610dc0c080a100a6082c037807304ca015c07c844d049e01fc3ae40538142002403684a50972015400a8021010210dc0c0803d00760d54029875100de01cc132805701f21134127807e80a700f400a805280ff106430d807f0c1502860108081007a00ec03684a506760ce4050820b01f6133a050c03d06aa002403780730216015a04ac35300dd020603684a5097201540558865012a0054040843a812b0cec19b887a80db00f400a80b1012a013c050806f0442070c18780f700d9025605884a5097201540598493012902ce27780ab094a12e402a802106b20d54004801309c20f5c1d3808881631294010833b0672133c07d820b007a0d4c14840ab894a1abc17c40a186a6008204ec6510c5a086c2f84099807a005425d80710442070a04ac00900260242041c1b7087d015619d833900a9020622c81bc80a708940de404188fe0a141fc84ac806b139c0584021806a008427d8041006a008427e4041808200d431380210c6618e431d8285111a0d541bb833b002a002419c800f0026047c2678491092a18d4307880b0af2160c2998503091a17e4078861d0376180c10983fd0efa0af42f280d303f1010601a86270c7218ec19d8337047e090423880fb0c1e18741098219055a180c2fc8459048e057c0988438806b00d42788039006a008401e835506ee18ec0298041047e098c135860f079a0cd413f85c3025604f42f280950539014e01e835500120b8c170832d00ae01c2020c0350c7e00841aa8377007200f419d80090672003c23080810d02133c1f7805300820cc4039408185260cec19c80531056133a029c3050c7600f41f783350b8604f414584af0bca15dc3d68842807300e401e403f844e0b2201ac03d006a00e61138080806b014c01a8021094a0cec19c80390c06116427484e70a920e64137847b092e10e201cc0530c7a00d431d847f061200f401c83cd0b860cbc2bb853b010600fc19a4083807a0d6400a8009001e004c09e81410bca07e406c8083061e187201fc33904ce13a41cc40398c7a00d431d863900420d541bb8309065a00e42e1803f08ae17e4223820d0eb500e6029863d0c7200841aa83770c660d641ce80390c5e0f542f583c504221d5a029c63d006a18ec31c802106aa0ddc01e80530c6e116430183ad028e00e42f58211030a056c0188073010311ac01e405380420d541bb880500720eb201fc2ab06fe0fa43074039807a08bc01c814700e500d627b8021807e18ec01a863f00a60a14145827f0c4e170c30784f5074a008431e862f0142027431880bd0bc9014e31d86390c7e00f40298627045e052427a82930c7a11fc25984ad0aee15e43d685670eee180c18283350556131c22385f906fe0b4424440538c7618e431f831709f212bc2bb85830a76140c02982ab0102187412084bb0156026430740ab8102187415d85f90376118204cc33b06721254147851708f605d413b8273031d020615682af0c1e05b42fc405385ea0c6410982190c0617e40dd81b50c3900d601f863b09de13cc31e862708fe0a1425685790b0614cc2818053006a0a3c14b860f0b860afc1b64053807a082c11582250bf2180c1608386806b00fc01e8035007218ec31c84f30c4e0a14277863d08fe0cec19c84ad0b06140c02980810846107c0dc8797031a1874301821308e9020631c863b09de18f4279862708fe0a1425685790a66014c04c808104ba17e204cc441088e17e4040c0ab1032183a029c63b08fe0a14256857f0ae2014c31c40358c7618e401f84f30c4e0a14277863d08fe00d431784ad0afe15c4029863b09de18f423f84f30c4e0a1425685830a0615e42b3833b0672125c3cb861d096a0ac423a84c7042a11042fc80ab091100d62e186270c7a18ec31c838510aa15fc2bc85710a66206c307803500a718d4221863908721164301821308c500d60048013093205d4431803504e100fe31d843f0bd600fc31384f509e618f431f847f03ba12cc2bb85790f5a159c3bb8603080a0c1401e82270c7a052431c80150012003c0098053098e110422380710bf2) (ReplayFast.packedGroup 6 0x21b4119800d004e00b4381801d053205dc0458825070a037c34886f908f6000c2618257022a07f402c851b0ab60f3a00ec86d005a00340d8801b025a00740474085809e0212050c7f9001d013e21081d30d8900f617e8008801f1dac152870480070d3c001815901ba15a4153803d05320dcc0074037806e0022020c041009d027e09287ec81331f1c27487df10e9025e41f84e506c601aa047c50b10c1004e011809902ae078442780128033007c03c801901fa1bc2046c3b7020201e40ff865508060dfc41281fa80ff0dac3e3407d89da0dcc04781a680b70fdc27487d1110207c2001c3510005005e00b809680a7205c004400f86be003a01dc00b007501461e180a0809f055c0f1807c8083042c0fb4021839a073c385401986060c1c1bc401390622112005c01300b6006442480130ed6031c1fd805b003205340c8878701aa002c08281230f8a054c0ea80510f761fac0c6818b0386079c3fe84f680270024009876b09d21f440cb820900421f1c06b804080431ad40104041824220ac3dd87e280430fd441584e90f9e0cc41f3827880270f0c3b583f506361dac4158371009e008408380bb002500863b58371009e055c01e80d507ea008402087cf02820c7a020c76b01aa014c1048207001620ac06380bb008216241a9800480db0954046404f809e041c05d803d00160fd441587d110620c9c036814e809f01341fa80c703f604b403e815d00fe0e442c8402f84de09b4017804e813b0ebc1d68381013d026e13380c902c5025e22f808f0d910246261876080571ba419e800d00560ffc0db40878236162a03ec03f0121019e16a832880ab0e341ec401189060802004c09d0996134c051800902b2108c357809b035e06940ab81e50fde0044130882b08f620c404b807d02e6019c02a80d9010e0e0a04bc0090846008c04b409b8012108c04d40a386ba0022050c0a101e603ac37540a18df21c64074875e808306b42858040813f01541cc409d8012079441d408d8722023204dc02302f9025e0ab81e5030101d603a875c811f0c54188846080eb039c0478708802b005433682a30cfa0acc33f4015862e08e43364009802a072c04b8015001201d204bc097002a07d400f80fd0f6900563a280090dba026c3aa819d0e02072400a409b8e020d9c003876480131dac35886af001102660118253020e02dc3f9400b8242002a04bc1df037e0c3c3bd408f81d61bb2021c26b0085022e011808f015e022a03bc1d703a21d42029c09f0f7d004e129802302ae07840f7824d108a055414f883100ce142c03b805300aa02b2004c01307e61f441858008812b0cb443a4091804200f203ac01f03d6041403a408b84a214c2042c371007d020e1b283b1007902061f9831a80170e5c0f94005800a002a03fc82b054200f203ac07306d100261a981a901961f6400987ab0012020a036c3df09f501a6061886e801300241a340678012028a019c0090065015600480a480a7002404d404f80121ee2026c0090fa90106004816a807f00243bf403d80120d6a01dc1b100e20cf201cc00d003900d60728538805303f43d9402185da070200bc4a708b90056014857480270ee427481690fb2132c3f8400f875e0eb424b87e080130d0400483370ec90026010800f002a13f40048435007a220c00940098012003c00a802109fa13e421d83a908b200e4314864d0c9617142f6860505e2083c020823705560b0c158812f007600d431080170bcd00e6007801509f2002421d84590072121c01d8223082e110c31586070252193a01dc00f00120d041aa84510ed900e6007801509f2002421d8459004213f41cf83a906aa114431685f10ca602742e486430c120a0424e88230902025c17881850aee08c428284170d6500d6004800f01c1005e25e82a88027102403440098012003c00a8245004100260078015081a13e401a800f0042005427e83a90012004c0474015807e00e4007803d06aa005401084f70612005c0a080870076114402a867500d100ee01c8021007a005c0438141001e00ec116804f007a0d5427280748077125c19d80150012068421b8178802f00e401f8021074e003c27b833b002a002419c8013002e125c3cb8089009a00ec40681c080770cec16c82530341005e1ac803f001e0d541ed803900420e9c1cd803b09ee114400b8053065a0cac0344053861200f43b180670bae177c2df847f065e16042808053061e0adc2e9822d056a17441bf812b08dd014e184803d06b20cec19c801301b603643cb813d0936174416285cd03760e3c02940678ec600f41ac833b0672004c163806701b603643cb813d093618441e485c1026a1ce2033c763057200f41ac830f01c6187c09e83c907c61dd200bc039007e00841d3839b001e00ec27b803d06b2004c03f801700da04ac09e832d01b20c3c03384430c82188c2f48097096a0ae40674067802e1914324864b0c42019c08c406d807a003c114822d00d2008202ac03d0282002411682df009e0e3c33b403b801e194c0108039001e0e9c2e4828b095e003c01c8021074e17241cd8643007e191c2c085010076186404385e1026a11ba01dc00f004200e41cd8643074e17241458651090a00ec2f88275016a0674169403b807a003c01f8647007200841d385c90736190c04b803b0bc2050411780688077)) (q (ReplayFast.packedGroup 5 0xd3400380bf020e01b4032800500161c6c3d2840f07120062005c34d080e003a003c005000600043b3834d008e001c035883c800f0d3400d80c3080a08d404e8385001a21b43b8833f0e8d001600287668007000402380070006002c037876b07ea20ac008837101aa02fc095809500ea012428a85410eda01dc00f81fb0caa1974026815107d61964274856103b2198200fc0770eba011c037815f09d221d43ec831709820b3416582750cce19a41b083ea8023042411f809880071dac0038001008e01c400883710006007c0fd81db007e00d200fc07b10ea1f6441582e1083a10b409684ce8007011c038815f003e1d7439a80490a2a150443a87d9062e1304001802103ae1d6a001c2cd04ea000c32b401f82b2011c01d802300f61f64415802f099d00463b580070002011c03883c307da0e3400f83490eba07ec0ed865d0cb621d432f807f011a03b4008401f87da0ec43e1838d00f6008c0ac801f0f8e21d4183807f0806159200fc11100aa14dc02240078eca00160038000800700fc0894001800600040308005002713941ab86ef00ca1f4443a83010f79001600280030002101c030834d00a61c1a007c0bf001d001600280030002004c2208065017e0d3411a87a507120e4420780198732026c42640138046000c0008407069a055c05f809c801f0d7c009400580061f74000c00300121dac00287010eda003c3b2800b0eaa000436e400f812a02fc0c8810507ea035402087b30f961f9c1ab87c50412081c18783e107ca0e5c054813d03050016001805f0e01000e0078005003e006400186fc803f001415280030dfd003e3fc8003000a018c37f40058eca000e0078037001e028400180050062025c3b6801f000a1d54000c0010e89007e002803100e600a43ec887500ce1f9a002c0050033017404b4005800a1b741a980c3021e007c1f9887d0031007e00f810d0fb221d4170832100ae0d5c00e40198fb221d4270836b07761f22002c103003221d2001c0a1001e000c01880970e01000e050800f00060014015401d8f6e0b743e44005812e030c00d883f09ca01f41ab882b069a0344019801d036200b4002852b02260302019c26f024e1f2200ec0c3107e139403e83f110560d3400e83970e1900b616b8096805701c436286930d2a0c7c015400380061c1a00ac0c30046068c3ca80390a55000e027800f077a028404283f1012e139441f834d1056027c03e8003002e07ec00e823f048211c423b868d0086138400a401d8186006c0db852b018a103a00bc01b077a01e404980ff0da6207c1208033002d000e272883f00fa025c061882b069a01e403d806902b2) (q (ReplayFast.packedGroup 3 0x1d52009c73100121db400183bd001e001400580070eaa0744428850d0a321f2408a86dd0023081441640078006001c000400f80060204000400b801600360128000801700041a28700800f020c3b440058ff2000e00080250ed5000601e8001008e000c00280130006001441f84e500fa0d5c1f8882b069a000402388750f921f4420e801d024a089c18080a700f2005c1e6801b106a0cd4044839104c60a4c25180df081e005401381c50b0a016a002c003069a00140058007017e101c1bb83570e361e941c283890732021c3b8800100ee0344023804b0a2615743b7805101220f3a005c003069a001c05f817b0006) (ReplayFast.packedGroup 1 0xc0a580008007003439880090eda004c007800b000600140e8800710a2143428c86dd0e3a045c0084005800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13103 : (runProg 6 (evenMask 217) (s13103,get4 s13103 0) p13103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h2 h7 h8 h36 h38 h39 h55 h71 h74 h85 h99 h108 h116 h119 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u40 := (R u39 (R u37 (R u7 Z1962 7) 37) 39)
  have u35 := (R u39 (R u37 (R u7 Z1971 7) 37) 39)
  have u47 := (R u39 (R u37 (R u7 Z1973 7) 37) 39)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s13103 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1175 85),(R u128 Z2475 128),Z4364⟩,⟨(R u74 Z498 74),(R u27 Z1399 27),(R u57 Z2948 57),(R (R Z5784 u36 36) u120 120)⟩,⟨(R u74 Z704 74),(R u27 Z1572 27),Z3337,(R (R (R Z7001 u35 35) u40 40) u99 99)⟩,⟨Z934,(R u121 Z2093 121),Z3863,Z934⟩⟩,⟨⟨(R u65 Z67 65),Z1230,(R u116 Z2579 116),Z4492⟩,⟨(R u91 Z548 91),Z1476,(R u57 (R u27 Z3014 27) 57),(R Z6318 u40 40)⟩,⟨Z757,(R u128 Z1636 128),Z3439,(R Z7374 u40 40)⟩,⟨(R Z1014 u52 52),(R u108 Z2258 108),(R Z3992 u8 8),(R Z1014 u52 52)⟩⟩,⟨⟨Z191,(R u121 (R u91 Z1293 91) 121),Z2753,(R Z4636 u120 120)⟩,⟨(R u74 Z605 74),Z1515,Z3158,Z6664⟩,⟨Z817,(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),Z3603,Z7519⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u101 Z2322 101),Z4072,(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩⟩,⟨⟨Z394,(R u27 Z1377 27),(R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120),(R Z4812 u8 8)⟩,⟨Z673,Z1541,Z3209,(R Z6857 u40 40)⟩,⟨Z894,(R u101 Z1934 101),Z3758,(R (R (R Z7700 u35 35) u47 47) u99 99)⟩,⟨(R u85 Z1126 85),(R Z2429 u103 103),Z4184,(R u85 Z1126 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u119 (R u85 Z1189 85) 119),(R u128 (R u108 Z2480 108) 128),Z4416⟩,⟨(R u74 Z506 74),(R u27 Z1403 27),(R u57 Z2952 57),Z6020⟩,⟨(R u74 Z710 74),(R u91 Z1586 91),Z3353,(R Z7010 u40 40)⟩,⟨(R u27 Z954 27),(R u108 (R u74 Z2147 74) 108),Z3874,(R u27 Z954 27)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1238,Z2594,Z4532⟩,⟨(R u91 Z557 91),Z1496,(R u121 (R u91 Z3041 91) 121),Z6340⟩,⟨(R Z775 u71 71),Z1646,Z3495,Z7408⟩,⟨(R u116 Z1025 116),(R u108 Z2267 108),(R Z4008 u8 8),(R u116 Z1025 116)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R Z1330 u10 10),Z2771,(R Z4680 u120 120)⟩,⟨(R u108 Z610 108),Z1520,(R Z3181 u64 64),(R Z6771 u40 40)⟩,⟨Z823,(R u116 (R u108 Z1858 108) 116),Z3620,(R (R Z7536 u35 35) u99 99)⟩,⟨Z1107,Z2345,Z4116,Z1107⟩⟩,⟨⟨Z399,(R u91 Z1382 91),(R u57 Z2917 57),(R (R Z4902 u8 8) u124 124)⟩,⟨Z680,Z1545,(R u128 (R u119 Z3245 119) 128),Z6921⟩,⟨(R Z906 u2 2),(R u101 Z1938 101),Z3786,(R (R (R Z7770 u35 35) u40 40) u99 99)⟩,⟨(R u85 Z1130 85),(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z4240 u120 120),(R u85 Z1130 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1208,(R u121 Z2523 121),Z4444⟩,⟨(R u74 Z510 74),(R u91 Z1423 91),(R u121 Z2977 121),(R (R Z6066 u35 35) u99 99)⟩,⟨(R u74 Z716 74),(R u91 Z1596 91),Z3375,Z7304⟩,⟨(R u91 Z973 91),(R u108 (R u74 Z2159 74) 108),Z3881,(R u91 Z973 91)⟩⟩,⟨⟨Z141,Z1248,(R u116 Z2676 116),(R Z4560 u36 36)⟩,⟨Z582,Z1504,Z3105,(R (R (R Z6572 u35 35) u40 40) u99 99)⟩,⟨Z784,(R u128 Z1651 128),Z3536,(R (R (R Z7453 u35 35) u40 40) u99 99)⟩,⟨(R u116 Z1031 116),(R u101 Z2304 101),(R Z4024 u8 8),(R u116 Z1031 116)⟩⟩,⟨⟨(R Z294 u69 69),(R u74 Z1347 74),(R (R Z2800 u117 117) u120 120),(R Z4716 u120 120)⟩,⟨(R (R Z642 u5 5) u45 45),Z1528,Z3194,Z6790⟩,⟨Z828,(R u116 Z1863 116),Z3639,(R (R Z7634 u35 35) u99 99)⟩,⟨Z1111,Z2371,Z4140,Z1111⟩⟩,⟨⟨(R Z403 u71 71),(R u91 Z1387 91),(R u121 Z2934 121),Z5441⟩,⟨Z687,(R u27 Z1558 27),(R u128 Z3294 128),Z6935⟩,⟨Z922,Z1957,Z3829,(R (R (R Z7788 u35 35) u47 47) u99 99)⟩,⟨Z1134,(R u108 Z2466 108),Z4308,Z1134⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1216,(R Z2563 u52 52),Z4464⟩,⟨(R u27 Z531 27),(R Z1446 u124 124),(R u121 Z2981 121),(R Z6084 u47 47)⟩,⟨(R Z747 u47 47),(R Z1628 u64 64),Z3382,(R (R Z7344 u35 35) u99 99)⟩,⟨Z989,(R Z2222 u99 99),(R Z3976 u8 8),Z989⟩⟩,⟨⟨Z184,(R Z1253 u120 120),(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R Z4576 u36 36) u120 120)⟩,⟨(R u74 Z593 74),Z1510,(R u121 Z3132 121),(R Z6618 u40 40)⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),Z3579,Z7476⟩,⟨Z1036,(R u101 Z2313 101),(R (R Z4040 u8 8) u124 124),Z1036⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z1355,(R u119 Z2850 119),(R Z4801 u8 8)⟩,⟨(R Z666 u69 69),Z1537,(R u128 Z3199 128),Z6800⟩,⟨(R u65 Z866 65),(R u101 Z1898 101),Z3722,(R (R Z7657 u35 35) u99 99)⟩,⟨(R u85 Z1122 85),Z2378,Z4164,(R u85 Z1122 85)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R u91 Z1393 91),(R u121 Z2944 121),Z5587⟩,⟨Z699,(R u27 Z1565 27),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R (R Z6983 u35 35) u99 99)⟩,⟨Z930,(R Z2059 u103 103),Z3859,Z930⟩,⟨Z1141,Z2470,(R Z4332 u36 36),Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1176 85),Z2476,(R Z4384 u36 36)⟩,⟨(R u74 Z499 74),(R u27 Z1400 27),(R u57 Z2949 57),(R Z6000 u40 40)⟩,⟨Z705,(R u91 Z1580 91),Z3339,(R (R Z7003 u35 35) u99 99)⟩,⟨Z935,Z2112,Z3864,Z935⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1232,(R u116 Z2580 116),(R Z4500 u120 120)⟩,⟨(R u91 Z550 91),(R u85 Z1481 85),(R u57 (R u27 Z3015 27) 57),Z6328⟩,⟨Z760,(R u128 Z1641 128),Z3441,Z7385⟩,⟨Z1018,(R u108 Z2260 108),(R Z3996 u8 8),Z1018⟩⟩,⟨⟨Z192,(R u121 (R u91 Z1295 91) 121),Z2764,Z4644⟩,⟨(R u108 (R u74 Z606 74) 108),Z1516,Z3178,(R Z6680 u47 47)⟩,⟨Z818,(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),Z3613,Z7528⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z2329,(R Z4084 u36 36),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩⟩,⟨⟨Z395,(R u91 Z1378 91),(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z4864 u8 8) u36 36) u120 120)⟩,⟨Z674,Z1542,(R (R Z3233 u55 55) u64 64),(R Z6860 u40 40)⟩,⟨Z896,(R u101 Z1935 101),Z3760,(R (R Z7702 u35 35) u99 99)⟩,⟨(R u85 Z1127 85),(R Z2430 u103 103),Z4196,(R u85 Z1127 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1201,(R u128 Z2481 128),Z4424⟩,⟨(R u74 Z507 74),(R u27 Z1404 27),(R u57 Z2953 57),Z6044⟩,⟨Z711,(R u91 Z1590 91),Z3359,(R Z7013 u40 40)⟩,⟨(R u91 Z964 91),(R u74 Z2150 74),Z3875,(R u91 Z964 91)⟩⟩,⟨⟨(R u65 Z116 65),Z1239,(R (R Z2616 u52 52) u55 55),(R Z4540 u120 120)⟩,⟨(R u91 Z558 91),Z1500,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R Z6458 u35 35) u99 99)⟩,⟨Z777,(R u128 Z1647 128),Z3508,Z7431⟩,⟨(R u116 Z1028 116),(R (R u108 Z2272 108) u124 124),(R (R Z4012 u8 8) u36 36),(R u116 Z1028 116)⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z1331 u10 10),(R (R Z2778 u38 38) u53 53),(R Z4684 u124 124)⟩,⟨(R u108 Z611 108),Z1524,(R u128 Z3186 128),Z6773⟩,⟨Z824,(R u108 Z1859 108),Z3632,(R Z7543 u40 40)⟩,⟨Z1108,Z2348,Z4128,Z1108⟩⟩,⟨⟨(R Z400 u71 71),(R u91 Z1383 91),(R u57 Z2924 57),(R (R Z5153 u36 36) u120 120)⟩,⟨Z681,Z1546,(R u128 Z3247 128),(R (R Z6923 u35 35) u99 99)⟩,⟨Z910,(R u101 Z1939 101),Z3816,(R (R (R (R Z7771 u35 35) u40 40) u47 47) u99 99)⟩,⟨(R u85 Z1131 85),(R (R (R (R Z2460 u40 40) u44 44) u47 47) u64 64),(R Z4276 u36 36),(R u85 Z1131 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1210,(R Z2537 u117 117),Z4448⟩,⟨(R u74 Z511 74),(R u91 Z1425 91),(R u121 Z2978 121),(R Z6070 u40 40)⟩,⟨Z721,(R u91 Z1597 91),Z3376,(R (R Z7311 u35 35) u99 99)⟩,⟨(R u91 Z977 91),(R (R Z2193 u44 44) u47 47),Z3883,(R u91 Z977 91)⟩⟩,⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z1249 u120 120),(R u116 Z2677 116),(R Z4564 u36 36)⟩,⟨(R (R Z588 u10 10) u44 44),Z1505,(R u57 Z3106 57),(R (R Z6589 u35 35) u99 99)⟩,⟨Z787,(R u128 Z1652 128),Z3564,(R (R Z7458 u35 35) u99 99)⟩,⟨(R u116 Z1033 116),(R u101 Z2307 101),(R Z4028 u8 8),(R u116 Z1033 116)⟩⟩,⟨⟨(R Z295 u69 69),(R u74 Z1350 74),(R (R Z2801 u117 117) u120 120),(R Z4724 u124 124)⟩,⟨Z647,Z1529,(R u128 Z3195 128),Z6795⟩,⟨Z829,(R u116 (R u108 Z1864 108) 116),Z3641,Z7640⟩,⟨Z1112,Z2374,Z4144,Z1112⟩⟩,⟨⟨(R Z404 u71 71),(R u91 Z1389 91),(R u121 Z2935 121),Z5443⟩,⟨Z691,(R u27 Z1559 27),(R u128 Z3300 128),Z6940⟩,⟨Z923,Z2052,Z3830,(R Z7805 u40 40)⟩,⟨Z1136,(R u128 (R u108 Z2467 108) 128),Z4320,Z1136⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1219,(R u116 Z2568 116),Z4472⟩,⟨(R u91 Z541 91),(R Z1469 u21 21),(R u121 Z2982 121),Z6294⟩,⟨Z751,(R Z1630 u64 64),Z3384,Z7347⟩,⟨Z995,(R u108 Z2251 108),(R Z3980 u8 8),Z995⟩⟩,⟨⟨Z186,(R u57 (R u27 Z1258 27) 57),(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R Z4580 u36 36) u124 124)⟩,⟨(R u74 Z602 74),Z1511,(R u121 Z3138 121),(R Z6656 u47 47)⟩,⟨Z806,(R u101 (R u65 Z1704 65) 101),Z3589,Z7501⟩,⟨(R u85 Z1070 85),(R u101 Z2316 101),(R Z4044 u8 8),(R u85 Z1070 85)⟩⟩,⟨⟨Z390,(R u27 Z1363 27),(R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120),(R Z4804 u8 8)⟩,⟨(R Z669 u69 69),Z1538,(R u128 Z3200 128),(R (R Z6830 u35 35) u99 99)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),Z3743,(R Z7664 u40 40)⟩,⟨(R u85 Z1123 85),Z2379,Z4168,(R u85 Z1123 85)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R u27 Z1395 27),(R u121 Z2945 121),Z5596⟩,⟨Z700,(R u27 Z1566 27),(R u128 (R (R Z3315 u120 120) u124 124) 128),Z6986⟩,⟨Z931,(R (R Z2061 u103 103) u120 120),Z3860,Z931⟩,⟨Z1147,(R u128 Z2471 128),Z4348,Z1147⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u119 (R u85 Z1178 85) 119),(R u128 (R u108 Z2478 108) 128),Z4400⟩,⟨(R u74 Z501 74),(R u27 Z1401 27),(R u57 Z2950 57),Z6006⟩,⟨(R u74 Z708 74),(R u91 Z1584 91),Z3341,(R (R (R Z7004 u35 35) u47 47) u99 99)⟩,⟨(R u27 Z941 27),Z2117,Z3866,(R u27 Z941 27)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1233,(R u116 Z2582 116),Z4512⟩,⟨(R u91 Z554 91),Z1483,(R u121 (R u91 Z3038 91) 121),(R Z6332 u47 47)⟩,⟨Z763,(R u128 Z1642 128),Z3456,(R (R Z7402 u35 35) u99 99)⟩,⟨(R u116 Z1019 116),(R u108 Z2262 108),(R Z4000 u8 8),(R u116 Z1019 116)⟩⟩,⟨⟨Z193,(R u121 (R u91 Z1296 91) 121),Z2766,Z4652⟩,⟨(R u108 (R u74 Z607 74) 108),Z1518,(R Z3179 u64 64),(R Z6723 u40 40)⟩,⟨Z819,Z1760,Z3616,(R (R (R Z7531 u35 35) u40 40) u99 99)⟩,⟨Z1095,Z2341,Z4100,Z1095⟩⟩,⟨⟨Z397,(R u91 Z1379 91),(R (R (R (R Z2884 u40 40) u52 52) u55 55) u64 64),(R (R Z4866 u8 8) u36 36)⟩,⟨Z675,Z1543,(R (R (R Z3236 u47 47) u55 55) u64 64),Z6871⟩,⟨Z898,(R u101 Z1936 101),Z3763,(R (R (R Z7733 u35 35) u40 40) u99 99)⟩,⟨(R u85 Z1128 85),(R Z2432 u103 103),(R Z4216 u36 36),(R u85 Z1128 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1205,(R u57 Z2490 57),Z4428⟩,⟨(R u74 Z508 74),(R u91 Z1421 91),(R u57 Z2955 57),Z6058⟩,⟨(R u74 Z714 74),(R u91 Z1591 91),Z3372,Z7296⟩,⟨(R u91 Z967 91),(R u108 (R u74 Z2156 74) 108),Z3879,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z117 65),Z1241,(R u119 (R u116 Z2621 116) 119),Z4548⟩,⟨Z560,Z1501,(R (R Z3076 u44 44) u52 52),Z6512⟩,⟨Z778,(R u128 Z1648 128),Z3510,(R (R Z7435 u35 35) u99 99)⟩,⟨Z1029,(R (R u108 Z2274 108) u124 124),(R Z4016 u8 8),Z1029⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z1344,Z2796,Z4688⟩,⟨Z618,Z1526,(R u128 Z3187 128),Z6776⟩,⟨Z825,(R u116 (R u108 Z1861 108) 116),Z3633,(R Z7552 u47 47)⟩,⟨Z1109,(R (R Z2353 u38 38) u45 45),Z4132,Z1109⟩⟩,⟨⟨(R Z401 u71 71),(R u91 Z1384 91),(R u121 Z2930 121),Z5431⟩,⟨Z685,Z1547,(R u119 Z3257 119),(R Z6924 u40 40)⟩,⟨Z920,(R u101 Z1940 101),Z3823,(R (R (R Z7773 u35 35) u40 40) u99 99)⟩,⟨Z1132,(R u108 Z2462 108),Z4292,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1212,Z2541,(R Z4456 u120 120)⟩,⟨(R u27 Z518 27),(R u91 Z1426 91),(R u121 Z2979 121),(R Z6072 u40 40)⟩,⟨Z724,(R u91 Z1598 91),Z3378,Z7317⟩,⟨(R u91 Z979 91),(R u108 Z2197 108),Z3885,(R u91 Z979 91)⟩⟩,⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z1250 u120 120),(R u116 Z2683 116),(R Z4568 u36 36)⟩,⟨(R (R Z589 u10 10) u44 44),Z1507,(R u57 Z3112 57),(R Z6606 u40 40)⟩,⟨Z790,Z1653,Z3569,(R Z7462 u40 40)⟩,⟨(R u116 Z1034 116),(R u101 Z2310 101),(R Z4032 u8 8),(R u116 Z1034 116)⟩⟩,⟨⟨(R Z296 u69 69),(R u74 Z1352 74),(R (R Z2802 u117 117) u120 120),(R Z4753 u8 8)⟩,⟨Z660,Z1530,(R u128 Z3196 128),(R (R Z6797 u35 35) u99 99)⟩,⟨(R u65 Z859 65),(R u101 Z1890 101),Z3708,(R (R (R Z7652 u35 35) u40 40) u99 99)⟩,⟨Z1114,Z2376,(R Z4152 u36 36),Z1114⟩⟩,⟨⟨Z405,(R u91 Z1390 91),(R u121 Z2939 121),Z5452⟩,⟨(R Z694 u10 10),(R u27 Z1560 27),(R u128 Z3306 128),Z6956⟩,⟨Z924,Z2055,Z3854,(R Z7834 u47 47)⟩,⟨Z1137,(R u108 Z2468 108),Z4324,Z1137⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1228,(R u116 Z2571 116),(R Z4476 u36 36)⟩,⟨(R u91 Z544 91),Z1470,(R u57 (R u27 Z3003 27) 57),Z6296⟩,⟨Z753,(R Z1631 u64 64),Z3432,(R (R (R Z7362 u35 35) u40 40) u99 99)⟩,⟨Z1001,(R u108 Z2253 108),(R Z3984 u8 8),Z1001⟩⟩,⟨⟨Z188,(R u57 (R u27 Z1267 27) 57),(R (R (R u116 Z2698 116) u120 120) u124 124),(R Z4584 u36 36)⟩,⟨(R u74 Z603 74),Z1512,(R u121 Z3144 121),Z6662⟩,⟨Z811,Z1712,Z3595,Z7509⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R u101 Z2317 101),(R Z4048 u8 8),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩⟩,⟨⟨Z392,(R u27 Z1364 27),(R (R u119 (R Z2854 u117 117) 119) u120 120),(R Z4806 u8 8)⟩,⟨(R Z670 u69 69),Z1539,Z3203,(R (R (R Z6848 u35 35) u40 40) u99 99)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),Z3746,(R (R (R Z7697 u35 35) u40 40) u99 99)⟩,⟨(R u85 Z1124 85),Z2381,(R Z4176 u120 120),(R u85 Z1124 85)⟩⟩,⟨⟨(R u65 Z450 65),(R u27 Z1397 27),Z2946,Z5606⟩,⟨(R u74 Z702 74),(R u27 Z1570 27),(R u128 (R (R Z3316 u120 120) u124 124) 128),(R (R Z6992 u35 35) u99 99)⟩,⟨Z932,(R (R Z2062 u103 103) u120 120),Z3861,Z932⟩,⟨Z1148,(R u108 Z2472 108),(R Z4356 u120 120),Z1148⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u119 (R u85 Z1187 85) 119),(R u108 Z2479 108),(R Z4408 u120 120)⟩,⟨(R u74 Z504 74),(R u27 Z1402 27),(R u57 Z2951 57),Z6008⟩,⟨(R u74 Z709 74),(R u91 Z1585 91),Z3352,(R (R Z7006 u35 35) u99 99)⟩,⟨(R u27 Z945 27),(R (R Z2140 u10 10) u44 44),Z3868,(R u27 Z945 27)⟩⟩,⟨⟨Z88,Z1235,Z2592,(R Z4516 u36 36)⟩,⟨(R u91 Z555 91),(R u85 Z1493 85),(R u121 (R u91 Z3040 91) 121),Z6338⟩,⟨(R Z771 u71 71),Z1644,Z3465,Z7405⟩,⟨(R u116 Z1022 116),(R u108 Z2264 108),(R Z4004 u8 8),(R u116 Z1022 116)⟩⟩,⟨⟨Z247,Z1329,Z2768,Z4668⟩,⟨(R u108 Z609 108),Z1519,(R Z3180 u64 64),Z6765⟩,⟨Z820,(R u108 Z1855 108),Z3619,(R (R (R Z7534 u35 35) u47 47) u99 99)⟩,⟨Z1106,Z2342,(R Z4108 u120 120),Z1106⟩⟩,⟨⟨Z398,(R u91 Z1381 91),(R u57 Z2915 57),(R (R Z4886 u8 8) u124 124)⟩,⟨Z679,Z1544,(R u128 (R u119 Z3239 119) 128),Z6917⟩,⟨Z901,(R u101 Z1937 101),Z3776,(R (R (R Z7736 u35 35) u47 47) u99 99)⟩,⟨(R u85 Z1129 85),(R Z2433 u103 103),Z4232,(R u85 Z1129 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1206,(R u121 Z2516 121),(R Z4432 u36 36)⟩,⟨(R u74 Z509 74),(R u91 Z1422 91),(R u57 Z2956 57),Z6060⟩,⟨(R u74 Z715 74),(R u91 Z1592 91),Z3373,Z7301⟩,⟨(R u91 Z971 91),(R u108 (R u74 Z2158 74) 108),Z3880,(R u91 Z971 91)⟩⟩,⟨⟨(R (R Z139 u71 71) u99 99),Z1244,(R u119 (R u116 Z2627 116) 119),(R Z4556 u36 36)⟩,⟨Z565,Z1502,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z6570 u35 35) u40 40) u99 99)⟩,⟨Z783,(R u128 Z1650 128),Z3512,Z7438⟩,⟨(R u116 Z1030 116),(R (R u108 Z2275 108) u124 124),(R Z4020 u8 8),(R u116 Z1030 116)⟩⟩,⟨⟨Z287,(R u74 Z1345 74),Z2797,(R (R Z4712 u120 120) u124 124)⟩,⟨Z621,Z1527,(R u128 Z3188 128),Z6779⟩,⟨Z826,(R u108 Z1862 108),Z3635,Z7554⟩,⟨Z1110,(R (R Z2354 u38 38) u45 45),Z4136,Z1110⟩⟩,⟨⟨(R Z402 u71 71),(R u91 Z1385 91),(R u121 Z2931 121),Z5432⟩,⟨Z686,(R u27 Z1554 27),(R u128 Z3293 128),Z6926⟩,⟨Z921,(R u101 Z1941 101),Z3828,(R (R (R Z7782 u35 35) u47 47) u99 99)⟩,⟨Z1133,(R u128 Z2464 128),(R Z4300 u120 120),Z1133⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1214,Z2560,(R Z4460 u124 124)⟩,⟨(R u27 Z522 27),(R u91 Z1428 91),(R u121 Z2980 121),Z6080⟩,⟨(R u7 Z726 7),Z1606,Z3380,Z7340⟩,⟨(R u91 Z980 91),(R u108 Z2203 108),Z3886,(R u91 Z980 91)⟩⟩,⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z1252 u120 120),(R u116 Z2689 116),(R Z4572 u36 36)⟩,⟨(R u74 Z592 74),Z1509,(R u57 Z3118 57),(R Z6608 u40 40)⟩,⟨Z793,(R u101 (R u65 Z1692 65) 101),Z3572,(R Z7465 u40 40)⟩,⟨(R u116 Z1035 116),(R u101 Z2311 101),(R (R Z4036 u8 8) u120 120),(R u116 Z1035 116)⟩⟩,⟨⟨(R Z298 u69 69),(R u74 Z1353 74),(R (R Z2803 u117 117) u120 120),(R (R Z4765 u8 8) u124 124)⟩,⟨(R Z665 u69 69),Z1536,(R u128 Z3197 128),(R Z6798 u40 40)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),Z3716,(R (R Z7654 u35 35) u99 99)⟩,⟨Z1115,Z2377,Z4160,Z1115⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R u91 Z1392 91),(R u121 Z2941 121),Z5462⟩,⟨(R u74 Z698 74),(R u27 Z1564 27),(R u128 (R (R Z3311 u120 120) u124 124) 128),Z6979⟩,⟨Z927,(R (R Z2058 u103 103) u120 120),Z3858,Z927⟩,⟨Z1138,(R u128 Z2469 128),Z4328,Z1138⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z1229,(R u116 Z2578 116),Z4488⟩,⟨(R u91 Z546 91),(R u85 Z1475 85),(R u57 (R u27 Z3012 27) 57),Z6308⟩,⟨Z754,(R Z1632 u64 64),Z3437,(R Z7371 u40 40)⟩,⟨(R Z1011 u52 52),(R u108 Z2254 108),(R Z3988 u8 8),(R Z1011 u52 52)⟩⟩,⟨⟨Z189,(R u121 (R u91 Z1284 91) 121),(R (R (R u116 Z2699 116) u120 120) u124 124),(R Z4588 u36 36)⟩,⟨(R u108 (R u74 Z604 74) 108),Z1513,(R u121 Z3150 121),Z6663⟩,⟨Z815,(R (R (R Z1733 u33 33) u36 36) u38 38),Z3596,(R (R Z7513 u35 35) u99 99)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R u101 Z2320 101),Z4052,(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩⟩,⟨⟨Z393,(R u27 Z1371 27),(R (R u119 (R (R Z2855 u103 103) u117 117) 119) u120 120),(R (R Z4810 u8 8) u124 124)⟩,⟨Z671,Z1540,Z3204,(R (R Z6853 u35 35) u99 99)⟩,⟨Z883,(R u101 Z1933 101),Z3756,(R (R Z7699 u35 35) u99 99)⟩,⟨(R u85 Z1125 85),Z2424,(R Z4180 u124 124),(R u85 Z1125 85)⟩⟩,⟨⟨(R u74 Z497 74),(R u27 Z1398 27),(R u57 Z2947 57),Z5661⟩,⟨(R u74 Z703 74),(R u27 Z1571 27),Z3322,(R Z6996 u47 47)⟩,⟨Z933,(R u57 Z2067 57),Z3862,Z933⟩,⟨(R (R Z1170 u21 21) u55 55),(R u128 (R u108 Z2473 108) 128),(R Z4360 u124 124),(R (R Z1170 u21 21) u55 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13103 ok13103)
